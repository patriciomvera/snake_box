import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s39077 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 74772159692808) (lf 57349)) (node (lf 270353) (lf 1116999921649516590) (lf 945857082320945200) (lf 270353)) (node (lf 1035945575865442498) (lf 1080981565829988376) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 108807751456828358694338600) (lf 12818571312) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 79790579942186610048679940) (lf 3490125) (lf 7231790286609372577804) (lf 79790579942186610048679940)) (node (lf 101166412513416) (lf 119859854393428) (lf 9002956965054864048184) (lf 101166412513416)) (node (lf 44535523123217) (lf 8855220874082240544808) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175194345) (lf 81370236092436) (lf 16175194345) (lf 16175194345))) (node (node (lf 1812111379) (lf 3539321) (lf 7748380189865518874644) (lf 1812111379)) (node (lf 12282388627) (lf 1008898681950502928) (lf 9003056064037875679324) (lf 12282388627)) (node (lf 104576584825608357357961242) (lf 1135002771931070510) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130793) (lf 882798991828877354) (lf 16712130793) (lf 16712130793))) (node (node (lf 14698373275) (lf 119859854393368) (lf 882808885621522468) (lf 14698373275)) (node (lf 11585104750433446281258) (lf 1135039055815114768) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 843877) (lf 117653516222536) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 990899682979577924) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1204363) (lf 3195179) (lf 909801896485978120) (lf 1204363)) (node (lf 1315106069256880132) (lf 1116992774085738550) (lf 1098986069003108400) (lf 1315106069256880132)) (node (lf 6107553867) (lf 9150341751067296202780) (lf 6107553867) (lf 6107553867)) (node (lf 7449960491) (lf 860278797419986952) (lf 7449960491) (lf 7449960491))) (node (node (lf 80396297311661228071944203) (lf 3424597) (lf 846753699786522636) (lf 80396297311661228071944203)) (node (lf 12550758539) (lf 1080983770423492698) (lf 945859281344397372) (lf 12550758539)) (node (lf 50033618231379) (lf 9150422822457658785832) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880243) (lf 945860935041040404) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 102265520676922) (lf 8560117993903508357140) (lf 1220629)) (node (lf 16443220117) (lf 927841584031383568) (lf 16443220117) (lf 16443220117)) (node (lf 6510321755) (lf 9298167915131978907694) (lf 6510321755) (lf 6510321755)) (node (lf 8255135803) (lf 111063492804656) (lf 8255135803) (lf 8255135803))) (node (node (lf 86322065875085) (lf 927831143905607708) (lf 1098993765584617508) (lf 86322065875085)) (node (lf 1423205656064114716) (lf 963862685005709336) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1892515) (lf 1117015860944044104) (lf 1892515) (lf 1892515)) (node (lf 8658034785) (lf 111063492853834) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 8560117987306438590472) (lf 4630814725)) (node (lf 127005338427527) (lf 1080971125435793466) (lf 882803388868755506) (lf 127005338427527)) (node (lf 6241787979) (lf 8855256896282189807644) (lf 6241787979) (lf 6241787979)) (node (lf 2072811) (lf 990866691188293640) (lf 2072811) (lf 2072811))) (node (node (lf 9887580933094851559428) (lf 3408225) (lf 846753701128798220) (lf 9887580933094851559428)) (node (lf 61026049810471) (lf 85763786211344) (lf 9002920942854914785348) (lf 61026049810471)) (node (lf 51132995624981) (lf 1116985074618368040) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549875) (lf 108864469516324) (lf 16980549875) (lf 16980549875))) (node (node (lf 5838659603) (lf 13086818320) (lf 9002902902068126203924) (lf 5838659603)) (node (lf 101717107957927) (lf 117653516124176) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820701) (lf 1116992771199762486) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025499227619388) (lf 990896933328093234) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8117414155484147122316) (lf 837761900606865448) (lf 8560136018197622521894) (lf 8117414155484147122316)) (node (lf 8657510449) (lf 837769590141796376) (lf 8657510449) (lf 8657510449)) (node (lf 15638241477) (lf 9150566958536455831630) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 990907373118521426) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3522881) (lf 7453376393276635529224) (lf 10134560903)) (node (lf 57728185999399) (lf 131954482479176) (lf 8117450199120411656248) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 8265069172313467502620) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 882782499154460684) (lf 16175194319) (lf 16175194319))) (node (node (lf 927837190347636870) (lf 3408241) (lf 8117477196528920117260) (lf 927837190347636870)) (node (lf 26941189333009) (lf 819740897712504848) (lf 9003056051943247773766) (lf 26941189333009)) (node (lf 14430134471) (lf 819750795330633774) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 860288695038050342) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428896601853558792) (lf 138549404860432) (lf 882796790993436708) (lf 10330428896601853558792)) (node (lf 3825541145) (lf 131948912214032) (lf 3825541145) (lf 3825541145)) (node (lf 778327) (lf 1116994970223018042) (lf 778327) (lf 778327)) (node (lf 16980549821) (lf 909832140706365500) (lf 16980549821) (lf 16980549821))) (node (node (lf 1269911) (lf 837765199141748782) (lf 882798990822244394) (lf 1269911)) (node (lf 97926681115941660810297348) (lf 117653516124184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 9150566962934502342742) (lf 16040911047) (lf 16040911047)) (node (lf 3195157) (lf 630578719991365640) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155655) (lf 3522847) (lf 6789149491433807593480) (lf 155655)) (node (lf 15033704604) (lf 878304194132918326) (lf 882808885621522480) (lf 15033704604)) (node (lf 8486466157489704943750) (lf 1135026961187029016) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789404841) (lf 107764958093380) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9195012228) (lf 3490127) (lf 9002677717688710758412) (lf 9195012228)) (node (lf 1044936279962468488) (lf 136350381572180) (lf 882808886426894396) (lf 1044936279962468488)) (node (lf 6510223433) (lf 819747495990444072) (lf 6510223433) (lf 6510223433)) (node (lf 7986913395) (lf 105013292957716) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570256915) (lf 3391869) (lf 846758097833033748) (lf 5570256915)) (node (lf 102816619585683) (lf 819750793317302288) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139083) (lf 9298086850338686091310) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283577) (lf 945860936517435434) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537051025429) (lf 136350381572120) (lf 891820483057057828) (lf 33537051025429)) (node (lf 138001260109995) (lf 819740897712504856) (lf 138001260109995) (lf 138001260109995)) (node (lf 876647) (lf 136347495596104) (lf 876647) (lf 876647)) (node (lf 2056383) (lf 1098986074036666436) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597587) (lf 3359023) (lf 1044909887320358920) (lf 1597587)) (node (lf 56628540203047) (lf 102265520717882) (lf 111056043720752) (lf 56628540203047)) (node (lf 6107521035) (lf 783712101901647900) (lf 6107521035) (lf 6107521035)) (node (lf 13355992209000575352874) (lf 801715506838388744) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 13624254603) (lf 3424599) (lf 990868890009862156) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 1135026963804553306) (lf 9002956967253887303740) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 1008898681950765096) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9224480056519836713138) (lf 1044916484390510612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46730922074117) (lf 107212852920336) (lf 846758099175309332) (lf 46730922074117)) (node (lf 134152768077972) (lf 1116992771199516688) (lf 134152768077972) (lf 134152768077972)) (node (lf 68725718605909) (lf 837769591886659638) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980598971) (lf 120959097602096) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521223348365) (lf 963877533110681628) (lf 801731996492890150) (lf 88521223348365)) (node (lf 12685107357) (lf 1116985074618007576) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 1135043453861691464) (lf 1990851) (lf 1990851)) (node (lf 1056865) (lf 1044946177043005514) (lf 1056865) (lf 1056865)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 7453331357280361742344) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 113260637044808) (lf 990889780731052082) (lf 8486285992611741450374)) (node (lf 6241738765) (lf 837755298235498524) (lf 6241738765) (lf 6241738765)) (node (lf 2072805) (lf 1098953083654496264) (lf 2072805) (lf 2072805))) (node (node (lf 1171471) (lf 3514795) (lf 7453367388276404027404) (lf 1171471)) (node (lf 11142328842871013425166) (lf 102258473893904) (lf 1098986069003206724) (lf 11142328842871013425166)) (node (lf 64327672045637) (lf 9298122875837170237480) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549861) (lf 6375997476) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159239) (lf 13086916624) (lf 990873288056635412) (lf 12282159239)) (node (lf 100617327796375) (lf 136347495497744) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890977949) (lf 9150566945342316298294) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025498824769596) (lf 882806688410271800) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 270351) (lf 107213658685480) (lf 9002893904764476096550) (lf 270351)) (node (lf 1441222253529661472) (lf 981884780365135896) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 1892455) (lf 9298239990318203011150) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 1098993765584724050) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 9002902895471056437256) (lf 13355835527)) (node (lf 57727649128485) (lf 138551552344136) (lf 7748524324844804292664) (lf 57727649128485)) (node (lf 131405532684431) (lf 1116978477548601372) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 909804096918732812) (lf 16040911055) (lf 16040911055))) (node (node (lf 44531361882121) (lf 3506545) (lf 990868890010124300) (lf 44531361882121)) (node (lf 3288670225) (lf 85767544340496) (lf 1098989367538090058) (lf 3288670225)) (node (lf 14430036119) (lf 9297978763947629002798) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 891817740720455718) (lf 2039929) (lf 2039929))) (node (node (lf 1946378259) (lf 107213658325016) (lf 103358119936036) (lf 1946378259)) (node (lf 12416639145) (lf 1008923970718318608) (lf 12416639145) (lf 12416639145)) (node (lf 1827031) (lf 8265123232001670463546) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 990896933999181884) (lf 1056891) (lf 1056891))) (node (node (lf 1237135) (lf 927837191689322542) (lf 990885382684540970) (lf 1237135)) (node (lf 125357547602052) (lf 138546787188760) (lf 125357547602052) (lf 125357547602052)) (node (lf 15503777959) (lf 9298167937122211463254) (lf 15503777959) (lf 15503777959)) (node (lf 3375385) (lf 6936642379230459625480) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 747672310303211528) (lf 1138821)) (node (lf 417827) (lf 107214598209590) (lf 990895278289027120) (lf 417827)) (node (lf 57729796874311) (lf 6715371533333206204444) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803241) (lf 127556167467103) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11275411588) (lf 3342673) (lf 909804095509135372) (lf 11275411588)) (node (lf 58827831861259) (lf 1008923975214694486) (lf 891816085681651772) (lf 58827831861259)) (node (lf 6510223377) (lf 8264961092519480180776) (lf 6510223377) (lf 6510223377)) (node (lf 7986896947) (lf 846758100181942292) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013707411) (lf 3506557) (lf 990873288056373268) (lf 12013707411)) (node (lf 12416606357) (lf 95663149137936) (lf 12416606357) (lf 12416606357)) (node (lf 120410684874907) (lf 1116988373153251374) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018041) (lf 105015306240048) (lf 17249018041) (lf 17249018041))) (node (node (lf 51131384569877) (lf 756694358065217564) (lf 1044942872669356068) (lf 51131384569877)) (node (lf 9224227824150620029082) (lf 1116978477548142616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 1080981565829988424) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 108858027147334) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409359877) (lf 3178801) (lf 8117369107938839773192) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 102265520816186) (lf 127550328799280) (lf 88859811120682653817520134)) (node (lf 120410416439435) (lf 8043564128240474112028) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925291) (lf 882780300131205128) (lf 1925291) (lf 1925291))) (node (node (lf 13624369291) (lf 3359067) (lf 7231952416195958210572) (lf 13624369291)) (node (lf 1548429) (lf 1135030262339436640) (lf 7453376426261984362564) (lf 1548429)) (node (lf 120410953375891) (lf 927833887852838952) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 105014769303588) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046450943836164) (lf 107214061027344) (lf 882786896194338836) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 102260219002896) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 963870381587365942) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250171) (lf 860288695843356722) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386137229) (lf 1080971123422527516) (lf 909818389160394790) (lf 103914386137229)) (node (lf 2072765) (lf 95662343831576) (lf 2072765) (lf 2072765)) (node (lf 7852597349) (lf 1117005965339295822) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 115461539381328) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1105927) (lf 3178813) (lf 8560136001704948105224) (lf 1105927)) (node (lf 26940786663461) (lf 117658683621448) (lf 846777890384609336) (lf 26940786663461)) (node (lf 6241689613) (lf 85767544700956) (lf 6241689613) (lf 6241689613)) (node (lf 7584211023) (lf 76972189581324) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 3342691) (lf 8560172032700990390284) (lf 5301739535)) (node (lf 131403384971407) (lf 117653515730960) (lf 8560280149878373056580) (lf 131403384971407)) (node (lf 12544308438262509879364) (lf 8855446054063609479208) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121147447) (lf 120952655151140) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 119859854393360) (lf 8560235087493820203028) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 981897974504865808) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160135155868) (lf 981886979388538938) (lf 123160135155868) (lf 123160135155868)) (node (lf 16980599005) (lf 105015709139000) (lf 16980599005) (lf 16980599005))) (node (node (lf 778267) (lf 1008913530189774888) (lf 9002956955159259398182) (lf 778267)) (node (lf 614467) (lf 102259413696536) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 1080983764853276756) (lf 7047274535) (lf 7047274535)) (node (lf 3522827) (lf 1099005865245966440) (lf 3522827) (lf 3522827)))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 1044909887320621064) (lf 7305658333200028598407)) (node (lf 31339370061833) (lf 1008919577168183374) (lf 909828285167910968) (lf 31339370061833)) (node (lf 1071978770998018190) (lf 8855419025868775440412) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 945832893937762316) (lf 1974385) (lf 1974385))) (node (node (lf 82208726765350394861289480) (lf 3309941) (lf 9003001976861882023948) (lf 82208726765350394861289480)) (node (lf 11216124826914795094032) (lf 1080949679992307728) (lf 990907372917112912) (lf 11216124826914795094032)) (node (lf 1835222) (lf 8855274920576303972398) (lf 1835222) (lf 1835222)) (node (lf 13872528070710259515496) (lf 945860936248999974) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537361555) (lf 102265520603160) (lf 134148203610148) (lf 10537361555)) (node (lf 136351858475176) (lf 1008926169741606928) (lf 136351858475176) (lf 136351858475176)) (node (lf 12986944728738600452128) (lf 9298276008120105762874) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1007735) (lf 891820491177246788) (lf 1007735) (lf 1007735))) (node (node (lf 1318945) (lf 963877534318641198) (lf 846774590507466800) (lf 1318945)) (node (lf 98531217821735768226848834) (lf 1008919572671741976) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500754985) (lf 9150666044325327929434) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522841) (lf 8117233999950018412552) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 828737101985349640) (lf 1138823)) (node (lf 1315073083908046852) (lf 1008906383028650038) (lf 107757508788272) (lf 1315073083908046852)) (node (lf 44535120437257) (lf 756690504942682140) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425576) (lf 860268901815189512) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5033287691) (lf 3277139) (lf 7231871351402665394188) (lf 5033287691)) (node (lf 10994736881380117200906) (lf 1135024766928781398) (lf 909830484191166524) (lf 10994736881380117200906)) (node (lf 62127843385361) (lf 837761894499958824) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846332147) (lf 909832138022010900) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 3408255) (lf 7453313349478921994260) (lf 12013756563)) (node (lf 16443138197) (lf 1116988373152940048) (lf 16443138197) (lf 16443138197)) (node (lf 9224371956933029675162) (lf 8855419035764380090414) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615723) (lf 107764957872176) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736280084) (lf 878301993364799516) (lf 111056043720740) (lf 85837127663781805736280084)) (node (lf 4094124061) (lf 837761893560287256) (lf 4094124061) (lf 4094124061)) (node (lf 1876131) (lf 1080983764853276744) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 1044943978019749958) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483134469) (lf 3227955) (lf 7453313342881852227592) (lf 2483134469)) (node (lf 100616656707719) (lf 981891933633462330) (lf 1044956066809086000) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 9297942725255005323292) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846250155) (lf 105012487913480) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140957195) (lf 3490139) (lf 7748461250260765179916) (lf 1140957195)) (node (lf 26941189349391) (lf 1135039058432458864) (lf 909834882237677636) (lf 26941189349391)) (node (lf 1089988771729391762) (lf 963862685006069800) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936101522781798484) (lf 105015708942372) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 85771907383428) (lf 102265520603152) (lf 9002893894868871446548) (lf 85771907383428)) (node (lf 65424633258007) (lf 1116994970222805008) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389402717) (lf 1116992771199664182) (lf 8389402717) (lf 8389402717)) (node (lf 68727732084797) (lf 891817741525762098) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6936696433977169445004) (lf 783718705078321192) (lf 7231952430489609371686) (lf 6936696433977169445004)) (node (lf 1564847) (lf 1008901980485435416) (lf 1564847) (lf 1564847)) (node (lf 7852564517) (lf 8855401038958056620110) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 127550328922192) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617434119) (lf 3408193) (lf 7748515291257270468616) (lf 2617434119)) (node (lf 31339370061863) (lf 123156241842248) (lf 7305793459875714990136) (lf 31339370061863)) (node (lf 1695823) (lf 1080949679992668188) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 860285394758287372) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892706443) (lf 3342697) (lf 7748524300655548481548) (lf 13892706443)) (node (lf 1071961176664260750) (lf 136347495104528) (lf 7748542346939895201862) (lf 1071961176664260750)) (node (lf 12617996332616565440534) (lf 9298239969427482083368) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130775) (lf 134148203995172) (lf 16712130775) (lf 16712130775))) (node (node (lf 31338296188937) (lf 131954482479120) (lf 9003056024455457079316) (lf 31338296188937)) (node (lf 3825655849) (lf 1135020364117164048) (lf 3825655849) (lf 3825655849)) (node (lf 138553499295900) (lf 8265069188806141919290) (lf 138553499295900) (lf 138553499295900)) (node (lf 141304224719037) (lf 1098983324787834936) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319067) (lf 1116999921246863400) (lf 7231952432688632627242) (lf 1319067)) (node (lf 1663171) (lf 1116994970222805016) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1117024657037197396) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 630578717843881992) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541666230281) (lf 3162443) (lf 9003001974662858768392) (lf 22541666230281)) (node (lf 101716168335497) (lf 1117005970372755534) (lf 990893079265935416) (lf 101716168335497)) (node (lf 7583965263) (lf 6862972514117985091624) (lf 7583965263) (lf 7583965263)) (node (lf 13577312605488242360368) (lf 1044912086343999500) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 82209907429036952849072136) (lf 3408249) (lf 945837291111481364) (lf 82209907429036952849072136)) (node (lf 11289920815357227327522) (lf 819747494782369808) (lf 1098999263142838352) (lf 11289920815357227327522)) (node (lf 2031840) (lf 963865983540854830) (lf 2031840) (lf 2031840)) (node (lf 13872528070710125199416) (lf 1098983323579875366) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12550627475) (lf 10939432984) (lf 101160438923300) (lf 12550627475)) (node (lf 33539064422427) (lf 1080987063388209168) (lf 33539064422427) (lf 33539064422427)) (node (lf 17248821469) (lf 1008919572671742024) (lf 17248821469) (lf 17248821469)) (node (lf 974943) (lf 107764957970500) (lf 974943) (lf 974943))) (node (node (lf 6509830173) (lf 1008913530592428078) (lf 882806686598234160) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 119852807913496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129453998121) (lf 105012756471820) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473693) (lf 828737101985251336) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155653) (lf 3440927) (lf 990866690986508296) (lf 155653)) (node (lf 6509830161) (lf 1135002774548742190) (lf 990893079265738800) (lf 6509830161)) (node (lf 963883583311200390) (lf 1008926169741606936) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751488355205487591464) (lf 105015306608690) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 79791760605864921497911300) (lf 3359055) (lf 666609716033650700) (lf 79791760605864921497911300)) (node (lf 127555698237606) (lf 123156241842260) (lf 9003002001051137835064) (lf 127555698237606)) (node (lf 62128917192783) (lf 9150368779262130241576) (lf 62128917192783) (lf 62128917192783)) (node (lf 17248952553) (lf 860278798225293332) (lf 17248952553) (lf 17248952553))) (node (node (lf 3422724115) (lf 3187075) (lf 9002758786880050085908) (lf 3422724115)) (node (lf 16308953267) (lf 1080956277062172688) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357895706) (lf 927837186387722286) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130745) (lf 891817740988891178) (lf 16712130745) (lf 16712130745))) (node (node (lf 8043618171440365453450) (lf 123158389325848) (lf 103359462211620) (lf 8043618171440365453450)) (node (lf 11585104750433446281242) (lf 1135043453861691408) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 876645) (lf 119852807913544) (lf 876645) (lf 876645)) (node (lf 2105535) (lf 990899676537126980) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335435) (lf 3244331) (lf 74772159791112) (lf 1335435)) (node (lf 1368103) (lf 1116999922186387510) (lf 108857020432432) (lf 1368103)) (node (lf 7181295691) (lf 9297915703657241051164) (lf 7181295691) (lf 7181295691)) (node (lf 8255266891) (lf 860280996443275272) (lf 8255266891) (lf 8255266891))) (node (node (lf 9597722763) (lf 3490133) (lf 882782497342357516) (lf 9597722763)) (node (lf 15772115115) (lf 1117012562409111587) (lf 990895278289190972) (lf 15772115115)) (node (lf 63228026200147) (lf 9297996775047603634216) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846315731) (lf 945837291984273428) (lf 16846315731) (lf 16846315731))) (node (node (lf 46730922074131) (lf 10938941456) (lf 9002839851673342902292) (lf 46730922074131)) (node (lf 103366442500244) (lf 100061195714576) (lf 103366442500244) (lf 103366442500244)) (node (lf 68725987057755) (lf 9150666020136072118318) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599027) (lf 12818448432) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230805) (lf 927848736091652124) (lf 1099005860212703268) (lf 121506572230805)) (node (lf 1548475) (lf 981877083783626776) (lf 1548475) (lf 1548475)) (node (lf 1990891) (lf 1135030259721961544) (lf 1990891) (lf 1990891)) (node (lf 1056889) (lf 111057050402890) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 9002839845076273135624) (lf 9463472261)) (node (lf 127005875298439) (lf 1116994973108994106) (lf 891810588123512882) (lf 127005875298439)) (node (lf 5436432397) (lf 9150404801462079504412) (lf 5436432397) (lf 5436432397)) (node (lf 16980517093) (lf 1044940126038065160) (lf 16980517093) (lf 16980517093))) (node (node (lf 10537246859) (lf 3440993) (lf 8117414146134136815628) (lf 10537246859)) (node (lf 11142049619144025096206) (lf 92361661284368) (lf 945863679390908484) (lf 11142049619144025096206)) (node (lf 64327135158341) (lf 1134999473396285480) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 111063492804644) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838921751) (lf 113260637044752) (lf 909808493958610964) (lf 5838921751)) (node (lf 135802102669491) (lf 119852807815184) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718556701) (lf 1135007169977679926) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 1044940128856637490) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615890572) (lf 878304193193394216) (lf 7453367402570055188518) (lf 8117414157133615890572)) (node (lf 1441184869865881632) (lf 100060390408216) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 2007269) (lf 8855446074954330406990) (lf 2007269) (lf 2007269)) (node (lf 3318163) (lf 1044950575089516626) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 891787498379329544) (lf 11208302727)) (node (lf 57727112241161) (lf 136350381572168) (lf 8560172056890246201400) (lf 57727112241161)) (node (lf 131405532717255) (lf 8855364982673246896156) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 891817738975625228) (lf 16175194287) (lf 16175194287))) (node (node (lf 26939175854093) (lf 3441009) (lf 8560199054298754662412) (lf 26939175854093)) (node (lf 3288719377) (lf 837755296490422288) (lf 945866977925791818) (lf 3288719377)) (node (lf 16577650899) (lf 8264961095818015064110) (lf 16577650899) (lf 16577650899)) (node (lf 16577781943) (lf 860290894061338662) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428900450345598984) (lf 138546787147792) (lf 91264834125860) (lf 10330428900450345598984)) (node (lf 8120639529) (lf 136347495596048) (lf 8120639529) (lf 8120639529)) (node (lf 778319) (lf 1135009369000935482) (lf 778319) (lf 778319)) (node (lf 139104664395965) (lf 105015977574460) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269903) (lf 878304193596047406) (lf 9002893906963499352106) (lf 1269903)) (node (lf 15302435010) (lf 119852807815192) (lf 15302435010) (lf 15302435010)) (node (lf 16040911015) (lf 9298140915524447191126) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 8117197971152999383048) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 6936723444023752441864) (lf 155659)) (node (lf 303139) (lf 107214598111286) (lf 891816085010481200) (lf 303139)) (node (lf 44535120453701) (lf 1117015860944044056) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835915945) (lf 108864469721158) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92368171745412) (lf 3539279) (lf 76969035464716) (lf 92368171745412)) (node (lf 127555698237576) (lf 136352529055828) (lf 8117450201319434911804) (lf 127555698237576)) (node (lf 7583965257) (lf 7600878305864728363048) (lf 7583965257) (lf 7583965257)) (node (lf 8255348851) (lf 860285395295158292) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570453523) (lf 3416479) (lf 882786895388868628) (lf 5570453523)) (node (lf 133602945163411) (lf 837765192095219728) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733373595) (lf 963865983540953134) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712114409) (lf 990896932791222314) (lf 16712114409) (lf 16712114409))) (node (node (lf 33537319477269) (lf 136352529055768) (lf 909834881834975268) (lf 33537319477269)) (node (lf 138001260109979) (lf 837755296490422296) (lf 138001260109979) (lf 138001260109979)) (node (lf 942183) (lf 138546787287112) (lf 942183) (lf 942183)) (node (lf 2023663) (lf 1098986069003329604) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7158066364012550996100) (lf 3440943) (lf 1098953083654111240) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 107214866546746) (lf 990902974870536240) (lf 88858040197222780681601030)) (node (lf 58829174300683) (lf 7600842270470639566876) (lf 58829174300683) (lf 58829174300683)) (node (lf 1958123) (lf 860288693024784392) (lf 1958123) (lf 1958123))) (node (node (lf 11476787339) (lf 3473751) (lf 1044912086343614476) (lf 11476787339)) (node (lf 12684976269) (lf 1135026965952036954) (lf 8560280145480326545468) (lf 12684976269)) (node (lf 102158438020455122562727954) (lf 1080956277062434856) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2007157) (lf 1098983322371915796) (lf 2007157) (lf 2007157))) (node (node (lf 10182728842672787832836) (lf 92369915805712) (lf 8117414150532183326740) (lf 10182728842672787832836)) (node (lf 134153036513428) (lf 1135007169977434128) (lf 134153036513428) (lf 134153036513428)) (node (lf 51133398294557) (lf 8855274924974350483510) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315739) (lf 120952655151152) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682645) (lf 981874339434151964) (lf 828753594659766310) (lf 121506840682645)) (node (lf 16980091067) (lf 1134999473395925016) (lf 16980091067) (lf 16980091067)) (node (lf 1990819) (lf 963883575726997582) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 1044946171204460618) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 846751502105542664) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 113262784528456) (lf 1044932977064804402) (lf 8486322021408760414342)) (node (lf 6241787973) (lf 8855274910680699322396) (lf 6241787973) (lf 6241787973)) (node (lf 138554573144292) (lf 860268902083624972) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 1140973579) (lf 3539297) (lf 882782498147827724) (lf 1140973579)) (node (lf 11142328842320922066958) (lf 4832034832) (lf 8117513256112264724548) (lf 11142328842320922066958)) (node (lf 51132995510293) (lf 8855419032465845207080) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135043461982863588) (lf 115461539381284) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642887) (lf 117658683621392) (lf 1044916484390387732) (lf 14429642887)) (node (lf 135801968418983) (lf 138546787188752) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 9150593966940080570422) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599029) (lf 891817741928415288) (lf 16980599029) (lf 16980599029))) (node (node (lf 778273) (lf 963877533915988008) (lf 891803991053746214) (lf 778273)) (node (lf 1441222253261226016) (lf 1008906378532012056) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 7449944167) (lf 9298276019115222040654) (lf 7449944167) (lf 7449944167)) (node (lf 3260681) (lf 1044956066809110620) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3293509) (lf 909801896888844296) (lf 11208417415)) (node (lf 31338833158153) (lf 113262784577614) (lf 8117459206319666413624) (lf 31338833158153)) (node (lf 1071978770998051014) (lf 1134992876326518812) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911023) (lf 105012756348940) (lf 16040911023) (lf 16040911023))) (node (node (lf 26940249612301) (lf 3539313) (lf 1044912086343876620) (lf 26940249612301)) (node (lf 7583703081) (lf 963856087935844368) (lf 8117513259410799607882) (lf 7583703081)) (node (lf 9076798001593970114710) (lf 7600896323561772761134) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393833) (lf 909832139229970470) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3959660571) (lf 95668450738200) (lf 107756703318052) (lf 3959660571)) (node (lf 16711622839) (lf 1080981565829988368) (lf 16711622839) (lf 16711622839)) (node (lf 1827023) (lf 8855419042361449857082) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 990895278490615868) (lf 1056887) (lf 1056887))) (node (node (lf 1564823) (lf 927848737299611694) (lf 1044928579018293290) (lf 1564823)) (node (lf 125357547602052) (lf 113255335444504) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870068535266164902) (lf 8855446081551400173658) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408153) (lf 7231790284410349322248) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 8560036922513145774088) (lf 1204357)) (node (lf 1368227) (lf 963877534855512118) (lf 1044938474622779440) (lf 1368227)) (node (lf 44535120453641) (lf 6862945485923151052828) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664621465828) (lf 134153237332063) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1138699) (lf 3162451) (lf 76971182948364) (lf 1138699)) (node (lf 10994520702000933650442) (lf 1008923977362178134) (lf 7748524327043827548220) (lf 10994520702000933650442)) (node (lf 7583965201) (lf 8855256902879259574312) (lf 7583965201) (lf 7583965201)) (node (lf 8255332403) (lf 882810540257738772) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161191059) (lf 3539325) (lf 1098959680723877908) (lf 14161191059)) (node (lf 16443187379) (lf 963865983540641808) (lf 16443187379) (lf 16443187379)) (node (lf 138003407855771) (lf 1135002771931168814) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712016057) (lf 105015708942384) (lf 16712016057) (lf 16712016057))) (node (node (lf 51131384569869) (lf 783715955829489692) (lf 1098986069003108388) (lf 51131384569869)) (node (lf 9224227824150619963546) (lf 1134992876326060056) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 1117010363385823304) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 945864786217418822) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 6936804508817045258248) (lf 2483101701)) (node (lf 100617059377319) (lf 107214866645050) (lf 134148203872304) (lf 100617059377319)) (node (lf 129206509461643) (lf 8264925057125391384604) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943819) (lf 891817738707189768) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3391835) (lf 7305739392490930634764) (lf 13624500363)) (node (lf 12617859212) (lf 1135030264486920288) (lf 891820483728162884) (lf 12617859212)) (node (lf 133605092909203) (lf 8265069178910537269288) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250681444) (lf 12818186276) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182981046451145187332) (lf 100066497314832) (lf 7748515297854340235284) (lf 10182981046451145187332)) (node (lf 31339772796951) (lf 963872580610506768) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510321749) (lf 981884780365283382) (lf 6510321749) (lf 6510321749)) (node (lf 16846119099) (lf 860290894866645042) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572181645) (lf 1116999920441557020) (lf 91264834207782) (lf 121506572181645)) (node (lf 16980091037) (lf 927837185984806936) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 1135020364117213262) (lf 7047258181) (lf 7047258181)) (node (lf 17249018081) (lf 115455096930384) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 2617319431) (lf 3277117) (lf 9002857859474782650376) (lf 2617319431)) (node (lf 31338833174565) (lf 117660831105096) (lf 8117414170323392626744) (lf 31338833174565)) (node (lf 1495245659191197764) (lf 963856087936204828) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 7584210991) (lf 860278797688422412) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239499) (lf 3178857) (lf 9002893890470824935436) (lf 3154239499)) (node (lf 131403384938639) (lf 119852807421968) (lf 9003002007648207601732) (lf 131403384938639)) (node (lf 12544308438262509879316) (lf 9150593959243499175976) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986667575) (lf 127556167467044) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301641) (lf 123156241842192) (lf 9002956945263654748180) (lf 31337759301641)) (node (lf 9076653869361651826838) (lf 1008919572671741968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520860) (lf 1080966172667084858) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980598973) (lf 101161445752888) (lf 16980598973) (lf 16980598973))) (node (node (lf 188431) (lf 1080956280485314600) (lf 846770192460939306) (lf 188431)) (node (lf 680003) (lf 102260219002904) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 1117012562409111636) (lf 7449927751) (lf 7449927751)) (node (lf 3244301) (lf 1099005860212703327) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3260743) (lf 1098953083654373384) (lf 1122313)) (node (lf 57728186064937) (lf 1008919579315667022) (lf 8560199078488010473528) (lf 57728186064937)) (node (lf 8781650092016033906830) (lf 9298239962830412316700) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129454063665) (lf 990896930777956364) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 82209907356971112272592904) (lf 3342709) (lf 828743699055018004) (lf 82209907356971112272592904)) (node (lf 1466419) (lf 1116978477548142608) (lf 1044950569250865232) (lf 1466419)) (node (lf 16644833494) (lf 9150422825756193669166) (lf 16644833494) (lf 16644833494)) (node (lf 13872528070710259515448) (lf 990896932522786854) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537361547) (lf 10939334680) (lf 846777889042399268) (lf 10537361547)) (node (lf 1531963) (lf 1080983764853276688) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 113255335444552) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007727) (lf 891820484734795844) (lf 1007727) (lf 1007727))) (node (node (lf 2214830105) (lf 981880387217866798) (lf 97861903990832) (lf 2214830105)) (node (lf 98530627489893313900199942) (lf 1080977167783411736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273269289) (lf 9298239996915272777818) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375389) (lf 9002677715489687502856) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 846751500763267080) (lf 1204359)) (node (lf 1315106069458231330) (lf 1008913531129298998) (lf 945863679390810160) (lf 1315106069458231330)) (node (lf 57729259970569) (lf 8043537106642709839900) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621465768) (lf 666607518017028104) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 2885902347) (lf 3293523) (lf 7453232280287582666764) (lf 2885902347)) (node (lf 12550791339) (lf 1008926174237950042) (lf 8117477222917199183932) (lf 12550791339)) (node (lf 62128917192721) (lf 837761895305265192) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662547) (lf 909808494965243924) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 3506559) (lf 828743700665794580) (lf 14161240211)) (node (lf 12685090965) (lf 1135002771930857488) (lf 12685090965) (lf 12685090965)) (node (lf 9224371956933029609626) (lf 9150566940944269787182) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615707) (lf 107758515421232) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280076) (lf 837759151358033948) (lf 1098989367538040868) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 92363808899096) (lf 8389107771) (lf 8389107771)) (node (lf 1925351) (lf 1117012562409111624) (lf 1925351) (lf 1925351)) (node (lf 8658067553) (lf 1044943972181205062) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4630618117) (lf 3277107) (lf 828737103596027912) (lf 4630618117)) (node (lf 127005875314855) (lf 1008908582051905594) (lf 1098999263142838320) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 6863008536317934354460) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15772246187) (lf 74773166686216) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946263563) (lf 3539291) (lf 8117396131735627300876) (lf 1946263563)) (node (lf 61026184060971) (lf 1135039060579942512) (lf 7748542345840383574084) (lf 61026184060971)) (node (lf 1089990970752647314) (lf 981877083783987240) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13724936103172250566740) (lf 105015977410596) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1237015) (lf 102259078152208) (lf 891794095449096212) (lf 1237015)) (node (lf 65424633159703) (lf 1135009369000722448) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321693) (lf 7896134305132256542774) (lf 6510321693) (lf 6510321693)) (node (lf 70926889558077) (lf 105015306485810) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 8117288054694580748428) (lf 878297596123529256) (lf 828753596270444582) (lf 8117288054694580748428)) (node (lf 4094107697) (lf 1080959575597105176) (lf 4094107697) (lf 4094107697)) (node (lf 6778560549) (lf 9150548944137946316878) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 134153237332048) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3440961) (lf 8117450172732132589576) (lf 4764917767)) (node (lf 26940786663433) (lf 123158389325896) (lf 7453367412465659838520) (lf 26940786663433)) (node (lf 44535523139655) (lf 1116978477548503068) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 860288693293219852) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 3539307) (lf 9002902897670079692812) (lf 11745222791)) (node (lf 1071961176664227982) (lf 138546786795536) (lf 990900775847329862) (lf 1071961176664227982)) (node (lf 12618104422856248672278) (lf 9298275998224501112872) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130743) (lf 860280998456541222) (lf 16712130743) (lf 16712130743))) (node (node (lf 84626873552489231146975240) (lf 136350381572112) (lf 91262686642212) (lf 84626873552489231146975240)) (node (lf 3825655833) (lf 117653516222480) (lf 3825655833) (lf 3825655833)) (node (lf 1826911) (lf 981886979388637242) (lf 1826911) (lf 1826911)) (node (lf 17249050845) (lf 882810542942093372) (lf 17249050845) (lf 17249050845))) (node (node (lf 1319063) (lf 1134999476013858856) (lf 828755795293700138) (lf 1319063)) (node (lf 1728707) (lf 1135009369000722456) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 1135039055815114836) (lf 16577798375) (lf 16577798375)) (node (lf 3490065) (lf 6789032397843495747592) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40133852274697) (lf 3244363) (lf 666609713080860684) (lf 40133852274697)) (node (lf 128105521160359) (lf 1135020366734786638) (lf 1044936275599687736) (lf 128105521160359)) (node (lf 5436465169) (lf 783718698971414568) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132323012656) (lf 1098983321835044876) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429036952849055752) (lf 3424633) (lf 1098959680723779604) (lf 82209907429036952849055752)) (node (lf 11289920813158002606098) (lf 837761893560287248) (lf 1099005860212703312) (lf 11289920813158002606098)) (node (lf 1794139) (lf 1008901980485648430) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 860285396771553322) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111123) (lf 13086916632) (lf 945857082320945188) (lf 14698111123)) (node (lf 67624059232299) (lf 1117015860944044048) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101304993) (lf 1080977167783411784) (lf 15101304993) (lf 15101304993)) (node (lf 14093889000144529899614) (lf 107758515519556) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 2214797329) (lf 1080959579020197934) (lf 891813885987192880) (lf 2214797329)) (node (lf 127008023109831) (lf 131948912214040) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500509225) (lf 105013293342740) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490077) (lf 846751500763168776) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286725) (lf 3473695) (lf 1044909887320260616) (lf 286725)) (node (lf 794657) (lf 1135014320159031342) (lf 1044936275599491120) (lf 794657)) (node (lf 1035941177349128326) (lf 1080983764853276696) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108807751488355205353373736) (lf 105015709261880) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 79791760605869319544422404) (lf 3408207) (lf 7748299120674179547148) (lf 79791760605869319544422404)) (node (lf 127554691580040) (lf 123158389325908) (lf 7305793462074738245692) (lf 127554691580040)) (node (lf 53331750412305) (lf 9297942731852075089960) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541480) (lf 747678908379611156) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5570207763) (lf 3219847) (lf 9002776801278559600660) (lf 5570207763)) (node (lf 12550824083) (lf 1116985074618007568) (lf 12550824083) (lf 12550824083)) (node (lf 121510733439179) (lf 8265069182209072152622) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283625) (lf 105014769614890) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286173) (lf 131952334995480) (lf 990895278289027108) (lf 1286173)) (node (lf 11585104750433446215706) (lf 756690501989793816) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 942181) (lf 123151745450056) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 1044942878508122180) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597579) (lf 3260715) (lf 945830694041813000) (lf 1597579)) (node (lf 30239724216359) (lf 1135007172595253302) (lf 990900775847247920) (lf 30239724216359)) (node (lf 5302214667) (lf 6715398554930970476572) (lf 5302214667) (lf 5302214667)) (node (lf 8255266859) (lf 105012487651336) (lf 8255266859) (lf 8255266859))) (node (node (lf 10403029131) (lf 3359063) (lf 909804095509233676) (lf 10403029131)) (node (lf 102816082649227) (lf 1117012562409111619) (lf 1044938474622943292) (lf 102816082649227)) (node (lf 102158438020456222141603906) (lf 927833887450136616) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846315699) (lf 990873288258060308) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944596496389) (lf 13086425104) (lf 7231970434992514236436) (lf 15944596496389)) (node (lf 134153036562610) (lf 1008906378532012048) (lf 134153036562610) (lf 134153036562610)) (node (lf 53332555816989) (lf 9298239972726016966702) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599019) (lf 6375997488) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230797) (lf 89620667334684) (lf 765703199339659302) (lf 121506572230797)) (node (lf 12685107357) (lf 1008898681950502936) (lf 12685107357) (lf 12685107357)) (node (lf 1925315) (lf 1117024657037197384) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 945866978798223434) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10000343173) (lf 3506487) (lf 7231970428395444469768) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 1135009371618508858) (lf 909824986633027634) (lf 6715398561535624495238)) (node (lf 6241738821) (lf 9297978754052024352796) (lf 6241738821) (lf 6241738821)) (node (lf 1974501) (lf 1044909887320743944) (lf 1974501) (lf 1974501))) (node (node (lf 10537246853) (lf 3473761) (lf 8560136003903971360780) (lf 10537246853)) (node (lf 11142328842871013457958) (lf 95660598820880) (lf 990899676335702084) (lf 11142328842871013457958)) (node (lf 46734814781461) (lf 8265105207707556298792) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980582645) (lf 111057050353700) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282159251) (lf 113262784528400) (lf 7748542319452104507412) (lf 12282159251)) (node (lf 101717107859607) (lf 123151745351696) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369885) (lf 8265105215404137693238) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025499227422780) (lf 860290895269298232) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270363) (lf 107213658587176) (lf 882796791798988838) (lf 270363)) (node (lf 1441222253529727024) (lf 927841584031383576) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 1876165) (lf 9150593980134220103758) (lf 1876165) (lf 1876165)) (node (lf 3350935) (lf 1044950569250971730) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3178821) (lf 7748524298456525225992) (lf 13355786375)) (node (lf 31339370061861) (lf 136352529055816) (lf 9002893914660080746552) (lf 31339370061861)) (node (lf 113813078204559) (lf 981870486714220572) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 891789698409218060) (lf 16040943823) (lf 16040943823))) (node (node (lf 26939175854089) (lf 3457393) (lf 9002920912068589207564) (lf 26939175854089)) (node (lf 7583703087) (lf 85766739034128) (lf 990902974870585418) (lf 7583703087)) (node (lf 14430134423) (lf 8855256906177794457646) (lf 14430134423) (lf 14430134423)) (node (lf 16577650871) (lf 882810541465698342) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428900450345582600) (lf 138551552344080) (lf 1044926379994693668) (lf 10330428900450345582600)) (node (lf 8120639513) (lf 138546787287056) (lf 8120639513) (lf 8120639513)) (node (lf 1843423) (lf 8043744288718243676218) (lf 1843423) (lf 1843423)) (node (lf 16980353213) (lf 103360469008444) (lf 16980353213) (lf 16980353213))) (node (node (lf 1564827) (lf 95668450951214) (lf 891806190077001770) (lf 1564827)) (node (lf 13222035588) (lf 131948912115736) (lf 13222035588) (lf 13222035588)) (node (lf 16577781959) (lf 8855446079352376918102) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 666607514057605128) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 7231871349203642138632) (lf 77978150488493595035746308)) (node (lf 319523) (lf 927848737836482614) (lf 909830483788398640) (lf 319523)) (node (lf 57729259987013) (lf 1117024657037197336) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803301) (lf 115461539487826) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 92368171745412) (lf 3244369) (lf 828739301008506892) (lf 92368171745412)) (node (lf 1400875) (lf 138551552344148) (lf 8560172059089269456956) (lf 1400875)) (node (lf 5436416017) (lf 819747496795750440) (lf 5436416017) (lf 5436416017)) (node (lf 7852679251) (lf 860288693830090772) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659219) (lf 3441021) (lf 81369229557780) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 95662343831568) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139035) (lf 1008901980485746734) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712114361) (lf 990885382885965866) (lf 16712114361) (lf 16712114361))) (node (node (lf 33537050976269) (lf 138549404860440) (lf 107757508788260) (lf 33537050976269)) (node (lf 7010609527555859234970) (lf 85766739034136) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 981902372551442504) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 909835989198389318) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1089541) (lf 3457327) (lf 6789203534629336137736) (lf 1089541)) (node (lf 88859811120685952419553314) (lf 927843788759089210) (lf 115454224498736) (lf 88859811120685952419553314)) (node (lf 99740291233317385788735498) (lf 783712102706954268) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056427) (lf 860290892048072712) (lf 2056427) (lf 2056427))) (node (node (lf 13624270987) (lf 3490135) (lf 6789203536828359393292) (lf 13624270987)) (node (lf 1548459) (lf 1080987066810892384) (lf 9003002003250161090620) (lf 1548459)) (node (lf 102158438020456222074355730) (lf 1116985074618269736) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306159701) (lf 1098959680724262932) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10182981046451145187346) (lf 107213658325008) (lf 9002857866071852417044) (lf 10182981046451145187346)) (node (lf 134153036562580) (lf 102259413696528) (lf 134153036562580) (lf 134153036562580)) (node (lf 8389369947) (lf 9297996782744185028662) (lf 8389369947) (lf 8389369947)) (node (lf 16846315707) (lf 127556167467056) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506840682637) (lf 981891931620196380) (lf 846767993437683750) (lf 121506840682637)) (node (lf 139100906021021) (lf 819750793317302296) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 1008919572671791182) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 1098989372571549770) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 7748479262460251439112) (lf 13221666949)) (node (lf 8486322024707295297670) (lf 10939433032) (lf 7231970454783723536440) (lf 8486322024707295297670)) (node (lf 5436383245) (lf 9150422815860589019164) (lf 5436383245) (lf 5436383245)) (node (lf 1957999) (lf 666609717040283660) (lf 1957999) (lf 1957999))) (node (node (lf 1140973575) (lf 3162467) (lf 7748515293456293724172) (lf 1140973575)) (node (lf 96218744414351) (lf 113254932348944) (lf 8560235113882099269700) (lf 96218744414351)) (node (lf 64327672045589) (lf 9150566937645734903848) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 115455096930340) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 117660831105040) (lf 1098959680724140052) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 113255335444496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218653) (lf 9298239977124063477814) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245789) (lf 891813887665029176) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221207) (lf 981877088682983464) (lf 909818389563260966) (lf 221207)) (node (lf 565315) (lf 1116992771199516696) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 1080981565829988436) (lf 7986815079) (lf 7986815079)) (node (lf 3293449) (lf 1098999268176199772) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3342661) (lf 945830694042075144) (lf 13355901063)) (node (lf 57728185999397) (lf 963883583041880142) (lf 8560181064089500958776) (lf 57728185999397)) (node (lf 999912930287337614) (lf 8043744272225569259548) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040714415) (lf 76972189941772) (lf 16040714415) (lf 16040714415))) (node (node (lf 44533509398541) (lf 3178869) (lf 1098955282677628940) (lf 44533509398541)) (node (lf 62125695639569) (lf 981870486713761808) (lf 9002956974950468698186) (lf 62125695639569)) (node (lf 16711950551) (lf 837765193840148526) (lf 16711950551) (lf 16711950551)) (node (lf 70926621122665) (lf 105014501179430) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6107144219) (lf 107214061027352) (lf 5369102372) (lf 6107144219)) (node (lf 136901614297257) (lf 1117010363385823248) (lf 136901614297257) (lf 136901614297257)) (node (lf 1843297) (lf 9150566947541339553850) (lf 1843297) (lf 1843297)) (node (lf 1056879) (lf 1044940129527726140) (lf 1056879) (lf 1056879))) (node (node (lf 1564815) (lf 95668451049518) (lf 1098971775352045610) (lf 1564815)) (node (lf 1630279) (lf 963883575726948376) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 9150593986731289870426) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 666607517010395144) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 6789167505832317108232) (lf 1335429)) (node (lf 1400995) (lf 981884785264377910) (lf 891820483057057840) (lf 1400995)) (node (lf 57729259986953) (lf 756690504137375772) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063144) (lf 860264503768612872) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2885787659) (lf 3195219) (lf 747674507178983436) (lf 2885787659)) (node (lf 10994736881380318601250) (lf 1080981571400237142) (lf 8117459208518689669180) (lf 10994736881380318601250)) (node (lf 62128917192777) (lf 9150404808059149271080) (lf 62128917192777) (lf 62128917192777)) (node (lf 7718199347) (lf 882786897200971796) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013723795) (lf 3359103) (lf 7231952420594004721684) (lf 12013723795)) (node (lf 12685041813) (lf 1008901980485435408) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956933029675210) (lf 8855401021365870575662) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812360888) (lf 105015977410608) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85835946946058649289785356) (lf 878297595318222876) (lf 108857020432420) (lf 85835946946058649289785356)) (node (lf 9224227823600260169882) (lf 783718697226534936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 1135024762163740744) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 990900782491205702) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 7231952413996934955016) (lf 4630585349)) (node (lf 96218610196615) (lf 963872585778118714) (lf 990907372917112880) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 8855220867485170778140) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943787) (lf 891787499385962504) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 7453313345080875483148) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1117024659922944112) (lf 8560181070686570725444) (lf 1433647)) (node (lf 1089990970954113218) (lf 8855364989270316662824) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724936103172250681428) (lf 105015306240036) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10537312403) (lf 107214597963792) (lf 8117450179329202356244) (lf 10537312403)) (node (lf 30239992635415) (lf 1008908577555300368) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057749) (lf 1008906378532159542) (lf 68725987057749) (lf 68725987057749)) (node (lf 9298289549712696230074) (lf 882810542271004722) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121508719730837) (lf 1134996726765027356) (lf 1044926379994775590) (lf 121508719730837)) (node (lf 1564859) (lf 95663149137944) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 8043744299713359953998) (lf 7047258149) (lf 7047258149)) (node (lf 17248952545) (lf 120959097602128) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 7305793433487435923464) (lf 4764803079)) (node (lf 22542605918217) (lf 119857706909768) (lf 8560136028093227171896) (lf 22542605918217)) (node (lf 1495245659191197708) (lf 981870486714122268) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 7449960527) (lf 860280996711710732) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301985295) (lf 3211625) (lf 7453376395475658784780) (lf 5301985295)) (node (lf 855780147877691534) (lf 123151744958480) (lf 9003056050843736145988) (lf 855780147877691534)) (node (lf 12544308438262509764628) (lf 9298167911833444024360) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130803) (lf 127550328922148) (lf 16712130803) (lf 16712130803))) (node (node (lf 18143619751945) (lf 123158389325840) (lf 8560280123490093989908) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 1080977167783411728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 1116994970222919738) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050869) (lf 990896933730746424) (lf 17249050869) (lf 17249050869))) (node (node (lf 778263) (lf 1080971124227833896) (lf 93463857463338) (lf 778263)) (node (lf 1614019) (lf 981886979388424216) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 1135026961187029076) (lf 7986798663) (lf 7986798663)) (node (lf 3293453) (lf 5460866824533992112136) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13745036271623) (lf 3293511) (lf 8117513223126915891208) (lf 13745036271623)) (node (lf 57727649128457) (lf 1080977171206242382) (lf 9002920936257845018680) (lf 57727649128457)) (node (lf 5436465225) (lf 9298275991627431346204) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161132323209296) (lf 990868890211549196) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 82209907429028706310520840) (lf 3252619) (lf 882786895388770324) (lf 82209907429028706310520840)) (node (lf 32439284424723) (lf 1134992876326060048) (lf 1098993765584617552) (lf 32439284424723)) (node (lf 2031830) (lf 9297996778346138517550) (lf 2031830) (lf 2031830)) (node (lf 13872496543863466164280) (lf 990883183862710310) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550643867) (lf 13086818328) (lf 882806686598234148) (lf 12550643867)) (node (lf 33539064487979) (lf 1117012562409111568) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095471648) (lf 963883575726948424) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007711) (lf 909834889686761540) (lf 1007711) (lf 1007711))) (node (node (lf 2214830097) (lf 981891932828155950) (lf 990889780730806320) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 1117005965339246616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 9150666047623862812768) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391773) (lf 747672307484622856) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 882780298319101960) (lf 1335431)) (node (lf 10773348921001831055364) (lf 1080963977066709046) (lf 990899676335603760) (lf 10773348921001831055364)) (node (lf 57729796874249) (lf 8264898035527627112476) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117024664621449384) (lf 105012487553032) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 5033385995) (lf 3342675) (lf 747674509326467084) (lf 5033385995)) (node (lf 11745452171) (lf 1008926176385433690) (lf 8560199080687033729084) (lf 11745452171)) (node (lf 101553901350691461298454544) (lf 8264979106917989695528) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16443662515) (lf 105013293219860) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 3539327) (lf 7748461254658811691028) (lf 14161436819)) (node (lf 16443220153) (lf 837769590141796368) (lf 16443220153) (lf 16443220153)) (node (lf 9224371956382669815962) (lf 8855446057362144362542) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 108864469516336) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663780156267462668) (lf 89620667236380) (lf 120952453726244) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 927833887449874456) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990887) (lf 1135026961187029064) (lf 1990887) (lf 1990887)) (node (lf 1056893) (lf 1098987173548294214) (lf 1056893) (lf 1056893)))) (node (node (node (lf 2483200005) (lf 3309875) (lf 7748461248061741924360) (lf 2483200005)) (node (lf 100617059360903) (lf 1008913531397734458) (lf 846774591849726002) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 819740898920677404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980517099) (lf 945860934235734024) (lf 16980517099) (lf 16980517099))) (node (node (lf 1946296333) (lf 3318163) (lf 8560117989505461846028) (lf 1946296333)) (node (lf 61026184060967) (lf 1135043456478969976) (lf 8117477227315245695044) (lf 61026184060967)) (node (lf 51132995625029) (lf 1008898681950863400) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028083) (lf 107764957872164) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3691192343) (lf 107214866432016) (lf 7748524305053594992660) (lf 3691192343)) (node (lf 11437512781245968695318) (lf 113254932742160) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725987057693) (lf 1008906378532257846) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329235005) (lf 97862910869554) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939732) (lf 819747502097350696) (lf 8560118003799113007142) (lf 8117414157133615939732)) (node (lf 8657543217) (lf 1116988373152940056) (lf 8657543217) (lf 8657543217)) (node (lf 1908965) (lf 9298122896727891165262) (lf 1908965) (lf 1908965)) (node (lf 3260675) (lf 134148203995216) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4765048839) (lf 3473729) (lf 8560172030501967134728) (lf 4765048839)) (node (lf 57727649128487) (lf 131948912115747) (lf 882806687403638840) (lf 57727649128487)) (node (lf 61028331806791) (lf 1134992876326420508) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194347) (lf 860290892316508172) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706439) (lf 3285391) (lf 909804095912099852) (lf 13892706439)) (node (lf 8781505959233624260750) (lf 756690501989793808) (lf 1044943972181082182) (lf 8781505959233624260750)) (node (lf 12618104422856248573974) (lf 6863008546213539004462) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880279) (lf 105014500917286) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330320810210796666888) (lf 136352529055760) (lf 828753594659684388) (lf 10330320810210796666888)) (node (lf 8120639543) (lf 119852807913488) (lf 8120639543) (lf 8120639543)) (node (lf 794719) (lf 1008908577555513402) (lf 794719) (lf 794719)) (node (lf 17249050813) (lf 882808887433527356) (lf 17249050813) (lf 17249050813))) (node (node (lf 1319055) (lf 819750800632234030) (lf 846770193803214890) (lf 1319055)) (node (lf 1613893) (lf 113254932742168) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 8265123247394833252438) (lf 15638257863) (lf 15638257863)) (node (lf 3522833) (lf 6936606350433440595976) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40134926016521) (lf 3293515) (lf 6789068428839538032652) (lf 40134926016521)) (node (lf 128104447402121) (lf 1135020368882270286) (lf 1098979471933440056) (lf 128104447402121)) (node (lf 53331750412361) (lf 783718699776720936) (lf 53331750412361) (lf 53331750412361)) (node (lf 111225898279995991730552880) (lf 1098955282677751820) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1204243) (lf 3449251) (lf 747678905225494548) (lf 1204243)) (node (lf 11289920815357025861650) (lf 92363808899088) (lf 9003002015344788996178) (lf 11289920815357025861650)) (node (lf 67626072694859) (lf 1080959575597318190) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130805) (lf 860290894329774122) (lf 16712130805) (lf 16712130805))) (node (node (lf 12550627467) (lf 117658683621400) (lf 1044936275599491108) (lf 12550627467)) (node (lf 32439015923739) (lf 1135030259721961488) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248821409) (lf 1117005965339246664) (lf 17248821409) (lf 17248821409)) (node (lf 2105595) (lf 945863686705791044) (lf 2105595) (lf 2105595))) (node (node (lf 270361) (lf 1080971124630487086) (lf 909828284765110320) (lf 270361)) (node (lf 118211393151111) (lf 981902372551442456) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487820840) (lf 12818571300) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522845) (lf 882780298319003656) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 548869) (lf 3490079) (lf 747672308155727880) (lf 548869)) (node (lf 15100813469) (lf 837769597188259894) (lf 1098979471933243440) (lf 15100813469)) (node (lf 1035945575395639430) (lf 1117012562409111576) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803303) (lf 105015977697340) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 92368171745412) (lf 3457359) (lf 8117234002149041668108) (lf 92368171745412)) (node (lf 1044936279962468488) (lf 131954482479188) (lf 7453367414664683094076) (lf 1044936279962468488)) (node (lf 62127843434513) (lf 6863008542915004121128) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 860280997248581652) (lf 1990771) (lf 1990771))) (node (node (lf 3422740499) (lf 3375485) (lf 828743699055116308) (lf 3422740499)) (node (lf 16308986035) (lf 1134999473395925008) (lf 16308986035) (lf 16308986035)) (node (lf 138003542139091) (lf 9150512897748741242926) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018101) (lf 93464864358442) (lf 17249018101) (lf 17249018101))) (node (node (lf 15944730714125) (lf 131954482479128) (lf 1044938474622779428) (lf 15944730714125)) (node (lf 102816351084699) (lf 783712100156669976) (lf 102816351084699) (lf 102816351084699)) (node (lf 827459) (lf 131948912214088) (lf 827459) (lf 827459)) (node (lf 2056431) (lf 1044942872669577284) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1335443) (lf 3309867) (lf 990866690986606600) (lf 1335443)) (node (lf 30239724199943) (lf 1135014320695902262) (lf 1044943972181000240) (lf 30239724199943)) (node (lf 7181393995) (lf 6862972507520915324956) (lf 7181393995) (lf 7181393995)) (node (lf 7181262891) (lf 860285394489851912) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476770955) (lf 3408215) (lf 76971183046668) (lf 11476770955)) (node (lf 129205167055019) (lf 1117012567442522202) (lf 8117513251714218213436) (lf 129205167055019)) (node (lf 102157552558725185994768402) (lf 92364614467624) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16309182643) (lf 1044940126843371540) (lf 16309182643) (lf 16309182643))) (node (node (lf 46731190542357) (lf 89620666875920) (lf 7453331363877431509012) (lf 46731190542357)) (node (lf 1098981675520901268) (lf 1080963973643681808) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 6241869909) (lf 9298276001523035996206) (lf 6241869909) (lf 6241869909)) (node (lf 16980599003) (lf 115461539381296) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730843) (lf 107212853379100) (lf 7231889380094826070054) (lf 121508719730843)) (node (lf 16980091067) (lf 1080956277062172696) (lf 16980091067) (lf 16980091067)) (node (lf 1925283) (lf 1135039055815114824) (lf 1925283) (lf 1925283)) (node (lf 1056881) (lf 990902975072010314) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13221568645) (lf 3522871) (lf 7305757404690416893960) (lf 13221568645)) (node (lf 8486322024707362447522) (lf 1135014320964337722) (lf 945853783786258482) (lf 8486322024707362447522)) (node (lf 5033730061) (lf 837755297430192156) (lf 5033730061) (lf 5033730061)) (node (lf 2072817) (lf 1098983321566609416) (lf 2072817) (lf 2072817))) (node (node (lf 85771370446980) (lf 3490145) (lf 9002857861673805905932) (lf 85771370446980)) (node (lf 11142328842871013457934) (lf 100059182202896) (lf 1044942872669454404) (lf 11142328842871013457934)) (node (lf 64327135158293) (lf 8855401018067335692328) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114405) (lf 12818448420) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642899) (lf 10939432976) (lf 9002920916466635718676) (lf 14429642899)) (node (lf 135802102669479) (lf 131948912115728) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218715) (lf 8265123229802647207990) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020088513050675216444) (lf 882810542673657912) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 270359) (lf 927848736896958504) (lf 7748515307749944885286) (lf 270359)) (node (lf 1441222253529727008) (lf 100061195714584) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16443547845) (lf 9298167932724164952142) (lf 16443547845) (lf 16443547845)) (node (lf 3482023) (lf 1098993770618060882) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 8560181037701221892104) (lf 11208351879)) (node (lf 26940786647049) (lf 138549404860488) (lf 891813886658396216) (lf 26940786647049)) (node (lf 131405532717199) (lf 1080949679992766492) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943791) (lf 909832137485139980) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175837705) (lf 3482023) (lf 945832893065330700) (lf 26939175837705)) (node (lf 62125695688721) (lf 927827290380009488) (lf 1044946171204337738) (lf 62125695688721)) (node (lf 16577650887) (lf 9150404811357684154414) (lf 16577650887) (lf 16577650887)) (node (lf 9150697582724241866934) (lf 882796792805621798) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 107212852920344) (lf 101158828245028) (lf 1269787)) (node (lf 66524279021593) (lf 981902372551442448) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827035) (lf 8265105217603160948794) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345000124) (lf 945860937725395004) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826971) (lf 107214061240366) (lf 945849385739747370) (lf 1826971)) (node (lf 125357547602052) (lf 136347495497752) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577781927) (lf 9150593984532266614870) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 6789068426640514777096) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 7305658325498614562824) (lf 1106053)) (node (lf 352291) (lf 100066497560630) (lf 103359462211632) (lf 352291)) (node (lf 40136939708425) (lf 1135039055815114776) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899561) (lf 120959097626716) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11275411590) (lf 3293521) (lf 882782497342259212) (lf 11275411590)) (node (lf 32438747488267) (lf 981902379597906006) (lf 9002893916859104002108) (lf 32438747488267)) (node (lf 7584096337) (lf 7896026211044618059816) (lf 7584096337) (lf 7584096337)) (node (lf 7852679219) (lf 860290892853379092) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 3473789) (lf 945837291111579668) (lf 10403094675)) (node (lf 12685090995) (lf 927837185984806928) (lf 12685090995) (lf 12685090995)) (node (lf 138003407855819) (lf 1080959575597416494) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018089) (lf 1044940128319766570) (lf 17249018089) (lf 17249018089))) (node (node (lf 51129237020685) (lf 138551552344088) (lf 945863679390810148) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 1080949679992307736) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 1008923970718318664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 108864469598278) (lf 1958111) (lf 1958111)))) (node (node (node (lf 872488965) (lf 3506479) (lf 6936777487219280986120) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 927848738104918074) (lf 120952453726256) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 7895990175650529263644) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925323) (lf 882810539452432392) (lf 1925323) (lf 1925323))) (node (node (lf 11476885643) (lf 3539287) (lf 6936804511016068513804) (lf 11476885643)) (node (lf 1400973) (lf 1080987068958376032) (lf 9003056046445689634876) (lf 1400973)) (node (lf 133605361377491) (lf 1134999473396187176) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867109) (lf 105014500835364) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182981044251920580612) (lf 95668450738192) (lf 7305793440084505690132) (lf 10182981044251920580612)) (node (lf 1499191) (lf 927843783054671888) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 100061195862070) (lf 6241869853) (lf 6241869853)) (node (lf 16846250203) (lf 134153237332016) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719763613) (lf 1080953531236483100) (lf 882796790993518630) (lf 121508719763613)) (node (lf 1548445) (lf 837765192095219736) (lf 1548445) (lf 1548445)) (node (lf 1876069) (lf 1080977167783460942) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 1098989367538212938) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 882786900221427845) (lf 3522875) (lf 8117414143935113560072) (lf 882786900221427845)) (node (lf 1384489) (lf 13086916680) (lf 7453331383668640809016) (lf 1384489)) (node (lf 6241787917) (lf 927827290380369948) (lf 6241787917) (lf 6241787917)) (node (lf 7584211051) (lf 105012755988492) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154255887) (lf 3260771) (lf 8117450174931155845132) (lf 3154255887)) (node (lf 131403384971431) (lf 5637341200) (lf 9002956971651933814852) (lf 131403384971431)) (node (lf 64327135043605) (lf 9298140890235679752232) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 120959097602084) (lf 8121147479) (lf 8121147479))) (node (node (lf 963870385950048390) (lf 119857706909712) (lf 8117513229723985657876) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 963883575726948368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553499295962) (lf 927843783054786618) (lf 138553499295962) (lf 138553499295962)) (node (lf 139105067245757) (lf 909832140437930040) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221199) (lf 981891932425502760) (lf 990883183661285414) (lf 221199)) (node (lf 581699) (lf 1135007169977434136) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1008926169741606996) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 1098999263142862940) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 990866690986868744) (lf 13356032135)) (node (lf 57727112224777) (lf 981897981551394894) (lf 9002902921859335503928) (lf 57727112224777)) (node (lf 1071978770998050958) (lf 8265123215508996046876) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8855513644349823500462) (lf 945860934504169484) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44533509398537) (lf 3277173) (lf 9002956940865608237068) (lf 44533509398537)) (node (lf 7583703057) (lf 1008892084880637968) (lf 9003002010946742485066) (lf 7583703057)) (node (lf 16644833494) (lf 8264979110216524578862) (lf 16644833494) (lf 16644833494)) (node (lf 66528306077753) (lf 91265841102886) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107389979) (lf 107214597963800) (lf 127550328537124) (lf 6107389979)) (node (lf 16711622825) (lf 1135024762163740688) (lf 16711622825) (lf 16711622825)) (node (lf 12987084341976450695248) (lf 9298239979323086733370) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1056863) (lf 1098983325056270396) (lf 1056863) (lf 1056863))) (node (node (lf 8191210140627507527822) (lf 107214061338670) (lf 828760191729549360) (lf 8191210140627507527822)) (node (lf 47834058006599) (lf 981897974504865816) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755017) (lf 9298167939321234718810) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490073) (lf 7748299118475156291592) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 8117333079141820743688) (lf 1597573)) (node (lf 1466531) (lf 981891933365026870) (lf 909834881834975280) (lf 1466531)) (node (lf 57729796874309) (lf 7600815248872875294748) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461608) (lf 630578720997998600) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5033271307) (lf 3227987) (lf 6789149493632830849036) (lf 5033271307)) (node (lf 10994736874783047434250) (lf 1135024764781297750) (lf 8560181066288524214332) (lf 10994736874783047434250)) (node (lf 53331750363153) (lf 9297978760649094119464) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896691) (lf 891817739512496148) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 3383707) (lf 7305739396888977145876) (lf 14161207443)) (node (lf 16443220147) (lf 1080959575597105168) (lf 16443220147) (lf 16443220147)) (node (lf 8191345281055680184474) (lf 8265123225404600696878) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 103360468844592) (lf 2056315) (lf 2056315))) (node (node (lf 85837127537679366701088780) (lf 819744752848519196) (lf 1044943972181000228) (lf 85837127537679366701088780)) (node (lf 1548349) (lf 819747494782369816) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 1008926169741606984) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 990900776048754758) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409392645) (lf 3195187) (lf 7305739390291907379208) (lf 1409392645)) (node (lf 127005338443943) (lf 963877535123947578) (lf 1098993765584617520) (lf 127005338443943)) (node (lf 981897982089117834) (lf 9150368772665060474908) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846250187) (lf 909832137216704520) (lf 16846250187) (lf 16846250187))) (node (node (lf 1155085) (lf 3473755) (lf 828739302619283468) (lf 1155085)) (node (lf 26941189349415) (lf 1117024662070427760) (lf 9002902928456405270596) (lf 26941189349415)) (node (lf 981902380672499858) (lf 9150512894450206359592) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13724918087124272316500) (lf 97862910623780) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537312389) (lf 102258473984016) (lf 8560172037099036901396) (lf 10537312389)) (node (lf 65424633258023) (lf 1080966172666970128) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555767837) (lf 1080963973643829302) (lf 53332555767837) (lf 53332555767837)) (node (lf 2072701) (lf 882803389875388466) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730829) (lf 1135014318951071772) (lf 1098969576328527910) (lf 121508719730829)) (node (lf 1564855) (lf 981880382318559256) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 8265105228598277226574) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 120952655151184) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 882780299124572168) (lf 2617368583)) (node (lf 57727112241189) (lf 119859854393416) (lf 9002857885863061717048) (lf 57727112241189)) (node (lf 1495245659191148556) (lf 1008892084880998428) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 7449960495) (lf 105012756086796) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222795) (lf 3309929) (lf 891789697402585100) (lf 11745222795)) (node (lf 1071961176664260774) (lf 131948911722512) (lf 909835981749305414) (lf 1071961176664260774)) (node (lf 1761367) (lf 9150666016837537234984) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 134153237332004) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759285257) (lf 131952334995472) (lf 9003001981259928535060) (lf 31337759285257)) (node (lf 1515577) (lf 1117005965339246608) (lf 1515577) (lf 1515577)) (node (lf 138553297944732) (lf 1135009369000837178) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719069) (lf 1044940129259290680) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10551960966120767406094) (lf 1116985077504344104) (lf 990885382684278826) (lf 10551960966120767406094)) (node (lf 1630403) (lf 1080966172666970136) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1080987063388209236) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 630578717038575624) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13745036271621) (lf 3342663) (lf 9002956938666584981512) (lf 13745036271621)) (node (lf 57728185999369) (lf 1080977173353726030) (lf 945857082321141816) (lf 57728185999369)) (node (lf 6510223439) (lf 6715398561528040243240) (lf 6510223439) (lf 6510223439)) (node (lf 13577380161132323209264) (lf 1044940126306500620) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 82209907429036952849072140) (lf 3375481) (lf 909808493555646484) (lf 82209907429036952849072140)) (node (lf 11289668611578869858322) (lf 783718697226534928) (lf 1044956066809086032) (lf 11289668611578869858322)) (node (lf 16644833494) (lf 95663149350958) (lf 16644833494) (lf 16644833494)) (node (lf 13872528070710259417144) (lf 1044940128051331110) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698127515) (lf 113262784528408) (lf 891813885987192868) (lf 14698127515)) (node (lf 33539064487963) (lf 1135026961187029008) (lf 33539064487963) (lf 33539064487963)) (node (lf 12987084341976450596896) (lf 981897974504865864) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 974959) (lf 909834883244310596) (lf 974959) (lf 974959))) (node (node (lf 270365) (lf 1008901984982138926) (lf 846777889042399280) (lf 270365)) (node (lf 98531217821732469624815622) (lf 1135020364117164056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 105012488036360) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440925) (lf 74770012209160) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 891787497708060680) (lf 1597575)) (node (lf 10773348921001831055364) (lf 1080971125167358006) (lf 1044942872669356080) (lf 10773348921001831055364)) (node (lf 1663051) (lf 8855193845887406506012) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 74773166325768) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3391829) (lf 828739301008605196) (lf 5033517067)) (node (lf 15772016811) (lf 1080983768276009050) (lf 9002920938456868274236) (lf 15772016811)) (node (lf 1728595) (lf 8855274917277769089064) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 81370236452884) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 10939293712) (lf 8117396136133673811988) (lf 7748434236364146507923)) (node (lf 16443187349) (lf 100060390408208) (lf 16443187349) (lf 16443187349)) (node (lf 1810525) (lf 9150593962542034059310) (lf 1810525) (lf 1810525)) (node (lf 8255266875) (lf 108858027065392) (lf 8255266875) (lf 8255266875))) (node (node (lf 85837127663781805736230924) (lf 107212853280796) (lf 127550328799268) (lf 85837127663781805736230924)) (node (lf 8389107741) (lf 92364614205464) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 1080987063388209224) (lf 1892547) (lf 1892547)) (node (lf 8658034801) (lf 1098987168514957382) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630683653) (lf 3326259) (lf 8117396129536604045320) (lf 4630683653)) (node (lf 127005875364007) (lf 1080966176089964602) (lf 7453367409167124955186) (lf 127005875364007)) (node (lf 5436432453) (lf 819740899725983772) (lf 5436432453) (lf 5436432453)) (node (lf 1974507) (lf 990896930509520904) (lf 1974507) (lf 1974507))) (node (node (lf 1946263557) (lf 3375457) (lf 7231970430594467725324) (lf 1946263557)) (node (lf 25841409253391) (lf 1135043458626453624) (lf 8560199085085080240196) (lf 25841409253391)) (node (lf 64327672045651) (lf 1080956277062533160) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114419) (lf 107758515421220) (lf 16712114419) (lf 16712114419))) (node (node (lf 5838675991) (lf 10939334672) (lf 8560181044298291658772) (lf 5838675991)) (node (lf 11437512781245968597014) (lf 5637734416) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 8389369941) (lf 1080963973643927606) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025499227619420) (lf 945860937054306354) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8117414157133615939724) (lf 878301994170105896) (lf 846767994779959334) (lf 8117414157133615939724)) (node (lf 3825606689) (lf 1135002771930857496) (lf 3825606689) (lf 3825606689)) (node (lf 16443580645) (lf 8265123242996786741326) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 990907379560972370) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9002893888271801679880) (lf 9597689991)) (node (lf 31338833174537) (lf 131948912115779) (lf 7748515317645549535288) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 7896134290838605381660) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 882810539720867852) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892968591) (lf 3375473) (lf 7748542315054057996300) (lf 13892968591)) (node (lf 3288719401) (lf 783712100156669968) (lf 1098987168514834502) (lf 3288719401)) (node (lf 103367511432038389123694614) (lf 819750794525327406) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880247) (lf 860285396503117862) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345598996) (lf 138546786885648) (lf 846767993437601828) (lf 10330428900450345598996)) (node (lf 66524279136281) (lf 123151745450000) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 1080966172667183162) (lf 778331) (lf 778331)) (node (lf 16980549853) (lf 891817742196850748) (lf 16980549853) (lf 16980549853))) (node (node (lf 1564833) (lf 878301994572759086) (lf 7305793452179133595690) (lf 1564833)) (node (lf 5704851525) (lf 5637734424) (lf 5704851525) (lf 5704851525)) (node (lf 15638257831) (lf 8855419057754612645974) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 7231754255613330292744) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926082057) (lf 3391821) (lf 6936642381429482881036) (lf 40134926082057)) (node (lf 128105521160329) (lf 117660831105108) (lf 8117513249515194957880) (lf 128105521160329)) (node (lf 62127843434569) (lf 8264925063722461151272) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577380161131920359472) (lf 105013292859412) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1543675923) (lf 3506553) (lf 7231871355800711905300) (lf 1543675923)) (node (lf 12550856883) (lf 92364614205456) (lf 9003056058540317540434) (lf 12550856883)) (node (lf 50033349713947) (lf 1116988373153153070) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775554745) (lf 882810541734133802) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111115) (lf 117660831105048) (lf 1098979471933243428) (lf 14698111115)) (node (lf 67623924949035) (lf 1117024657037197328) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153045214564941984) (lf 1135020364117164104) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105591) (lf 945863680263340100) (lf 2105591) (lf 2105591))) (node (node (lf 6509830169) (lf 1116988376039227438) (lf 101160438923312) (lf 6509830169)) (node (lf 127007486173319) (lf 1008923970718318616) (lf 127007486173319) (lf 127007486173319)) (node (lf 108807456308923179341512744) (lf 105014769737770) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359007) (lf 891787497707962376) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p39077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101a275c56909d50d361db834c86a30edc1a8430d842e0c32154c215055110261eb8408880b0f5c202440187ae1002201c3d7080510e61ec843888770f6421d44bb87b612ea28ec5670a3914662b385188a2f159c28b451b8ace146a98dc3d9263515fe2b2857ea8230f5ca08535d876e4d72a18c04b10f950be02688d4a85b198c342542b82be50a646187ed91fa1fb216cc2450496178c16c48019002075aa13c03f07c1509642288ad919222b2421c8fd1085508e03381eea8430a6c1c6541f80f24062a0ec1750371506e35b83e110d623c28e4d0ff239150663f288f0a82f019ca068248a82b18f432185aca82705fc04842d38f260b4c0f7541180de17a4204540f842e1ca4391830ca81b036c06b802a87c30f341f0540b8b3e007c12454098aba1ea42b954078f5214dc09393f12716500aa02c39928092f0e5e18b9b238f0d6c6444bc386c22f0a880c7270a961d9a25cc3db097143fe87f9101099e471a87fc4c7098643faa02c53727d1500e0fb8399280305ac0cc53ff898e4b2a966c4cf098e4b329fec5bd0c311ff643187fca7d308149f453fb82de1c842508500a7f31ca41c745778aba15da1f4c04707d14fde2ef8618a7eb197c32e85aca7e7230c47dc8fd11f54fc62ae81f90a6e15ca9f7c36306ca0d745cb53ed86c60d944b453e5a2ae4b4c26292fc89731a9c25c4bcda7ca2f328e8c173018606e28e4d10323a213148e452a9a25a4aa4262928ea7d7488488984c5246d12e608e84b893b327641b0898aa7d315743d4857326ea0f229f3c3d90c7616b21c8c3b507214f961b0835b19292f365e6835917514f8e08984baa7c3005c00f8086a7bf011409c93dd8036021a9edc5e70bc61e4a9ecc29b071d0bee10882faa7af0f6c08984b8a7ab1ca41c853d387b612e25e1c35917854f462e780550c02021446b87cd917a1f329e7c9c706c225da9e6c04501194f2e1eb85dd08094f2686d90e508b643b29e3d2b72582116c96453378426177c1234829a66e20a29e2c0cf05910e4e1da8392a7870ed43948392a78305d40df42db87720b6a9dfc5b30c014ef616b86678cd6199c2d653bb841e025414c53b9883616cc1f053b7889e113422192bca76b33fc1718b48a7674ecc80c80e9213d4ece07680ef1fb54ec61da86990d3a0e3a9d7c20f013e0a62435c8bd10d54eb6082803d098e4d5c3f1812e8fcb22f43f247e790aa1f9a9d5d07520f2130c82d53a98b36167439a53238bd24c8a9d3c5bd0bbe4e1a9d2c65305ce033c16348e18f321c6c29687450cf6242448588e0a7471e741e3507b818641ec033802aa74300cc110539f903e202a9ced3870f561e4a9cdc09f052d20d64818834a2c34e6c135825f22c14e6e8dc825522e94e66133825b22c14e5e8b58255235d4e562d686bd0c95219e3e48866a7270f5c03480df08110c2e015932906160d429c8c0a9086d4e3e42b938d922e20a29c5c8c10feb242c3fa5389a66e220a9c3c7250e4616b29c2d16d236609548114249842609229c1c0a908714c8e1099322a70318dc21c843500464dfe39585aca6fb073c07b537b82da140a237c56b01be11ba9bcc0a908754dde2ae820526e615d49bac85f118f23244635373840a0f2a9b8c3b50e6219743c943e78ace0ed43998792838701341f341c1838207640e1536f899e040c098421f8b6a087a9b6c5d700ba0fda9b5c25526d308749b3c083120b20343e4c9050f914d9645289170fd14d8e3dc8864a6c309a410e535f830a04c2110c20b04411efe3df88ef0d714d76372814d06a121e643c890310154d6e34186810f254d66263810502614d5e2dc8220a6ab07e40eb85730ffe245c45f535382621f8e408870591ba1f8a37dc6fb0e0a1e4a9a8c7370c821acc34385aca69f04fc367934d82c61bdc9a5c7ef119223fa9a4c66305b54d1e09e86d1067e1bdc420891711ed02463938518811f0244007808ea68b1c049a1c70f0f254d063b3864aa67f0f6431d80b308710436087810d03dd11be336846ea67b0ee416c533b8ad619b4239507b834206a406181ef021a084c063802b034206a483d481d8ad611ba3e2c7c5103921d645e8874a66f245c46f486f920621e23dcc7b910dd001600280010ba208ba43dc005000621ea46ac3d5266d207e481881e91331efc44c4007800e000444bc5cf07e91eee3dd88d490f70dd434782fc90771efc41d48718f7621c21f2c3d507c920de43d88f5112d206640c8905106d4ce64828818a66f171c1f4487d87aa17041f342d587720b523e1c7c310f94cd640c89051041460687a91750636460240bc903102d4cce1ea83e6a66320e4411c8f510454cbe2e88600a65b23143ecc8e70fb14cae0a3814b00554ca60a4814500554c9e06782e301f14c962de8684a64701bc12553219092245c483531f8ca6123c3d2855f040615d43e3c8c50f8e239433d531d83b607840df531b82e605dc21d53198426007c2cf824ca62f07740f181bea62b132425e9280843b082c10e53138f061df40ba8390a60f4c1c4fe82e312b14c4617282ef16154c3e984930b261b367c2488b46a6171224246847516a54c26245848f08f235e2983c2e505de24c2982c06720f701ac0f74fe585ca0bbc58c43eb80960faa7ead3051faa00bc019907a9fab4c147f280391fa94c160188037007a3f5a981c205078d) (ReplayFast.packedGroup 6 0x7e4093942927e153fe0bb8549037d515e1029456a9fb06041c854fb824e065aa7cc8b3118153de1e494f5833653ce3fd885ea93b52741f053ad8ca203449d6546f8f5e51baa78c78728f953be45288bf0aed53b6090815ea97b05aca5e54eb80e6058a0b9c17102e600aaa5ec39d297953a609e816290071f64401488591662212a73c8df0cf54f0e0ba93c2a85350a40b254e58f3a0e6ca3f54e3a152428c22290a4a9c31b743c954df8842537632d845ea9b71cb41c894d98d421e4aa6bc60129ab1eec40654c182ea5302a69c06501115346a6884510892485aa68d21d088e48aaa67c7310725533606786532759532e14d947d03c64f0aa64c39f0f3a0f22a44c39d2911531e06782e301ed531629e879b0ae9530e14d877d0f020e4c0f1947ca9830a6ca5fd47d0f0e0e4aa5ec71d070952ee3da857ea9730f7c95c54b7840a1ea42bb54b58f3a52ce1e494b18e8a52be46d8858a95b08cc1a981e9269152ae03d80f88cff03240e7867ea953080c03d94a78aee50a40b154a580960f92a30c7a728c1528e0398223050952860e7947ea93f0874a4ec81510d9526e9c687d6a9331c842108502a92f0f1ca4ad44b02c5524e9948352a9230354230548f8e661472a46c6450b59522e0a184dca91305ac29e81f911821fd405e819aa90f126c1779456a90b034423084150cf9520e17180cf28fd520602480c6a8ff0f24a2d80f6a8fb0a6c99e5461a8c2513433d547b8f3215140b6871b08421d14a328502a8f31d143fec7fd122551de0b78721070951d6a108574a6fb4df40cd54738bbe0922a38c5c507c551be103854d0afd51b60bb851aa8d7131c96154698bd2101aa33c71b0a05519642a8910a8c70604399851a8fe3049c0cc476d8fe222ea33fc385051a4cf233cc67f0eda19e2a30c1f728b95166a2c945f90be231c2bb545d8f4e0f22a2dc7db10bd51663d483c8a8af1ea41e49455a6ea15d2a29c5bf0c31514646e867ca89f487422690a8a717066c9c58574a89b2184475544b8fde217a474c8c711d1512644187d6a88f198c99e54458cda4cf2a21c65b059151062e083e2a87f03e43ee867ca87b1f643fc543b913221a2a1cc71b0a0150de223918ca86b230c45484daa8431d14a0bc8db11814fee99680f8a7db098c8b753d990be231ca0453d1901222fa9dec05f00c207ba9dcc1d711994eb607b867b0fbb1f7447553a78b6e506a9cdc71b11dd4e6606880f8a72f19843425171a2d616dc8b853958f3614f4a0953818986442a9bdc84d0f3614f44639412a6df035c16a536b8cc60b5a9a8c64926a141ee024907a85a70ee4169430b876e0c2a9b0c5c327294d562ae9354a63f148498f42d984260b629abc3b927794d1e20a93d0a64f00cc9b54bcd8426505a4ecd399272d15ce3d08572923b0d7c9a3491b876a508248cc55f27f5245e01a93b8922b4fb44ec490b87724f62484d3ef1799240e10993a691fb082c9d648f58c4e4e6a477c55f26f5225e1e7889691cf00f49ab48e58b72088210fc20b043d23261ec9380917b00fc9b748b98b6a4d8217bc21105ed08661058218852b083c14a4299841e0a6214bc20f052d10b61e8842c90c7080499345758aba15d21f8c3cf07e10fde1e783f684630834118422d841a08b2117c20d045d08ae106822a8437082c10d4293841e0a4a17ec21105f90be610882f889530f4c25443f3879e0fca1fac3cf07e90fe61e783f8894b0f4c25244ad87a612b2253c3d3094d140e2af850288bf158c22f47ff90c61ffa050c863014121864318860909f218c427484790c6211a3f8c8630fe11f7643187dc83af23240eb48a39192228a3fdc8c90ff522064648880911323244444855919222e23edc8c90fb51fbe46487ee902b215440a47cf90aa1f3a41fc855107d003645e800c911f22f444747d5917a1f5244dc8bd1135237647388e4910f239c443482d91ce20b2450c8fd114122a647e88a891b7242c48448b3921622ca44fc90b113d21fe485887e9097242c4254809922e20223e0c9170f8122c648b88b0914b245c4524883922e220a424c9171091210648b884091a32374477485391ba214a446c8f5111920ce47a88328fa723d43e948079206201a3dbc9030f6d224e48188928ef724743bd48cf92321dea466c91b0ef5202648a877a8c53236c314458f919e163a403c8cd0b1d2016468858e83af201c0eb4803900a075a3ffc80903ad1f4640181d68f831ffc0eb40a18fa20282006c7c100191ef63de800c8f6f1edc00645018abe140226dc56109b5137e2b084de89b3158426c44dd8ac21372230c56308c112ae1e984aaa82715742b9456f8aba15ba2b8c55d0ae1159e2b39412a8130814a0453f9876a4fe21f4c3d507d102462b38090a7cf08549f353d5876a4f529f1c3db27c54dce3d49372a75f189c9d7539187b24e429bcc3d926f14e0e1ec9382a6db0f3c9b641c387aa070a9a4c3b9269150ce02593328ad701341f242d787720b5a16ec3b905b911ce2b5847287d70f641f545158ace14521f1c3d507c510f61ec843c886f0f6421b443587b210d2236c56b08d911ae2b5846a88e315ac238434f876e0d3a1a9c3b706a50d561db8354896b0f6c25a4395876a0e521c7c3b5071d0e361da838c8497084c12542478426091a126c213049912de1ed84b6848b084c122440787ae)) (q (ReplayFast.packedGroup 6 0x575477c4edbaba657fc757803d1db63ba477984cb1dca171c1f495c910261f94095818f2866394a774cedb2ba657fc757803d2c26202c40988350fca04ac2e18ee9063a0c4c3868ee31dbe0e6417e86872c161b2ab04c4e12c0701942034ee99dc2584c40687bb2ba6048475783e31dca16ec2628ef10d3657ec19187632c121b2c77b86e904da578477484e127a6006c20385c907be180276dd5d31db63bcc2658ee52c03171c1f14edbaba63b6c77b875f2c053b6eb00870d1d5e0c7477183b706e2093cada880b0f72587471085c3106a0c4c76f95d32bfe587c778869505fa13141ba8ee52c1e3b6ab0fc69b2bce1b2c27985470969587638695d32bae3b9426584c51de63bc4b0dc69b2c331d7cb0bc5c30d955806ae981211dc2055c71095d71dca132c2628ef31de25804afd8322ac03055c710836506b60d84ae981272bfe3abc1db96130ec6202c4069603106a1eec77b96190b6a162c30096010d8e0fa477284171dd958061d78c42aba757fcb09880b106a20444688eaf007a204c3f28131025e574cb0b96011df1586618e83171dc23b7c1ad82faac2f07dcaf886b90d6e0e7c3ce83651dc60f1c770885b061e210c76f957b05f55806b008ef30b861d7cb0b8e212ba657fc757803d2c023bccb0988130fca04c40c2886b1016224c1f48ee507c2155c27d8eed082e10fc77b8eeb0e1614143658ef10d0e12aab0bceaf007a57fcb0988130fca04bc098880b106a055c770831d06261c347718edf0d960e64b0ac68705f9574e75785af0b76574ab09ceaf007a08842d785bb1dca0fa4ae456019d5e082cb098ef911ce3abcaff803d2c02204ab09d5ff1d5e00f4b098e212b92204c3f28131025e06440ab9614ab93388475795c92b695856771831d1dc1584e757803d2bae3b942dd961310260882b09ceaf2bfe00f4b00c7e52c0204c2b08c5cf100d583e1da83b90c620f9400882a8ac1b204446886b2ac03063c0c89600ac17582c77181910ebe3bcab05c7630a823bcab04c5bf098a3bc4b03c70b2c0b1a6c36556038b7e1c2c365869b1de21314ae956019dc60ac472955f18d1e57c476f55ff820a040c77895fb1dbd57f626794411dc957ee1da83b72bf30474353830cabef18bc32555f58b820fa2af9c2b1065957c61da83b70d0e1a34186811d1de157be026887cabdb1cdc3255419825e506435b47d38fa6203aaf5d5cf043957a609787e3043d579e26b84e11dd2579620a85cf00aa0fdaaf1c03d025e1f8c10e55e1881a173c9df55df89c24f5aaeec4e12bb7177420355d98d2a042c25455d78b8e0fa2aeac4cf2ba70f8c77255d18442573e35b95cd91a22042ae5c68f0d6d57261338edcab8f1a6c9f1543589961314a1a9408ab8b218c9969598ab870edc1dc8063048955163299544ab831c7440455bf9082215aa3fc7a704020bbca3f55bd8b3a101425955bb842a084c16b44b3896613aaadcc4a10842149c97554d98d4a5362adbc71d0e895476015940d2a3956d601e8218a63f0b9c98f55b3817a07d40cd55b18b8e50caad7d33d05b60a7c11b85acab5b18c432554dd81aa5372ad5c6cf027e1372ad4c0852b4f241410e55a583021ccc28c55338f3654caad1d45b079556860b5959f8e3a0e0aacec6e306a9566e3d495998406125c2bb55978da6050c19f5595827e1b3c26d55938a8a51e2ac8c8151009563e913840f243d5636179958b8d560caaac4c26b22dd561e2dd83e0ab0b5614ac3917d04ce4812ac3c27504de459aac2d019208209a47fc5479873a51e2ac1c71d28e956062bb957b108e232aabfd32900560c041a8557d860a0e42ab5c35f2ad555ee1af813d0da20cfaabcc5f519b555de0a684eaaaeb1c6ca3a557383fe058aab8c6cf0de555ae09e956aaadf046c08b81eeaadb14e429d8b92aad71e84a53c1ff294d55a60ba83a50371559e1da817503dd55962a4857eaac705d41c955618efa1cb439893250b59557e03d94e8aabb19b406f8470aa53050ca94484b909621629e1c3ad2785555e3239556aab755645bd848d1b41556623b849109122cf2aabd46f2aae2dec2478b7eaaaf12442498df4aaab153410393c0a9cf08049d287a7271a215c1e5461d9012539a30dc61b0b2218729bec1f50fb61fec9be5553817a07d424894c5265a03daaa8c29b07254eb63d28203275921160a186d303ae211419e480381b608f416d415b900603da071c16b03ea55440ca80e301ce1f443f6815aaaa31fdc3f987ed0f8203940ad552b8cda54aaaa7c2d52a9b07a41aa554b80f6058aaa4c2af2889551e38d8744aa8b0b9c33d554382c655063f78844aa7f54840cc553d8f0a1b7c37293d70a3154ee0228088aa73221c4625537827e075aa9ac53503fe54cea0994170e8554c606880cf1a0d51d63cd9474aa5f503416d552d87b60f6428b552b81be0b6aa94c6d30679222e3ff888aa893512407c55278efa1e0428d952583c62072a91c7fd033554863fd884ca8f305ac38e94790335547e3fe8742aa3b0a7499e551b90921f041c1813b05e60d42a8cc16d0a01545e0f1851aaa2708cc16b82d50f16544aa8ac23305b6544e0f48352aa230a6ca22c0df2889543e10394baaa1b0fb4236550b8f3a52541e555098e620a8c1c954db876a536aa83c045277a00aaa82d4172825540e02383e4aa031fb442d83caa853) (q (ReplayFast.packedGroup 6 0x1d8419183572c4e38bc02a81408e3f51c47c48e93063e0c84314cf471eb651c41dd8f18884b0f94a3880071dc2010410e8813102221ac42983e1084a3e747c68f030c523a5c18c83211dda3ce47af8f9506ea150429f83a08c53170c26284cb1f263e5434d842a884b0f94a38800700820874409886b07c2202c3dc83cd04160edc1dc85cf2c4217fc338862902421314265871f06ae589c0a0805100aa09347238e3f0b22166c3af864a82831e7c1fa83f70ca211e4367957111fe22b444484db03a6050422f842500191c7e33883e5076e0ee438f85910b36192c1d8832d06461d7cafd8fbe8c5319c41f29471000e58842e78041043a204c3e6880b0f720edc1dc86291052386475580632c4e170c744824d1d1a166c325876107763a3a414c8292c4e0c7c72348298ce20edc1dc882900c609342c8859b0b3a192c1d895e1064a3bb446b867308963ca246bc3b70772018c126859d2bc20c94776859b1dc2235c7aa8f2907763da2af0c3b5076e3506088830c91af1e440f6844508a2235c23893831f41235e7339613056520a67238eed1c7e111414588968c531e7c02a963101060fdc0fd836506ef04fcab88291a696057a050c2e72a8a20a49e240079dc23af47698ec1081a0284003837710ee1ee43e788650c5239fc14896351dad0a461488ee11d8210342e7824f2bc217fc3778eb92c4e387475980352c750dde75e80a11da6001c7708ec1081a173c46b8e7f007e18a443687e70f9e58e476784cb0522093c2ff83771dae350475c96271c3a3accb1dc05505de020a1bbc6711d9e39fc1da83b70772170cb1d824d0b36167432587611d7606441bb8130ac77093c7678e7f1dc23b040ef81e5077201440318e1d2c62020c0ab8eb9063a3aec0de8eb303220b9c61656399d7a028476980071dc23b0420685cf076e0ee4b1c8ed70b861d7c365859d0b46091c325824f0ce217fab1cc8d71cfe3af40508ed3000e3b84760840d0b9e133c6a096391d71235e75e80a11da6001c7708ec111ae3b3cb1d8eb91dda3b5c37795e1049e09dcae18e1cac773b847608ebd1da610342e79639ac4e387402a83f72c6f135c27a48d79dc23b0420688d72c6a3b5c26483e110d223446a08eb906220c6c75a8ebb0d1e1cf435c4d41876e1bbcaf083591a8158d618f8321268f3ae471bcebb07763aca46bcee11d8210349a343f186423b5a003cee11d823b4c20688d311ae1ee443586291cfe0fc47678e371dae13241f0803b000e111472784591d8658ce31793829c6f3b8476083b707724c6410985c3268e0f8425e844508a23b2c7618e4f0d36044c31780a9009216b401580511c6d4d1e7708ec1076e0ee4000803b006a393c70e8063049a38dc2228ec287e33b847608ed3081a235c43586291cfe234c1f88ed71ddb170c77643f18f723b84760840d0b9e0f343c481e5076e0ee41f8891707c23874000803b000e018cb1383f71c9e093475c84d70b3a38dc37793d71d8614742108dd287e31ee41e684c31d9657ec75a82110d1e201c7708ec1076e0ee49a3824d0b3a4f5c9f184d70a0a0fc42118ec2a68f187c028801907ea116421184391d853bb61db83b9063e1d7c365859d0e3f091c1268063051518a601f83e1098a133c2658ecb1dae586c767442b8ebe1b2a1bbc0fd02060c3475a4291876e24241b88eb881433b847608ed3076e0ee4050962706de387412282472bd2003c00c801b0b36167475a83b507720aa4758821100aa10342e783cd052221943dc83f507ee116426b843927a63b0c76586271dd90a461e6891705221c3476b42918992130c2678ecf1d9639fc25d81390a0a06cc76184471c9d02863748ee11d823b4c3c88783076e1e341dc8eb90e2a170c36286bf01423874031824d0b3602e6342864a814310342e783cd006a015413b93472bc2055c46988d71cfe1ee441a87cd06320c841fa83f701063ad475d80d109ae08449eb8ecb0d2a042c40382fd0f6e1954148842b0e3e0ddc05c80a10c5158860209621043958c602a8084ac5f1d84b16c3bb1ebd58ae01e815704d656a27c6c2af2c26398c2238f8cac531a6c9eb562784f2570ab12c21b2c4753542fe5621901a1eecaf0561fa93a0872af4c3b5076e0ee41228247003657a2053c0a7055138de2cd85c9270611641fa48979dc20edc1dc8245048e570c02880190b3638cc71b8439081a116444b561d9dc20edc1dc85c90b9e09340318e32ac270ed41dc960f8c7602cc154560b902a087aaffc033043d57f63f28130abe30c8c3b186caabd3167418655e78b6a535c10f4905920a0212aacc56301aa075a985c35d158d3be608195e89de7202c3dc88969de3226c4094eed8d2a201a775c00d10253b96aac930b1af211ec5a24ee388ee2d52770c3b707723b7e2f4806f04993b7600c824c9d5f18bc9bc43e587ca579c7724e838112394e00c80c687cb0f94779844b1dd90f9675795e71dca16ec02082211016224c77683e51d06113421f8e531dd618bc9bc82b109f614147718edd1de20eec770831f06223be476f95f10986042c25555e787ca15ac74155d589c213c2ae9c7370ab13bde2a786c509f13ba6a4e82209db7173c1f84e21836604e21f2d5d31db63be426784c71dca3bc4b09880b0f7257f477b8ee90b2a0f94a8180131c42579c9e955c98a0a4de2774d5d31db6) (ReplayFast.packedGroup 6 0x64028800f266e093c13d827d1dc20fdc70585b7084a3b0470e8e7f081e00d40ab84cf2c62219c1f044258b6e1aac020821d102621ac79c842502ae3a5c20783e109863a84afd83289e7316dc020821d10261f343f28f39084b386426784249e7302141de840f018e3a5c0c284cf0265382e75e8e2f1e323a4c2dc803302ae087440987e50f9a02040738e5f018e061447e812b1efa040cafd8f3487ef0dec1db83b90bbe093499b824f04fa0fdc7058ebc9e07104c7bc4e0b9e32006c0078e0b027206c4b1c4e2386ca1ada705c5b91c5e00cc10e88130faa3c6400d800f1cbe039c44b80c1030a04e244bc095012e3bfcb098f7487ef1aac1db83b90bbe093400d801900a2003c99b824f04f609f477085b707ee225c26484c31d9e38fc7948f951f7e010420795fb043a204c3e6813901060c9407381b11ce5225e2db8425006a211c1f0889710da2054705821d1d66039c7274e0b818e06c410e8e36908f103c20c8f8e884b16dc70e8e3300820874409886b084a0f821fbc3b70772177c126801b00a2003c99b824f04f609f477083f71c42211a44bc035112d211e2db88471d823acc70e8e4f006a103c073889787c2219c04148478b6e0edc020821d10261f3443583e10ba60ef403d864f86b62c8a2e9ce33084b102c71c43f78b6e1aac2618e21027206d42128041043a204c3e685d307ee38f22eac2b30c620aa22e9c3252bf639bc7938f9301ce103c04143bd877a0212212cecb07ef57ec19243bd8102103c78e80e71cc50dee1db83b9266e09ec7a383b707724cdc13d8f1304fa38ac75c8041049e3b847a5840f0bbe093402885bb043a204c3e6808301de3d421bcc7cd2c61001ea388007020f041c2da85b31d79041e7c285bb1da5001ea3883e51dc2001c10581071f0a3e6402083f72c4e390c02a840f084a087440588130f9a02140418f2d0f72207c1f28ee11f3251c47c296271c86103c02a80e501ce39dc15782b11e1e3db40fd8e1105c60ef447a8fa90c5e4e0c22c83f507e616242e985d5027e0a541bd83792771109672182671e590fde7ab8ee11f321e0c3c683f71c860154207962b1d4e109438a83211eda0eec79644259eae0edc145890887ef3d5c1db83b900c63cb412685910b36050432583b107763db20a0c7910f061a12083c3e528e2001c7708783076e1e341dc81070dd20fdc38a85c30d8a193c0a08f71084a58bc20a859b1c5e018c12641418c9e3b841db83b900820874b10880d0f76211c03981410b920a2c12348479dc20edc1dc961d1c6617f40318671049a1ab62cd864a8c9f093c136826f2b8638aa1fbc3e528e20fdc3748ee1076e0ee4b13836f048e1724327814104de1c34723414180820502327c3b907ca0edc1b782470b22589ca388ee11ee23e2471786c504de105421243f78dd23b843c183b70f1a0ee435587152c4e0dbc12385c907ee3dc4717826f082a535caff43f79dc2010444b8141843a58844068e330f76106c9df410787ca51c4003820b028258d41e68041112e08744058813101a1ee441a87cd10d61eec711841b122e133c26484c32bd258fc9df85ff0dd61bb435688070c9e041c02a963107ea0fdc041847908460344aca845f0ef7221c455410786ae0f947708e0b1f1a3a5c78183110636189479c8f5f0ef60dd442382fd05f2041c19f563f9dc20edc1dc85c90b9e093474b8f95001e014400d8f1d0272020c07381b31cc557a63558ee1076e0ee4af485c90b9e093474b8f951f26003c00d95fb2c7b0c940da8138abd3106c9df85ff0dde3d2c02a83f508f23d42711c0070082225c10e880d0f761aac77083b70772587471180632c4e09342c8859b0b3a58f4af486712c770ec432555e98bfa17fc377840d1e95388eb0e8041043a20343dd8ee11c6610342ff8e250ce638e244bc041079a082c1da83b70772093c1378245048e570caf4961d0032166c71382a90d1e388c110880b0f72201c3138896ac6b51c41f2963504360f9477094711ee2173c40687bb2c7617f42ff86ef082a3d1cb138e2eac7720343dd83e51dc251c47b885cf0d560edc1dc86712c76180420a8e2f00c6589c12685910b36167432583b12c7b0cb4af08324ac77204c3e683e51dc23dc437785f51e8e589c717803300aa020c1778f18ac5f3b847b885cf0436192c40686710f7617f20a0c3e528e23b841db83b9028258bc7b88f89082a170c71780632c4e3c641268f470b3a1b2c3b0963987763d6ab17cee1076e0ee4206841b1f3a38cc2e180632c4e3c741268f4b0b3a58bc3654ee980823ba2b1ac24f04de570c717442587ca3b84a388f710b9e082c1db83b90436202c409880d103e1ee43e687bb0c0217fc338879f0c96166c3178631049a3dd477f805100c623d41fa8e2f0ca6116c01980a1010505061f29471000e10940a08eed91b2205410d4425876e093c136826f2b860dc4715414187ca51c40038ee1084a3dc42e786010bfe3bb4717803302813bb61f294711f1219c441487611eb6589c78c871f87763d1a0a0c3e528e2001c10d88130f9a202c3dc879f1dc23dc42e7820b00aa020c1fa84870ca202840a081210e3d05067c4867110521d7c7c087611eb6077c0f283b91d2606f40c881411859235e08587b69053170c36585a30c9505060908f890b863b847b883cf09823df4afd869b0d96)))) (q (q (ReplayFast.packedGroup 6 0x3a740034109876e04241b88313049e09fc723831300820874409886b1e620f82422c255043904261db837106ae0104afd824f04fe38f2072c041079a57ec003820d076a0edc7538ea11ebe3a341898eab09861a34072830d01fa1c4c084824f04fe087470c880b00a6224c3db84ab09f610a47578e9882130edc1b840e5abf63a847af8e8d06263aac34684c305e61c4c74485a3014e3a1c2ca859d1d1a37ec0208007041a094415b821d1016203c40f8817112620cc47a8e9926f2184c30c84fb0ce209fc25584a505e23864004810904020394422822a9ebf0ac474783bb1d113d567818e868ba703f42e94f4f89d613d271ec21d102621ac1f08f4f1c7a10647d84f4f843a202c449810501321a342b084a89e971d7c38586ca8133026410e4f2784fe0edc711c71306e138067938e01013118a61de8e5f0c523a4a04cc68d098e04141e98007041a202c409881111261f9446884a909564d6409786b70d721b3c09f871b0a6205b40f987970dee4d3c47f805310aa075c3db80990a0523f640988110fca2344711812e8c5318a47818efe8c53001c78c8251007a57ec7be821d1022234440987e51016224c40f8105041a1e440f682b711ea3dd431484c70d1a23f49ac86b70d7212a4255816d0d9e04fc27d871b0a62140c45a88a9272213741f684708c533c647c4831706261c7c7ad43bd8eda0c4418a86290622001c02083bd11e6205410e8e9d84a2094c78943bd862257842ca86870b3a0c64afd81eb0f1a0ef473b8e6f1cf6130c35b86e91d3a011427a94d309d50ef618a83112bc2168c3438111063257ec17980491e963d7c05383bd0d723d3c77e873d1c423c2a7a7c007076e0ee47a78f451e2a0adc1ae836517593d3e34386b900920104003820d11ca1cf4405881f1ede0adc1dd88f51eaa3d3c7c6c1b31ee302a40634f6f8092388479443bd877a3dbc1dd8f2e814f0ed41dc80a69ebf57ec18c81111e9657842d186870f12079435b8f5f0a323f349bc84451f593d7e0248e209e9701247a58049098613247108fbe9e973f1c25e8e211f993cc620c8fba9d3b001c11188ef850218623b6d5fb000e095c79880410eda0c64af081110d0e168c2ca8311062a087c408880d11a21eec74e8049000e17443c4878311de17fc338813903664d0279cc4c30d6d3a767378e7b1d3a396a477c4170bda1e0c3c68715000e088c14188ee9d3b130c37786b691df0edc4848f508edb3cc4020800704ae1db410f880d0f7623bc00385d10bfe3a743398e8891df105c74e476d9e6201041e680070ba2095cafd820d043e202c40988110fca21ac4688f39099e245c1f084171f62224c082868d26b204bc40384a909561adc35c81f3027e109c38d852f11de1bbc3b681629e7301040038257043e204c43583cd0bda57ec11183b5076e3ce47378e7b098a1a7448b830d1c2a004c00d83130506023279cc041000e095c10f881310d63ce478195fb1e1213141f084171e093ce6020800704ae087cafd8f39101a1eec00385d11e9617fc7d886731e4d3d2e20b8fb09e73204c43583cd000e17442f683b5076e0414262891707c2105c79c830d1f760c5c189801b0026001c1118283011a38ac71683bb1c493ce6343869d079a001c106880b1126201c255862709f63abc7d64f31800e095c10d8e5f1016205c7988e2f00863c0c77f8f19000e174412b82b7045e01440444f319016205c72f80070ba2095c029822f1e063bfc78ec2b71e313c0e1da83b90c62029a74bc5cf082238fe33985fe9c3b387401a802f1cbd3876717803b1c2934e62e785fe90cf018ca9d43f78d364f4a1f2c5bf26650ef67ac83191e610dee1da83b90ba9001e1f283b7077251c4003933704fa0dec1fb83bd1c7e219c02080351c39219e4338eb31dae0c841dd8eba90cf16ec1db83b90bbe09340289337049e09f4770821d10261f344338f1d1c4a3cbc20780850e160d6c1b28d3890cf16ec1db83b9266e093c10e881310d61f341db83b90bbe09340289337049e3b844338e97108e021274bc3b707724cdc13e8e9690cf0edc1dc933704fa219c74bce4706420edc1dc933704fa0eec7164867876e0ee42ef824d003601440079337049e09ec7708e971f3a103c04183e101ce39ec09c81b303623f3419284bd10cd3a5e7708e97081e0c84b164e97876e0ee42ef824d00a24cdc1278083076e0ee41ad82e306ca1c2c6734e3f877a0fdc1bd8f191f120c84b1c4e278b460aa21dec3f706f60edc1dc85df049a014499b824f04fa3b841de8f711d7a38bc749803302ae3c0c0428e0b8f92203410c47cb8e16184a2e9c10510cd0ef61db83b9266e09f413d85df049a006c00c8051001e093c77087cb0b7601041de8e191d2e3a24207821d10261f3404180ef1d390ef602085bb043a204c3f287cd10d60ef41f085d3025e04cc0818105030a219c7058e268ba7055c2e943bd8996131443383bd02ae3ce471f4867876a0edcafd830d0d3a3f1a1dec0410b76087440987cd0996219c2628f39077a382c0db83229e7338f43b1c323065216fc3b196069c17031c1de48679f2a38fc20796308f970edc1dc933704fa09ec1278ee11d82387473f8ed7081e00d40ab85bf2c621f2c3828425025e132c2628ecf1d961c2cafd869b2be1109608181051d6a57ec76543f786f60edc1dc85df049a) (q (ReplayFast.packedGroup 6 0xcc419b837d03e615143cb819b0dee23ec3fb40d38216034a14ac5bb00820882069c6950955026e072809901363d6c0698e5c8317556446640d39d1e01042dd8f330206034c405881310d60a547168f031dfa207c003820d06463c9c7b68f15056e23d47b0862f03160f8420b8f62852b3c0c77e83cd000e083402987b7013e3d84317818b07c210647b1418b898a132c7b395c91ed1034e003821d04a23c5204dc0e50132026c72f8e591c9601042dd81030442202c4098811106a1f9442983230656034c17e86870e1a170cb0c86cb1ce61cdc0c883a081a7040c1cc8131098a132c737858f1ce5026e072809901363a4c79a83230656034c78185c31dfe0dd478c8103000e0ed41dc8251056e56d463c880b06de20d4b0a86ca81a73a4c00383b503be07941dc8f030ebe3bfc7c081bd06ea064478e8c26813701042dd83230656088440987e501363a2c069818b098a132c79f858f1e81062e7458007076a0ee438685c303161d7c365869b1e7e3c4408282b7026233b41ce8d1283173a2c00381df03ca0ee47a081bd032230b415b8f1081a73c0c77d409b808216ec110880b106a207c35580d301363d541ba818b052a0a4c2c6858780160bf20c5c587000d026e02085bb04422044429880b106a207c003810309961a4c1ba82f705fa1634343829505320adc15f809b0b861c3436583570e6e0e84093818b0c521d7c70746939e06132c2628f091e16163e34d81898e1a5862069c5bb0082163c1108103079a202c40987e50262062c0c48191073220d41ab8007041a0ed41db83b91a5233b417e8335066e089c112839f0d2a1a4c3db8c9b1ac6034c1b78d610f461bcc9aa88ff1aba21540eb85011c1e151c6ad458f800e0ed41dc8f031d0e0dd46768587856e3a22215c7a30de60f2c1f8c8611201039604c8ebd1c9e0fc42158eb50b0e39fc0728eb9063e3b5c2c785b700923aec3c483b50f060dd43b180fd0eda04e40d987671ac51db61da873d1d9e06cc1cf8c488ec70dd434782fd107a20e441a889b104623b43b1458f8092163a3b1c6b90e7a3b3c9d78ec31d5e13ec28284ab1d95161e75d8eb91d6a077c0f281210656161c0c281bd0e1a1d8c39b876c8fbf0bf441f88048edb00fc0818f030b863ac436583750d0e1a6c17e8ecb107a1314afe476382063c0c2e1875f1d621b2c1ba868707420bf441a88508b0f1aac75d8eb90b0e1c340728007076a0edc1dc83750ec6309c61d8c4d056e0cdc3d186f3120221845c581fd07951d8e1ba83b50772049c0c58189175e37f400383b5076e0adc15f8bc10c53001c1da833503ae217c5ec861f8f460f2a2c3cebb000e0ed41dc8f031d620dd475982b719d910ae1588e4e87e3393c2158e370b0e3b2c26284c307e239fa2c3ce371d6a001c198835704460edc1dc861f1cfe132c76787631da60aac2c3461f809206c42e9c1130271163e26184c91d963b3c0898e208b0f09847588eb305060adc63b442b9d6a001c1988e4f1e063ac4215837505623aea215c3b5076e34a2212c20129c90ef62ee9608814f08b42c582fa813302640538ed706260c5c9a340a78132393c05380e59e063ac2053c0992bf63b2c34680e51c9e3af426180a72bc239fc1da83b7061a03f400d83bd0d7200fc2128eaf09f612ac44e87e702620ac41cf8eba884b3b0c21f8ec6877b130c34683cd000e083447688d1103e224c25484ab09ae13ec21293791d860ef447a4425800e083430f859b0b1e101c2eb8ec0814f57ec76584c30d1a168c0538eb1084a161c35c88ed112612ac27d93791d86027c313842a8b0f57ec76584c30b46029c7588007076a0ee475982b1056e3aec1cd8cec884b109473f8311062a4d1a215c81f014e3ac40038297077b0adc7594109902e08ba072c09901ca16dc75e40e5813257ec1da83b71d7a3b5c34e830d063203f47658e7f098a00fc2d985af0b0a161c003820d076a0edc34e830d00360c5c75d8ed31c9e3c0c75880e50fbe224c25484ab09ae13ec7578ec3013e1edc02e95db1d81039609881911e963b3a04cd5fb000e02642c285af020e16ec2dc8f7d1f120c4c18c869d1e8e3a4c12985d32b6a202c44980e509823d2c7c040e58952135c38584f4813357ec00383b5076e1db41de8629008203947378e4b020a131404c8e7b0d3a0c4c1868e5b0026006c129821d10261f9409781570112385204cc629077a1db40728e4b2bf639bc26281051bf201043468109043a23f404c4109800e094472b40e5abf6001c07281091f8610ac47782511e5923be26281051c22010410e809910261f94097813102ae06147418e42885757ec7e184c5020a010400383b5076e3f4434e8313061a3d5c009801b04a6087440987e5025e055c0448e428213001c08486e911de10ac1288e1906263cba215d5fb0856174c02083b5076e087440987e5025e04c40c28e3d1d060c3434e8e4702ae1c4c7ac48ef808257ec1da83b7099e23bc10e881310221f9446886b70d0e0c3407e935f1c7923be0208007041a09441298e0111cd10ae262870b1f8d0426afd8109098a132c2678fc71f7e16fc34e842a8213042474686ab11de3a661d7832c91df001c11183b5076e23ba746ce190082001c11183b5076e174c10e88130fca04c40c288ef9c7a0c342ce859511de3a0e0218e829c7b004c01080c69c33) (ReplayFast.packedGroup 6 0x1949e5562782ea0e42471c79f0da219d437b88fb11c5588646288dd0ce9587e389861aac3b006404453a78d1e4e9ab0ac13f294d582e0328404ac0f040c7d655ff85ce17faafec5950b220d0461d801b061941ee109907aa68f12649a3420d8d2a0832a8ed5bb2a3956be33395aeaac31e1cab054cd85ce5332185c5a90615002e04c800a8bdf01042f74e6f8f2e39baabac5232ae93be601e8ef88143194c050555f8b6658829d6c487275954d63cd9534a95307ecaaf54838402520aa34c49729514b762ec9468a0cf4b74833497f83f225faaf8c039043957ae01e821c9f3316cc7cc4e55806e3952a73c2ef29cd537e06a94dea9830ea4a60549982de5262a63c201298d521e10194868ae715742b955e98f422472ac4c27d2b114f660a493d890a3010442844b38dba12caad0c39d2b4155961039564a99307dca6454ff840e53faa62c1f92989245e1e6891691eb083c47a48e78416239a981c7a92605472e2e785d12395578623d80d104024e8ca2d80f2ab87104420b9188ab7b56141328273200956a6282843aab4f01949e655898b7e1c2c9fb55778bb2176c3c955558da20cf2a7bc3a929df0a6c74654e58a92543aa71c5752a721182a6bc1770a3153463c587870d524fd2a59c59f0b2e184aa50c06d0805527e00d81472b795146a28949f090212646e1549fa8a22d4c23f8b78a90b18cc21e54698c5616f42d65451892e125423e8b54a84f09fc04754258bc21012a0dc06903dd4fce244848d09162de29ecc23906a54ad613882772b11455626484cf22a941769ec905d25ba105495a505da7b2419c82b841120b94f669f992dd27b24ad29f9d06720a94f6696e841d25654f561b5836f048d4ad695a92c6a5bb106496e539f881a105c8ca52e1a5c2103420592faa5c34b8420b92dea723174411752dd8836103c96e52b5883a104c95a5067a0ce41c42069062a0cf105c2059066a6ef001c12b82531ead4d7ead380808017002c72f535583fa057a9a9c4db284a54a24bfc525282525f64be897f0b594d3e0fb820103fa2b026f3c55d0ac2379a9a3c65101a2217c42e87db11122374a4280f8a68319942d653278afe07640ee851b0f0e20727efc7a926ed3f3606884870ca211827e3c69d0d953f0e058850b0875302e1ae835b18153efe3d095709f5b1a3c17d4f9d8f4207fca7795949f331034a134f95872e06e27c9c03d26a608727c7d60b11b13e0610588e7273e23d2659c479196521d643a88129efb17ec35b4e0f898e1ada2f9ccd108fa32d22f8c5b504d2383c71f45ef8b02162c2f7941b07c217c4a4f45ef8b02162c2f785f32bd53dbeae6821c9ed309b410e4eed8082587a3e7c7cf10ed180677686009ecf014cad44e3f8b6a09a471f4f638f724db27b0c68d0d6d3d7e02993269eb300e445c4f558ba2014c131822e9e971a5419882fa9e830f4c26189169e7f08143d493d907953cc63f481629117222c22f4f278b66106c13786009e3b09b410f47bd91321ef278ac5650ad213c2788d3f30ded3c2e34786b89e1304fc0ff879b2856504a3dfc7bf10d13bf647d86f69d970bbc7654efba95e1d0276bc35106a60c0c767c23b0b593b2e3d386510402121c760cec1079523a6474867c9d871e9c1e24ec1a8a2217275ad4af0e853ac631784349d4301942014e9d8f361d22747c545092602f40fa8799073e0bbca5094f69d1b1ccc0c083929d171e7438d94b29d135344a714e878a721bcc9f994129cff084c1414e7380de51a2737c55d0a6a1ac42b993f30de5399e1d393d49cbb01741174e55831a4d62725c7270a29390e37085ac9c6f18bc21c4e218b36092270cc63b0875383ea6a821c9c030dbc27c4dfd89f2350c6b0c7b10f25356e0bb851c9a8713e436c84f09a5309bcaff43f58b9e105402a83f498770d041254bd98b9e10543004bc1a73e0a6247ec6e52aed23be1d6955490a300e40198fde907b0a840be838c841b042c17e820d044120e601e837502060a64412881f1076202c17e85850441206e11782f11066206a005c00b1cb1208e128821c8017002c1908e5c8edb4ce4406400b863e01042dd82211016207c41a800b1caa205c0038e5b0662094c3b682fb0b161a1c34a82311cde0174aef8e628edb08540038009021608c473785c90ba20f6c34d8e770b7e18c42d6400b800e0dd40058331063e396a17cc50527c5002e17c82f70b1a002c14c469385fa22f41ce86b88c531e8c04dc3c707e21bca006c09b001a016215fc5b90d1e087417d820d906a202a053c0a7101608742c2858105f6206411640a7902e20d405340598562397a006c09b01ca0ac472580991cb200341568e54801b040c6fc85bb00820f341cb80070eda003472d831d1cf61a3c31482571df208744058813102220d43f288d102621ae40f985450d250036003820d076a0edc1dc833104a634a4670821d06fa0adc15f828f075e0ec4409800d187e350c02c81f7100b53243fbc7c110ad1db608185bb0082131426584cf1cde39cc73d869b0eda0c7472d476d800e0cc4129821d1016205c41a886f05f60bdc2c6858b045a08c4147805100ba398c2708403096a116427d8505085a399a3b1c1f729ed1a4e17d82fd06620df40cd94f3274518a62dd8041000e0834473868f0206202c4098811106a1f9446882fb05fa22f409786b90d6e))) (q (ReplayFast.packedGroup 6 0xb94562579395ae0b8c5dd579185ca2c52bc7c0150046031a67dccfb05c62d12bc6c5f51631394e0078e52af170b8c67e578996f62e0c29e8af2af0f0ebc15956f3875e04d40dc56258f0e1e2cb7951cba39616d4b125785881a34e25c4c35d171125be1ae896eaf070e8ca7e57818e722022511c35b1445206e02e881aaa0b14f4a82483d87460bfc41e562f82ea58bc1c8577f8b86192abbec6c106060c92bbdc0af2ecd5de6a8d8856aeef2ad417289feaeeb1e8c1e34c478736311a204c5e108113bf63d18efcaee70b940fe81f7170d5dc615b8e5caedf01549b4c03326d159763d1965caedb01acba9576b9b4a0d945f25769a7b255fabb3c63505515c5e2df9716aecb1784200575d8b225d72bb1c28505160da4ba94d31827e04f4698430ba7b20c2abb0ca7908ea2992bafc5bd2e2d5d762c9866eaea71e443c3878f0f025d4abadc63308715d663c8878f2eaf029405181eeaeab01a42025753a7b60932b6bd6d710ad5d4617f8e672e9f07841a8574d804204e2ba5c1e307295d263cb853928255d1e1b2853b2c815d161b296ae932b264c4ca93f4ae870d94b395321a64256da0b4c6af02d14e2e29d938a85230a4437b57418d625caab9fc3a52c4d5cf62f69634ac4f0c1cb13573b8d821aa2788d6d10d9e3c42aa7c2150426085caa7572388ea5c8ab9cc78b27b24d740a694252e0613aab9bd01104ce458a445c42102da222ab52c5d90c2d4b8697096a4ae6b084c1405733895e1aa2b98c203090a15dab97c1f7073e4e8c1f89712a97311d4a5c48cf8ac6526439088ce845307cc11483c6ae5b053427a47f7827a05ac3fb5673824e07f41cf8543274608a642d885f0fda1fecb3941698da204f43cb81f310821f04404957b2aaa05a4114572b827a1b44b6c572986d25c02a7ec30729f95c9e1a8834f02920922b92cd2910ea5792b91c12707be44c2b90c175074a5c7e17f8390ae3b084c10b834eace759cc0af571bab821c741ce89070e85233e45988ceae3356841ce816b2a7d5c5e2ec861289a71aac26953418cd24d02b4bc1fb2d2d5c561838390ae271e5c35886f2ae231e443c7810d02715c3e0ba8e66ae170da4b85570d8d5655c2b85c2332e095c2602481389033206417e570784660db4144570586060d3ab81c21707b61a9c2d6570186060d42b7fc13f1f3a55c426396488df3465c20791908deb1be43b586f4adfb1b3c37b55bdab7a09c4ac256f78f365bdab7dc39b0e3a5be6358874281c303840f756f78a7215bab7ad54106792216a4c888529bd5bce28e81e109d51ff63fe819883171b3c0c556f188424a626d8c4751b615bbe1118282aa0b5414adb563f86ca58faa53c26904a2404a38cc79b294d08a638c82290fbd5bb693d9267081a4972b75c1051f254b8697092d508224adab74c27504b6099c8b256e7a0ba593c14256878f2e1ac4b4344578a7e0f7c22b56e5817a0e7caf056e380c60222a9ac1ff1cde1ac43b89534adc3049c0ce564b86de592ab6fc3692d9d152e2a5946cad2f01ecb4b56dd966a11dc59756db95de11dc57356d985221bcab6bc6d12b815b56248847b1a095b4e1ab828aada31e842bb542ba85615c2b67c2ff26b95b360a683549d3b541474e56cb8286136ab64c16b03ad5b1ea51956aad8b01cc1424c8f827a04fc64756c384660a0ab60c1ff03f62c02b5fc30d0651238e2fa88e2ad7b3f84875841b21955aee032846cad73102c8c8568b892a5a2ab5bc2ff06555ad62bf81d90a315ace25084daad634e7c8cf5697827e5a5c9b2d36502c55abe29e839f2c815ab621092e2ad570d74b1a56a984665a9e1b48282a3cb479420691e0ad4b4b84964539fa73e4632b4bc13f2d2d5a8e17f8e66ad375a6c13a826920015a860f08354ad3f04f4aaa569d8a3614540bd93d2ad37467c1339070a8ab1ea4a2a9302ad33512c9aa569787de1b3c26e558183fe5602b4ac7a50aed5a4e3d2856ead23151c28d567b8bea59eab47c41b082a4622b46d001231a106c8cf414b82960932b45c5f52c415a262e795e6ac431e94b108576ad0f14fc3a456858f52529ab41c11903dd5a062eb83f8a6cf00cc694841500aa4d9a9a5c16326961bcab3fc0ef168d59f60a68352acf71e7c48e567980820872084c109101559de00d8088a3cf130c8f35675a65a03ca72ec5d71cb9548e92e903b081e499a0e3c1f7038b0e7c9d1419f82da548caa3419d833a07140cf41658df223fc3f7816182ca071c0b05673839a06629c9d41127260b52b38c40501b60b52b37d66100de19b4a12566d9a6e0d6c5f2566b8f46525ab34d66920820974804566984ea096c8de5667974e0d6c649566584e209647fa549783fa525a023c0470111598e03084eaacc301bc124565f9fea097480245f38be632aab28c06b2ca156fe3d181fd2b7d59760fe8efca32b40048ca918cacb701b42748406acb344dc8aa9158acaf1b4409e93b8acab1e84b29c1ff0aed59368ba964d1ff14cd609e94a6845f4cd41175651868a092ab27c06f08095876008961ca32b103c8ca55bfaaf656fc1e3564d881e45dab25c7810f161b1c30787149dfb0f1c77e885aac7f07f4b1f5649a85615dab23c3ef09b95916102963eac87207c47a5641a8124dd4981563f8f52517c98153d1a8261c849e85639827a4d52b1ac6d10ded58be18881b8ac5b) (q (ReplayFast.packedGroup 6 0x6dc330865f0cba1e1c3c58af316322e0c5ab839f01aa0d2459c8b830e3a2bcc0b587a9073e5e24102855d2f5a1e3ea0983572616546c45f434992b60e8c322955b0b5a55d4a7e8b74836f03840db8fe52f26212c1a483b30f1e2de410388ef0a9a06fcbbd82b28f1f07ec24896d1118623ec3d083b3260e0acc10a878f164e0d7cb9e9580869306dc27c8207260e03841d78349056618ac10a8e8705520064bee85bd1dc75874bb1484b836e5e4c9838fe501c20ebc1598215109619243c78b271dc62de410388ef0a9a5dec0df478f8f221e1c3c7878106d25df4be992dd27b65a9a771c1ff0aba1e8c98387870f02193436895351dc61b04b9f91010ece4f4459b4ee3a5ba4d047719580aa6b07fcb10848f0bda5602425c1b7075e038415982152f264c1c7f2979b10962de41038349164e3a1ca9a8b3703fa0e6c77e4349840e038431583af05661e443c3878f06d25c84154977b015607bcbee88290b7a0c941a496a6aa6b06dc7f2979301c2212c5bc83af040e5e6c1598215260e2c9c74393112fba16f41cd94a29d0f1e1cb17973f25ba5d4a425d79b0f0e212cb908e87166e0d941cd953516c13a1e0ff864d2d152c4e2ca97dc9097193459383650da23a1a0dbc1b701c24c1c589979310963f9417796ab2fc91fc62a187f0ad570b8c61a97431a1d58d642694ed8a8a1fec0b5839d2b65212e98381b701c2212c589c78b06d20ec4159971d2f8218ac32482a900220084bf397d725b9212ebc981b72f3607f47f287a306d25f0457194ed15e22c5c59b83652746212c58954ed9fca2b7c1b283692f823f943c594ec962705ac38e864d0f165684a5e82f305724d741a88b130276158436793b8a9db4c4438e8ae303fa1e8c9d1885b10ae21643f6884911b65684179874106a21aac09d94ed065153ae42088492af60adca5e5321a64252f20dbc1b7072e238ebc981fd1fca3bf459341b7836e3f94bc98b2729d6238cb1a82e303f604f41af87870f0230d468787a3017a150409393552e561fac35587f50ece53ec2a39796ac6b3f94bc98b2729d6238c0fd97e505c630d41cf8efc91c7124c326835f11c65e2aa75c0e1056608547f296ab2e8e19ccbc981fd0f462c9c09e835f260e53acb1a92dd11fe23dc3f7884102be5a7c09082f32f3a0b94bb956ab95e25e4c0fe8fe50f462c9c09e835f0f0e3bf41cc8b3716c2049c9aa972b0fd21fbc355884111fe5a7cabd96ab05e6088c2f696c69dfb1b441af8efd0bda528aba3cfe5164e5e4c1af864d11c62daab63c32b07220a14022810f0271528e09e835f294506debaf975306ae038415982151fca2de4bc98205164e1e84ac094eb0ce612445bc93072d8e2bc4324974708ee0e645aa8b37036e4d02bcec6c106552c9ebce8b26836f1e1c3c086c10ece53f42a840e1836e1984bd597df09f2081c07097e8afdb0b8c5df57e9afbe06dc27c82070cbe5eac3c8878f2fd10386a8781a52fda5cb407057ed8f221e3c11c93bd05095fae2a4946cafd3543c0d29423050a4ef4bcf578192a60b8c4fb57598f462d4c5be8b25166a07f42b186d10736570442b977491b3255417189f88fcf1f9c46c54d1ab2a55c424f86ab29a1347e06880cf1a092dee68f8b7a9bab151429785411ba95b961718c331a425b9468240e18f221e3cbac80e095c70e6c1cf8ae2836f5f7c3c097cb16f2081c2bf81b703660694a3797ab040e4c1c06180c50f0e5e0415797dd0b860da4ab185910b2a0caca11830d050a006cbcf54eb827a2474b1a822311fe53ac14254a3ab7e528cb3557e385de5f8abf3c3692d4e08ec2d697d786065f5abf2c2e31a495f8e1718d0eafbf5eacbef57e196c20b9458857df9ca63a0cbb157dd8c56192abedc3a307255f6623b8b58afaf04e419156dd8ada11dcb6e839b16b15f5649a958112495f4e31597d18c9216b2bd0d311166d5e0673f878b2ed25d4e145828300c65d4ab45d68b16d54f4628f93d116e53a1e0ff87a10aba5e6cba485391d0e22fcbc09640af3b0bbcbd056c7af3a2c5aac0c7a12d8e5602500ca0112b9508e3c8878f2eda508c12656e38506010cb714c3785c630dabe7c39b19e559d6b3a8574af9b0b8c69357cb8ada13e2788c7a11e212b7e1728adeaf93047425d57c7a086103c93257c5a5924b7c2079072af8711d45ac56bf87465afabe0c7870f160e8cba7c2ff2e9e0e42bdfc6d106ba3bf2a75c7ef29d55ef609d813d2e022ca2bc1c16d02d65e0abddc3af06495ee6090832caf6f0b8cb6a963ead030174b40579f80860222593d79f164d2eb61718baca6175edc1b2930aaf6f2b641ad8b28a9c71e6ca7157b585c60804bba8b87073e2efa500c2e314015ece0ec857eaf630b8c4ff57af92a625549fa57adaf1259045bd57ab8d025d7a4b6c2e312d95ea617189e6ac43123cb1057a78aae15fabd2c30f0d515e8e1728956af430b8c672579f85ca2c22bced79b05ca5abc578579b96360b945c0578396725e0c5ba579782da3462bc5c2ef2f155e563fd819caee72c5c56f8b0916365dcc3689791873e3bf25b5d795168d2c4ebc88b6b16252de6bcb8b78af230b8cbc8579785de5e5abc8c2ef1a292de6bc88b7896d70b945b5579985c62ee268fc2e31a3d2ef61718bbcaf2f0b8c68e579585ca2c327f2d7951fca0b8c69157959fca2dfabc9d79305de) (ReplayFast.packedGroup 6 0x2eca445c2e3175d212e15986812ece006477148318cc2197c1d182b90d02222c00b83d5003e25d404496e6831705a45608adb073e4d3c56c81b71062198456685630f2e2b1449189250cbe1974326878b0c8a0da4be085ad2e025ce4564813b15a205ac38e818a906306dc3308acd0ac62b643cb8923124a1934563930b0da25dd442b88092b821c6c5648ad30cbe19743c3864507462c520b4c169036e20c461b864506ca0b8c3308c2b08f6265461c86810cbe30a4b4b8c2f185a0f8c358853f07be5b9c96492c52c16587434d85571c6e5892418c0e1036e0d243228169049e2bcc572892712520d943308ae715ea07f423a8831072e5dd442c88db2d0e2ba2418c1fd0846222c57147f7a16e039c81d416982d21fdc1a481b701c2212c41849378a8a241c3a2484b83e619841b282e32e860e7c9d1885710b2236c49d884b003a24dc4f4493b8cc227ac00f839f126f1a04bb18073017a5782425c8490f2e191442583a319c633b2425c66105660a3444594bd109633aa418c64503e6198432f865d0f160d941718a03140a34242d6856301a220c4bba885f126e0e8c67a816b03ae1e3e09d813d2e521e3a49bc6611a12212e05e847b218120c65028a03072e0e644458cf4857308541594169836e1fdc32282b9073e1e5c0f9865f0cba03843c583652e864e8c42d8857115223ec418856302d20e8c4b18b29163616b4425836906064d74a688b5a90975d0c59181f31df905a607081b70fee191415c839f1062158c0f983652746216446d885710921e5c32f865d0c9a0acc3408215051a52f44258963055224dc49d8b0b127a004401085450b5a5f9c3a4868702d22c72425c0e1056608540db87f70c8a0ae41cf81f30692212c4458efd1269222e32f865d0f0e1e042d694fd060e0e440ec97a6906307cc1b293a310b2236c42b884910b623ec45487970cc22c3c4a1894512be0e8c59794eb2b422c84179836926ba53445a742b9836e0ae433097c316950ae63fb81b701c2222c1cf82b906ca06dc32281b7049e03840f984230746258c2b187970cbe1974338864d0f164e8c42d885f10ae22a447d88891092117c58d8b290b5a20c45ac836906065c049ae94d102765b245994b59ae8607cc5ac94eb16452d6677e8b1c90630bc458588312c8652f2594c213125e24e434094eb2d4e24ca58dc1f3126224f40b5871d29d64f4449a496381aa5d0c58844238cc219c432682b30d02191410a92a52182460c99f85b504163d6494c880b101e0f4441982f10846111c06a836527464a2442f83d511124fd423086872c210ae63cb81f30cc21e2c58783652746215c42c884911b6257c1d18b2f02d61c74a7594bd16420ae41b48f532a35257e330894512861e1c1598645051a4fd4a5e8545165e551ca7e8b50911707cc330864d0f1625844b28b1b16b20d9406a856311165dd442f88571112118422f895f07462cec0b586450f824fd409d813d2e522caa4afc66116b225944b1895f12c21a0432292a52182460c9fa85b51eb2173c21186872b21222e3308b590ac625944b081f30f0e19341cb83991676191442593f5165653f409e888b16ed1fde5778b290fee06dc3308c3308f6158c070839f1a0e0e8c1ab86612a6207cc3c582e306b633cc673816b0e3a546c3f987f11a211fde59481b70cc22bbc619847b036e1984a988c330ac603841cf8d070746345c3ce87f69a2f0da405e90b68fef0b8c0f98cf319ce1fdc1e34d07817a4302594c1b70cc230cc2b18aef03e61e2c58c879d073e0354594835726165f0459c816b0e3a3416a8d890719c71514adb4b29836e19846198b1901aa2bbc1cf879d12b6158c50081f3078e217c32293f503e61e1c3c5978303ae04f4bde836916510b2e338864d05661a0414692a523060b2c11191ca98672d5c1718d0695df5f345c1455580ba08c21a4c5551a2e5e642aa8d17164a06dc330834901c22bbc3c581fb1a3e0d941718c3319de34141cf816b0e3a158c9d1885f10ae075c09e8ce327a30da4a8d4d1781c206dc1a4855515de19843d082051a2e5fb41718b87175e2ecc29e9489090a15d268bc34901c206dc2aa8aef0cc2345a690c0bd2ce9345e1b282e31a425abc6138c2b0736345a690cc3919ea34241cc8d17890a58fa577c6610cbe19743c383a310960acc3408645042a5d4c1ab8aef0f4623642d694fd2f322c940fd82e32dca30cc68b80e7184b0e7c0cfc545033d2c961718d2095df1e84102849115de55b42ba88cb10c25ed2577d58115de1e3a58ad4fd0b592bbe17196af18491e3e1718ce88aab0d240db86610c9a1e2c2aa878f15aa2c545be8aef166a2d4c9a7836515c65d640b5871d0ac603549d183692ef11e3e2aa8349036e19843c587a1040a2c945608ac515922b6c5668ae301aa1c740b5853d0aba1e3cb574b25964a2b8c1b2963f2d5e5b6a592cb3b15ea0e64bec963e8aab0d240db86610cbe1974070878707460acc3408645042a212c9858555164a2b545be8aef073e528a2aad3d11582249456d8acd2ada0e7c2d68477254653f42aa53d19d0e5abcb6d958115c13a1ebec95811655212e1b497c0869306dc5bd8349186e5f344258e8709225312743c2e3291233ca425cb7b186e5f3429e97b11402197c32e80e10f0e0e8c32284910b5a02f4a7e855521d10d265bd82051402))))) (q (q (q (ReplayFast.packedGroup 6 0x43dc68b4c87990e0e64608518f995a0d945cd5183a21e2d4a8bec2ff27f145c647e84f2a2cb406490282632355457e1ef85f508424afa114c1270451453e0ff942aa007443ca2e4fd79fae400a89ac5fb0bf23032887d44d0cf53f5e7fe84511fad43deb7494a72cbd43d614a85bb0082527283bc5b7234540a688a912309864472809c26b200d3fd619683410655095e8148257200a3fd41308ff884af095c13682532025095e12b9040a05340a413b825f04d64592814d02922ba098c8be502984de09548de4ee38bc6092212bc25720113b5e8b885b90b764882767cecf099e13149404ecfa4ca131c92f4e879d0e3fac7f784c31fe53a1e74384cf098a41da743d05f098e41626b8c4c52341352e02485d29a2f352c8148d171fed352e6a593ed22b5352e1378255236934ae814826d1fed347e9f584c7099e486a68bc26f04ae401a684c68d0d71341e68390511ff6095c8054d079a0e461c131915e9a0f095413791c099eb33d4682d18f21ea131c8c94cf5887e43dc267919a976f2edc90c8cf520392ede5db8cf50816407a5dbcbb7204533d62098419242933ce2ec8cef8b7a185a675cc9f0732307a673cce705d60b7c4fe4ce793aa0b944dd4ce399c6408c918841b2431338e6718417083a4072671d0290832487a63ac1390655318e6319029203e103480e4c63ab1e105420d9214989b31ec1728caa97230e645c84c43983a0e6464e4c378912122c5564c33a4ba40ec20d927a985f1c3427c4c2b985641448228417209530ae615841d08364a22615d28d08324a92605c68d0d652ef635397c897731f4c10c4bb7881e488a5d9d1f923f6103c80c4b2997662ca490f840b244d2ece90c9223081a48c2474c7a511d12eb6245847518c52e460b58762971b5bb420b841124b12e261af972a92772e2449d418b8f46062c1e54b8986ca2e22445cc0b11160d945e54b8783fa07dc5c6484b92de212a5bdd14f098644d25bbcd2b06b62f5a5acc7870f165cea5a9c7a7079525be1b2896e96671b14196467b8f4e19ea597d381221d2ca6208841724292c96a2f937296430cb41928b1b822204e22b8c7c70ae12c660f994fa962b0814587c7a928b119de3d3867695e71b1438a4aef8ee20e12511c3692e3a3b5a500c3692e3a0534b3e97011d9d27a64f4844b08824a1a4f4d29b087e4a2a4cac29b02ea0ea41c9498b8a5a0fc24b6c71d02d61ff24b1c3b105360c1c9fc47fd8ffa1d1249dcc4306b62e4249bc30d0655236633586c12fa5222e6058d4a9037175c40d484b9446262a418c83107360e7c626483198ea0e646b8478fad7e0cb237ad75d2fb9108e2239270883f0bbcbf2434995be2bc2165c203069106de0fc937b297905a635885352a65038607081b702d2107c165864512da108a165c169059606dca87851f29ca191420f82e30c8e081c330865f0cba03843c383af05660ae437a8365084600942d48a0513d627bc154961908f61ac4b17927c88470ebc15c865f0cba1e1c21185ac8deb0b8c5008aef1866346c2d683f12e7e33ca20fc169036e0b2c32386610cbe19743c3841f15b6249456689230c8a543ca7285ad0a3e2b4c1f8973f1591107e0b482cb036e198432e94e5086a543c322841f06ca191c10380e10f0e0ebc15982b90dea4fd4b0c8025128a25944a489512ece1ac4210962f24e91bd61d7878708475cfc425441f82d206dc16586470cc2197c32e878714022bbc619895b0c8a543ca7285ad0a3e2dd41f8973f16710fc63ce839b29325194adb42cb82d206dc330865f0cba191c32282cb08465fb449d80d1177a1e5c4b687870c9a0b8c100896b17725b542d685390aea22fc441845f083e10841f88bb688470b2c0fd81b70c8a191c0b486610cbe1974070878705c65b542118b7b11b25e0459287a306ca16b41d7973f056633bc99f839b25324304bba844910b2236cadb4423859606dc33082e32daa07ec32286470d0205a432f865d01c21e1c3c583af05660ae421183652f6e5b44ac088c30fda1bd4bb38019004a5d8c2d680732ae604ec3c7839b2e52337237ac7872e7e5c844ef93f48847280457785ad0a725cfc67997cf2b050b2e0db86450c8e05a4330865f0cba1e1c1658adb15aa24945628ad9159a248c29c8797040a11dc2d68575117e220ca6e94df083e2b4c1f8cd5b095e13ca165c1b70c8a191c0b486610cbe197407087870c9a0ebc15982b9267e0b2caad836507e22df4bd7973f166a5d641cd8369249e110c85743f186ca1e1cbec83f10b5a5cfcb6e85392c810fc623b8944859703840b483af05720acc0fe81b70c8a191c12782cb08460d941f84423875e07f4330878716fa2d4cbd7842307365cfc59a43f183fa191432386810cc2197c32e878b2da258fcac088c30fda0fc4bb38019004a5d8c2d680732ae604ecb948e8707362c721f8c7872e7e5c84bea93f485970ebc15c86610cbe19743c3864d14022dec5778c33163216b43cd80d50a725cfca71857516720fb445f839b271a0b2a1a4c0bd271505a60b48647036d062e1f886f482d3062c0b4834905c62e1a1a4c0e1036e0d240b486451062212c1cb818b2fda222c38e8661127603442b18bbd0f2e1e2c0fa816b126e0da46824937afda222c38e86611276158c3cb864d126e57043688bac926f5fb43cb893692bf15143a2493b85c6) (q (ReplayFast.packedGroup 6 0x3df601e8f7c9123158c2ae8890911b006c09c45ef88ca5d5224ece130bde3e2c2de8f871d7e12747308f1b0ac615743398f5901da22327b8c2b11eb9127675f849d1c6216f47c38f8b0b5e3c6c134821b10161ee476d8f711ee512767c5849d111f03bc78d449d8b7a3e1c75f8d291026223c2b1855d1f5e1272448c0ef093a5e2c4484faf8ce63c6a70fcf730b9e3b6c3dc88d31c7e3c6a2f7ce131f5e387c7c585950b5e112c76880411f923f0472895df1d4a133c2f785f11e5539460208f971db621dc40a88b91e55387e22693811c263e2c2d78e512f6a3f2401a803f087e387c7408ec503663b62bdad3811ca2164c76695c9087e3b129c0cfaf1c263e2c226843f0b5e01047e485950b260a54774880b099e1ee476d938127425ec60d99799809250ee71e8138a7433a6cae48ea2a70339c472695df1cc93ebe7098f8b1f5d3f4e2af8d829f9f130c7cf4faf8b5e3f3c0208fc908963eba7e4c4c31f913f3e2de8ed49f5f113421f8fae9f930f84a1d8f9e9f5f164c2de8e791f963eacae48fc49f3f157c2b0868d09493e2e2de8f8b0832105c2058e451f360194bcf844d1cf13e2e2de85910abe15847c38411083a3dcc71880652c0613847bf868d011e0224127802d008a3a5475f84c7094a3bc410f4f7d9efa087a7b8c0652f3d3b660218f709d5b239c74a8ead274238c2756c043036604e49c08e7d849e086a724c1ab0ba5384e7568e1328e23e2c20b85bd1fa5384e70994711f15384e7568e130ab6106420b840b089a112c21f8e491fa63e7c73e8fcf1f5e1774b1684632c0618bc75784e70a121e4c9ad875b0c953ab6bcc8ead0abe1584a388f8b007e1134225843f1cfa3f3c7d7862f2b923f2408284c5094e22644348ed907c1028e05180a910393b6e2b185611db55ebea1d97ac9db316ec76c57ad8abe158408284a6af335e642b58f8aaf4f0d94b6c5799889a112c21f8e7d1f9e3ebc7c6c0491f19223624e888d101d5e5e34a82fa904716ec411402f805e020abc5c8151a515e2629e839f290d5e0e3d28574a9bb0354a6e5455840a5152bc0d60f10395de61db86db0f25523631f948caee7198caad4e1981663862bb1c06f2ec55d7e30686070b595a3e3da86610afe07742385305a60a093237cd75f2d1e1be2bb1c5e908095d7e8028ffd081a3ffabaec16b297a5486a9095b2aba316e4ae855cdab9a0882a9fc16b2a7e52f2ba3d33f2e8e10e234fc6a30d3e1e4abacc6dd0f261a8c27557539c6e4cfcba3c0d726795cfe9e585dd2eaa01bc9a4573d8bbe092ab9dc6990d2e1e4ab9cc27b27ed5cae9bc87310c760e4ab94c135026e5032b88cde90736359aa21c0d528855c2e2de8612964b1e9c102849516495c0636b86d50b595bb61e581d310b61fb4aa556e984020d6ca8094a8adcf1904be855a38402568aa1fc20101a21e9c3288487287d5b96100807905d2568ead180f8adbb0bbc5a956db8cc25b563da86848fcf1f9c09856d1827e1b3c3d183cb10b61fb445488fb26aa565426386f2aa9707ecaa5544ba8962d4ab63c7a52d8d5b26308828aad8f080c24d8576ad7f008c21d56ab8e4e4de272dcf511cb611347a356a7acfa32041718b02ad3f5f8cbf0569d88025d94b4bc5e50f255a56abb8612ad27589c30d56918bbe0a025b5d78b16d55a2ebe3926eacfb0bbc1728af6aceb39cc16d866d2ec959beadd802b281a018c16d5663960a0bbc66b566184260b72b2fc015003a022ab21c201200555b610083c8a9bb196ca6e956d059153eead180f68fc753ec8a5412b807a08743f1812a831708040c5563fa43248bc265910cac4f0a042ef8612ac43167430950f9a1f24b52b08c59d2ea94446885921d2476133c88855e19ae6362459f8d87194e17dc7655591865a0c8c34e830ca8ff121ca3f558f880e01a440e5583a43a48d42629110ab0318dc21a557da8de123c5b85575840a2c92ab9c60d0c0e4e1aab6c889105d556e30895358f621a12705c5bb098a0414af1413381ce382c040412d8266000c09655338bba185aa98c20b04aa014c775ceeb043153f62ec87ca98270e6c60954fba262103489d54eb99320e6460a54e38166583cabe802a97970d841ac8bca98e70e6c6395239899e43d2912d239244a103490e4b8dadda2e34931840b24d9352e0d98d4aa9a31c9cb4854a78e5a589aa51c6df2e01527e36f970aa93b0d7cb4f54918cb65242a32c6dd293d517e396973e8a971c9c2a554598dca59f2259c5e92cc1051e0a384b28fbf08443ef53ed80ca598a474c8e92d294fae2f1966ea7bb1a0467953d18eca1d7c19653a788a2112c85b538b8dde48ca9c0c01327b94dee2258441242d4bfe54a8aa109422a1a940ccab091e32a293ac9630ccd493e0329424a44f45b487a921899fb313417582df19f948562458cd0a397122c6eb51c1808a5c428dec40b082e4a5a8dac5e108c6582a8cdc44521b92eb65d6919a8f8f123c3e351a3898e43328d0cced073230b2848d093087e424287cd2ff098a45626b8d0f91ae243ea87cc4c3099e43e268fc03b274d2cbe68f8b2f27d532ce2278451243117ce2f9848f1965442e8d091130992442a8d0c4cd099648822b3d69d1c6e00849e985669a9f353c23c8d52a337313c23c8c588f8f1e943e39692a327178c12350f785365f6a5ebc39917ad15c63d285709a2f) (ReplayFast.packedGroup 6 0xd94728807b16b936ae7cd840b1f0d1f167e584c9099a3e1c0e18ea88a171f142af85611ac2142c5444d618ac215745b4cd8f091a2da2285c50b0a0a35843e2849d1c26158c2ad85610af6151c1f18dbf1bee36ac6ba8dbd09160f7c3588db91c123dcc7bf8dbb0826131c3088e311d2a4ef49e64df78f8a3584282849d07c636fc70985090af2151c2178df70cc2192a6fbc55b0ac211c40f687930e022d6c6c0848d1b2a1ac46c94d8196de1ac45b64b5b9b0212345ad4dbf90e6384c2b08fc51f363e1c261840b1b0135863e283d90ac615842ae8dbf0a0a14247218e4d1b6e363c2318df71ac2122c6f24d618ac21574548849d0ab613dcb808d609bef21cc24e8e130f063a041f196031bed393628585090a0a1f14439849d1c26156c2bd857907c639c423284631d02596cb0181ef1bef382472680351bed3a062ad85dd0bca38443c94e718ab61004b4e85dd1c21390e2cd842f080136fe3e28b678abe1584544cd8d091a2d9a3e2c873093a157c2ad855d0c5e1f145448dbf086a10ec00880ad26663e1c7048e4308e221b42bd8e699b2e2dc62468b709c87157c2ad855d0f021e1c330969509da37ae6cb8dc3891637aa6dfc7c5016318bc0584a898f8a18bc6df8a89016302c421d4dbf8f8a0f6424e8e130ac6157c2ad855d03b607740ef857b153636fc6e18df908e2139c1fd8dcf099e130c75181ab1c8539463bc81cb03aa1dbc9a64e438aa64e7427c4df98f16118c2754dc38f8a158c2af855d0af636fc0ee84e108e219846f5854f0aa2124cabe4a898f8a18bc21a8a8909c2370c0f6879108e1370e54484e50c5e156c0f780ad2b512a263e2862f1c26157c2ad9379086a39c4261844d1b0637e42058e6510db13a423281ee8f8b18bc4398e130a0a142428587c50b6e39a42188dc30af615e4276854910da3f1474088731f8a38441ec849d0ab62a24728932b03de119423384eb2eb2390a728ce130b6e21cc01680451f92239e20c8e4490db0f6424e8e130ab621b4544897911ce00b40228e4d2d2a19843c94e4d8b6e38346fb84191f91239e5448979265604e427581110bba3942436ce130b6e0f741ec849d0ab6113443688e7099e00fc1f0848d001a5a543308793128e25e2473c55b1bf63934b4a486d90ca224c4368fcf1d4521b6436881510ca224c2678f9f11ce3b32726cdfb0ab61134726935b2f1e25e2740cea9007e3f2422684191cf23b647224dc39cd210c4709849d10e618bc3e285090a0a3a0426784c31d463f147068dc31ce311347384dc38ab615740d980490ab2191c61b8dc29d03384c43987c507ba14142268ec51d023f147cf889d102a0a5476a4ec58aba0ed46fc8f03013237fc7018d5d05620dd47034e8187b218bc284849d0aba2a0c4bc855b26b639f66eb848b1b0939a6709849d10e618bc3e285090a0a0f642b1855b0aba10e49c18023089a39e46fc8e7112f2130c9ad864b0a8e36b2728c6a90b592476abb85ac8f8b1424282862f07b221cc24e8e130ab61f141f18f871c123dfc2638e95123a15e427685492d2a283c21c86610f2625e4544c015004e04e2507c0112e99247648e8a0f123a1274439850507c638247c385090c5e0f642ad855d086230dc5448dc2986f30dc52c4dc387b225e499584eb0bba118c9a18612951338244398f87093a384c2ad8015005a3afc2dc864b0eb65a54abb86e92b9a4d42507c5630aba4c246e1491d8a1218bc439849d07c63e1c48e8e090ab619846fe491d9c120f642b1855b0aba29c44bc935a8f8b14243e2891c92f3176c36e85ac923b21cc24e85630ab615746d684f90db20f8c6c28f871c12122c38787930cc2375a3e2c5090a0a18bc439849d1c26156c2bc84ed07c63e1c7048f7f2d2a55dc7cf8619113a093c3e28e091f0e0f642ad876f26b63c6c36e86e509ce16b49f38a0f1ee62a244bc8f012ee22472724c4e10a0a56a42d184b490e751c44394e41a68211ac23880a901ba00aa70bc1270ff9294631785ac912312741f148739cfa21cc70985b1087e39a4226844b1c2e02a47408e9b099e10fc73480a91d0218bc1ec88912742012472448918ac23f047528f2b1da20124089867311223944720806509c229440154e9b9d363ba47684e9b8c5e57247748ecc9d0316c47e4802d008200fc7688e811c9306cc0634e17887e39a431785b11cea392473884c31f923e7c0168035112a385c4388edb29a63992724c5052b52004401080ad016237e42ad8fd3096e133c2728e4d1c9207ba734ce9b089a39a274dc44b0b6202dc76280411f9243d470fc4cf1c3d23c635c889b913623c270fce691f4e3e946a58e9a911f158c2af809f0c4e10b2439ce7d1d7e21cc7188d291d7e09bc0198e130b62202c409880d0f721f343dd8edb1ee6223c7bf84e11ce63b9c2e880530bfe124c041488f90261f3440588930abe158434684ad0012223c04148739d7e39f44398f7f1efa387a439ce130b62157c2b0868d2f163a547d78f731db621dc4398815113212b4001810b1ed23cdc1888f48af1716c4263803d1f3e227440a821d2703093c0474faf80ca54ea73ec49d1c26105c208841d07c63dcc71880651d7e3df47bf8e7d098e54ec74a4f7d80ca5824270859d27a6004c0444e7d9f3e224c476889d102a1a342d88f7d1d2a39f4ad3449d8b8a12727c5c4e11f81))) (q (ReplayFast.packedGroup 6 0x366c54496d90de6048409388f918aa236c36082071b3a4de498d853f1f2a1d0a41bc3eb0d361a7435587790eea157c3b7855d103a198441b8d9709da2f8c6cd8a890de623e446d8b591b3a14fc39f4a8986ae0d7c9ae8d32906f0fac2ca94fd106e16541f18a88906f0fac34d869d0d0e105c6ac8f771e6e20dc2218e609ab316541f148378abe158415794a51eee3dfc780810b095a20dc4474a5187b2170c5284c618b860faa5f8c50b0f26207436e842f0b5905ee0bd802a88cb078c232851c96e752c41e34b6fa9e60f1a5b4d6bf0b5922462468ad28e5712345ba44b18abe12c42458493168512c62af8d99091a2dca1f5c4b10abe15741f58e68895f11ac236878b093b07a427543eb8e560fac25884af112219841ed849d0aba358461b8b6e912315842ae846b09c22da2257c4af0e5612c41f5849d0aba224437b83d717e2207443c81e315621c9c28e4bf18e5612c42ae866117e2317e6cf849316892fc6395866109624fca448c5610aba37a46c787270a3a078c245881d0cc23792257c4b109e20fac257849d09621cac2ae86f707ae224452c8878912312c439583eb112212bc3c38d5b2ba512be24e83eb09621cac2ae83db09e21384257846b0cc225ce61b9340912321ccaea846b08da1e1ca8b48738a2a145c3c395248e571cac25883eb10e6127470985630ac215746db8a7114e635f46e386b11b8a1b644488dbf12e6145428b850b03c2177427549739c26127443985610aba158c2588db70e5635f46e386b11b8a22446df8bf107d612bc2b1855d28c635646bc8a7314e225cc630946d0e5e5d7ca2849738a86364a448c5630aba12c42b08db71c261cac6be8dc70d6237146c084af0a0e22442ae84b10ac615846db8d790db229cc538872b07d61274709855b28a225cc3d88c5e9b27049c6c94dbb8302523a6c9c1cb0ede25b61ce896c9b03157425885631c261cac6be8dc70d6237146bc8a7314e20fac439849d0ab20f8ca288d5b1512181c2854d7d89621cac1f5849d1c26152c3938d7d0a3a0f8c0bd855d0ac631845f88973024e3ddc74a8443027201247304d7d8ac61574258849d0e561c9c2b08db709c612bc2b1855d14e629c42ad8d7907c651441ef87ad18bf4fd470487928e5712c42b1855d1b5a1cac62f84b107d612742ae8d3b9506361454288790cc2472a62fc4b117db157c2ae8dce94b32964246895296df12bc9a04b6783c611b2395c5610aba2da4258c3eb0ac212c45b387c50e562d6a3e2cbdd0ac236542468b6e8e571cac3d98b672aca12c41f58873093a384c2b185611afa07640ed81dd0af6146c28b87c50f0a1e1c25c8713103a0d445f68c5f1a760d6cb394d7d896215846be8be1091a2b426bec4b10e561ecc5b395650afe35f4575c56118a612345754d7d8a3e0e7c093877503a2072c3b787fc96cf12c45b34bdd8f5e2f725b6c43f08823e0a544cfab087e3e1a395c4b10ac21cac5b3854716b62db470986b115112db62b08d93091a2db2544ce130ac236542468d808e5712c42af856115120fac3959527264d1cae5a784b1896212741f1872a97bb151cbd994d08e570fac709872b12e7112c261844d087e387a395c3eb1c263ddc22184411cc21cac7c1487988d6207427083fb03c6142c28e472b855e3afc78085b9111e21e475646f7ac4a11aa258c4ed10e612c437b450b8e561cbc2d644b189da12c44398db90a1615242a38779039612345678b6515d20d94bc848ed8cc25f72285c48d16c512c643984ed0dee0fac2b1848b091a2d344b9857f03ba2d84330881c87d721cc24e850b1ce212c427683eb11da36e45ee86f78dee36225eec5630ab6122c2468b4d123b0f646dd842f12e615fc0ec81df128e2d8448e860926fe14624b9c7b516c11bde3bc81cb0ede2f7c1b286f71ca2240443083cb01de2cfa476c50b1ce212c427683eb093a0f8c1ec88731c26158c2af855b1b7a35f447686b105222f8c5ee8be912e610bc3d7872712f215fcbd581df0f2535f6709850b093a39c425883e31b7a0f64245848d07be3e0c74a84bf089e3dfc73c84e1022618bc7578049270612bcb4789571c8123b61f184ed0ac6157c6cd8d7d085e23b42bf87b50f5e192a476c56309da35f42af8d9b085e298c2ad81df0afa081c48e8c5b11da37da258c50b10e612c47e58ec5096221cc24e8ea30a1621cc258844f1f9523b626184c91f8112c67388e130ab61574258844b089e39e405494311c123abc71b88ed09c2138c287955d26b62de478d48ed9efe12fc7cf889311da3afc7b885b9097e1cf46844e79a8e23982258c49d07c6142c7098f83089a39d473c8e130b6e142c738849d1f823e2c2588f970092102c75284cf1d3539e62618f9f113a2054768804111c912c631793831d5e0f642ae84e1096212bcaae8e41055e084c4fb8f0d1dea0adc79543eb90e612747e5844b089e3e1c1f58e789d8b112c7c34e719ce23582751d4331cf139c67388e818ac22d6a738cb4f0a16127470983e31b7a39362af856109ea1ecc2bf82071c8636345a08c53086202f42a08e7529023a92721c561091a0f7c5758df78a823e0a5a7c5610ac635d42468b4e85230d94148491d87b2143c257891c9b7f158c2ae87c51b5936f626784cd1f0536ee30d86190bba5a3a148c779039607543b782909b73157c6e98bf91b06) (q (ReplayFast.packedGroup 6 0x227c44880910aba239c37b8a8318c24d0443c842f0b5a1b84113828e8def0f6c1ec83d70ded239e448809117d922462b0809116b6024444888a38abe13b46e98d8317f20fac3558779039607543b78db906ca10749a5489187d65804451854709da170c1f586cb0ab620a4330973b1c12224422681210019228e04883eb0d561de42af855b039607543b7889f09da228c5ae8acf16c62cfc1b2960126962db424580730832170c05c891d1eed228e2bf81dd113e0a3c27681df03b202441f586ab0ef2157c2ad81cb03aa1dbc451952d091a29342498d870b8619845f848a397f2360c6e9807b06ca4d2a44fc0911d0121ce2af856106ca2ff2436d6fb0f8b0d7448688fb2e2504a6702831d1c0d024609486e9012213d23dec35d2e5d143e34c869b29ad13560c08733072104a6094855d012215845ff80910252379c1f585610aba2a44549855f1bba1aac3ba855b03a2072c3b786c70d8a1afc6f4934109aa143c1f38d670f7a241c489884910c20e0c9d182f306ae0d841ad8cc51a8a5de41a7823b0a151ef629f87428a1f1b6c6a2835b0a7e3ad41e344d58ac215745488a930abe37741cb97111d1a0a8cb8083e68253024409495650a1e135427a809107d61584385848b272e300226ac09107d65804ab284f515d60fac38580b900e6559435581cb03aa049c0ae87eb113e390c28f83df09a91cae39385470f26077c2bf450f87d65804355877503a2072c3b7856118a62f8409384d10f8a36542a38e4c89a30e7c41b44b18bba580a094c0910abe15846f08d8d0abe02442b083eb0e164e5c2458dde8123157c0948091096213b43958d9a8963157c2ae8e68812315742af81290122365c09480910abe15745b8409187d65804287809103ba15fc28f86e9025203740f483eb0d561de43b784b10bda1bc447f88a30f7a21b4268840b1c6a5624bcf942728b239947a68f1f01da4c2a268c6ab09a238c424f808909d612bc00a86970dc22942436c41908263dca3dec3eb0d561de42af81cb03aa1dbc5f18b4306ca4d2c077818a896304a49cb84b08a1f02440ee857f0dd207b41f5855b08d25cecb0c40b98172239c7c34129812207b40ee83eb0ab604a4b9d850f09da1ef2287c0910252089c27181290122089c36c878503da156c1f5973b03c6586428c422783da07a42ad8793044e0f5c1fd855d14b23184285422789d6143c2354129812207a41f5878b08d213ac1ed869b044e13b409442278f1602440f4846909d60fac34d83db08ce078c09494d118c21b2a094c6610aba31844b940b9882e10747184091812204a41478227017211b4476847081730fac09480b909c2139c43684630ebe21ca436c72707d6156c3c9875f03ca146205cc09102520a3c1f5886d085e089c38588ed0b8602e2476c42f07b20fac2ae8661186e4d82113c4f901230fac2ad84ed2c020244552822707d521b640e8c6111d920de2a1951f0fe1024643683eb0252580427695650d561de40e581d50ede151c5ee857f03b2024427084712d1e20dc5ac849318b229545f24b5995ca2b2c52ac1272f4d21b61f581292c0213b44368a550a8e15fc0ec809109c211c4b4788371b4a124c5a44a55825221b41f5960109da156c52a851f0afe077c5ac88372e76585a5acc53f1b512956094886d07d613b452a8b59044e11c25acc4e708c60f9a52ac1292aca21b41f5960109da156c52a8aa588e213842e186cb2e76383470484c5112129561f596010eea07440e5876f106e316c5f38da91aaa049c1ce87fc90db0fac276881d17ba089e330882882530a3c2af8129044e207423686650cc20f5c52a84ed10da2a8e5ac8d9a90db13b42af886d18c2122c54f85ac90db157c4368be294ab19842af855d1bd5089e1ec812907d6157c2ae9601044e12ec270802708e24d042df87ef1b2e13b45f18d9b10db0d94436422787d604a414796010abe089c52a8a50953716fc365486d8abe366c1f586ab0ef21dd40e581d50ede5b64379812711f2315446d820728de15fc6ce851f0e7d0a3e33483fb08e1089e0948227106e11c41fd828e906f0fac33084632e2e1fbe6d5841708223dca147c47107fa0a3c09482270fde105c20e8f7f1c6220dc2bd8f83011213040228e94906f04a43de83ea8fdf11c4273812907d6156c3f78e091f0e20dc3c947ef88e2139c1478129044e0fac2ad84190fde1e4c41b8fc51c8a131425e8ea91f9601142bd886d021a2a260d18138906f18dc1ec85bf16d11fbe0ef87bdac3215fa147c12909f2089e1f5855f0aba13b454d822708e20fec528422795360f64363934082530fac41b86bf0aba1dbc0ea81cb0abe1dd43bc83eb15121a6c34e86870ab615843f78aa3154a301c5e4973b07720edc1da80072c2638347018dff1122346c6a48d6d044e042c2568129051e1ef25e4c55f0cc22d662458df08fdf15743b781d50396157c3ba877907d62a2434e86ab0ab61fbc448973b0cc22bb4b6c848b18092bb61b28aec91231a6c34e86870abe15840038e0d1c0637ec08584ad063e2274702883f1e951fbe2ae876f03aa072c2af87750ef20fac54485950b4613e43f7889095db0d5c9ae835d17911fbe090812706ca0fac35587790abe072c0ea876f0de623fc3f781632a961064576820707c64de498d8f49063a06e2544c69d0b461aac6cb84ed17c6) (ReplayFast.packedGroup 6 0x2ef447e4973a6ba13d20b0c161123b07f4a80490182165e5a47fc8ff286e466247fc443089a462a47cc62f087523de0fe96d08e570b7c39548eda51a4a24208928491cf182c30785ac8017002c72748b9889a111c7d0420d9172110c22392c3248208348c648b99172462c91f92bb041b00e410648b9807611348cc92e3041a4912211c423216242dc21f90b48847108c92e844324b5108e2268422914f16842cc8612912f2ef4ae3832490e716cc83b47d3807208843e980c08c2b16f430a864a90430d8460646158b36164c30a471f8b4e166432545878b4a165c32542f58b36164c309425d842a59820a2c3b90f6a198c3c940eb876e0514b4180598db60d42002c0051e320ed41dc805910e618c415782a91cbe3af401c800704a2086440987d501d609740c28a0e84bb3af401c83b9076a21ccb078f75012e03040738586845717442ff40eb87720ed4439960f1eea025c749818d05c6030202ccf191d7a00141da83b900b23bfcb078631055e3dd41548e5f07a2025c11580eb0e3d08ae01c800704a20e5c1da81df07723a4c8e8818d0432309c1cd825d18720bbc3238c3481d7397c01c8f19000e09441888f3501d60864053880b0012205c11540eb9cbe00e478c800704a208644058817106a0bd4075831f0d1e3e2217ac00700720bd4a988587ac3a38ba12ec8130faa0e6406040eb9cbe3c6400383b5077231e417e800927223e1413f8e2f01ce2c2a02ccf19000e3af41288397076a0edc1dc828d056602dc04c800d1e6a0dd466e83311e8e0c7c7c485b90d1e086c405881f106a161c14940059e32001c7ad82ad1dfe21cc0028e2f00a6096c1588e5f1c3a042475e40059e323d6c00282ad10e63bfc00382b11cbe3af4453803904a23dd447a881f10160862002cf5b000e088c7c2800505060ac472f8f19055a21cc75e8f59101e20cc1b7800704ba0ee402c80ed1ef10166586978d05e100167ad80591e32001c7c2825d1eb60ab44398eff01d63dd447a8821103e4ce44058ebd000a22e2075c8971e32001c7c2825d0ba238241da83b70772584c77f887318f231dc75e8107007222e4405880d103e1eec14b86212d4e2bdcb3e864701d617f4642835d0f465b5cbba48a7ac263af400383b91e3221cc12888a71e8e3de413f80ed15ed229eb098873076e0ee47bc83bb1eb601640768b0906b62b12451c79103da207244fc5bd2a6521e62dc960d043921ce00382b71dfd1fbe38594528ef307f41008ad48e570d6411291aa841f083c04a87b68b0716e47b78d088acf123cbc1455b8f363a72295c105098e1a34255422f8b8a57da084c0950212160c2c0822f052d042610e81091016162440f82968a3716d41378d2929aa2f62084c1090439146625980df2ec5143eb6393752db914060bb82070a9206f2268c52912311196295951887d71dac3b484a109b61404148c8b3114d07561dc866b0f2502e69fa868481230a442b0855f0122158c05c8db509da0fac6e08bef1aee1aac3bc81cb03aa1dbc1b2934b00f62d42147c31726b905fe2ee8400817302e4232829101220fac0bf820728de55940bb850f0efa146c3658593270653fc19081ba82ff02e4148809107d6156c26887af0e4e2f742bf83d903b2146434d87ef2c02170c3b085671c6e18bc2718023015216b40bf872b051e197c5d685411d4a063473a47ef941e38da268c0b908ca0a441f585c310521b2c3da86990d365ad2232c291012213b45a740b9852202441f585630ac2580423284ed0e1635d43f78ea1017111961488563012215242328c4f091a2b9a232c2910a8e13d41f585630ef202446308fc708ca2fac5fb8bf52e5e1ef41ab935d178911961f582910a8e1dbc0ea81cb03a2158c3ba87790d56024428f846509a235cc6d8839f06ca2242232cdb314aa372a0bfc0910ac635cc2468b4c82f705fc0bd429181223b92147cf6b1eba132c748409b8a16294428d409187d60244383809b051e1eb4b0b428f87d60244147829101220faca9385c30eaa57da148c09108ca15742af829110e60d9460148738abe15744398d970522227c439809107d61aac3ba855f03aa1dbc2ae8dc30f5a21e46f7489f87d61aac3bc876f0de521e63be88f711f2210446d8741072e0e7c1cd8c6f1ad24c4cb9082f32aaa351a439c09108cb1ebc14886e90136585c1f54291852202441f5855f0aba1c1c6f6429181221ecc2af87b51545026e048855f08ca21e43d987b5154621e41f586ab01221a7423287b30f5e026c2af8aed012221e43d787b307d61aac34e84650136228c3da859d0b2a184c2bc869b0abe21cc6ce8df305223022439c7790ede1aac379890110c2072cbba839707961a6c2af972f073621cca5393b118e20a6c1728c3090e7157c6a88bd51ad60a462fa82911f8a13047e5409b8ef2157c0e5876f0ac2378c6f0889f10e6026a44fc55f0ac20e5c1cf839b18da4c4c6b248918e8652bcbba446588ca21e604883eb0e0e13e2232c0910efa1e041f5869b08ca16543da87af2bed1bdea5783c888cb11ac232881c885f02f43b1428f8e0e089e2bc84f88253127423840918aba0244448889f044e16540948d3b17d904a644880910abe15746e783eb044e2244048855d0252198473e41298d2e1a742ad855d2e760f9c1db80072c2637fc7018d5d1a7a0dd41988128844f)))) (q (q (ReplayFast.packedGroup 6 0x4a7a601c03918052fe62498bf89c6b10849cd4e31946e36ec5474e2f83ee05b40cc4e218e361e743a141e783ce1e4a48ac3571c3a2452479c5bb2cf120fe2db868f120220fc4798f389c3f59e426195ce9c3b1b6c1a74e1382160dd417e9331275d38360ba838c9c1315842af84ac821300e40844e0793960fbc4e34b5985fe0d3c1a6878516b1175e3d38945124a19440fe8ec08aab175c2aa4e0584660a02701c2e3176d37fe20790d69bf7289c47e8a98893b12742394df78e6e161a6e3c3d707b2371a6f9c5471bd5350e2788d4309d537c61ec83db145636ec52b4a93943623f45494def926a23f44a64ded933223f44d44deb87b20f6c7254de9a1e241e4073923a833702f40cd4de785fe0c92443c29b0565148629088869bcb15246e04de38cda0f5c1ec80df08e537861ea83db24c249fc26192829bbb377417482df1261377649682e31375374e1eb83d90cc211ca54ec5330a4e2a726e3c66108d5259e0f88029003e0f5400b950f1252267c0448967027201ec6e38dd320b613147f84dd3898212f47f54dc787aa0f6c7f79075099641626e0c1772a592d3e29f8527155507c64d381f1150a2d3c3238ddc969f07c45428571a8de161a0f8cdc103e205dc540817514661c840f1816707ae0f6429082050f52371c5468647150e123c5a78a6b08e61934336857105ca27ba6e3c39b1b8d37060f88177150205d451981e302ce370454289490f5208143908dd314d612145a74dd387ae0f64239866d0cc227bc98f8a869b8307c405b81751466078c4a48dc107ae0f64a37950f08da2a345438a6b073651fa6e0c3d707b2033c0688dc083e307c45428dd31bbb543c2c34dd383e251bc5424dc38c8e2a1a291ce670e520c643b341f183e2148c6e18a33055e4f0a6e1d52d150214843d4952d150205bc4bd81ff1b8607c42af9413117e1f044a482af019e03444f7944514d5370e1eb83db027a04fc6e24573884229aa291c97b2a5a2a0454685231b8628cc2b98a8b07362524a438a872c824fa41ab835b06c20b8c50889c913de1b6ca5645739b8628cca968a81151a148c4bd81ff0ae6232c430839b06ca4c0a6e5c0df2675370e546897b129254b454085231b86372c09081bd03ba12447ef82e3298227ba6e5c5231e1229fc1eb83d907b6374c2428dca9ba70f5c1ed85231e1229fc47e8a11027a08143cd96489b8707c41ad8a1105fe0abc1c641f1aa5a2a0498e81c1037e04840f8820712f625245428dc31466374c54685231bba0d5c1b2835b151628446efc2ff00b137761eb83db1e1229fc2758785132a3cfc17189ee9ba72a144bd96a31cce1ca4508831906b61d9c3d6850f150d371e1ea83d91ba5370e0df8207150a54b454083d507b2371c6e18a8d1ba7148c861928b088e4a6a6e1c1bf040e2a143d4894903e24c5ca968dc31501372e2578a6a9b8f06fc1038a850f5225240f893172a5a2a041cd8dc31519371650888fd14fd370e390816f07ae0f643238a87091e2d3c98f8dc194d64cec4f74dbf82e204d40de4dbda94a15ac0dd4db9891e15c26dbd3232a5505a61cd81689b6b54aca1282da9b631d6c3a887929acb170c6b24dab873a4c82286c50d030536a6b578c669b3b1a7c25d4d9b85c631ea6c0cd810d09365e17f83549b2b179437296029b270bfc2ea4d8fa592453426292f49b1b14fc1ef92c49b0317749fe4d7d8a7a07e4a3a4d798bca1b64b014d778a0e1cd26bac5390a66330a6b7c62b0c5a1e4a6b6d6af15b926e649582e313711ab62c886ac9a8f0bac6a34d6b99420e6c66d4d698d8220a26b3c2e917012eb614d8bac9acb199c2d68631267935266a48ba69ac3319c6eb96af1bb531ce18d82b28aa714142a94c4b98e6312c1cf8d6e98e70e646394d51aa565d6c6a84d5d95e20b8c61a4d598da604fc9b2948a9aa34cfc16b4d4985d22b5a6a3cac305de2e9a6a2d60f0746538a69ec69b097510ce06c84328d871af436185ac96ff598c17582e916fd34ee5b082e9197d34cea95933e9a3738fca6a8f5899bb1ec405c4cc585be0ba45884c378b4630da642c2eb05be0ba458b4c799f8e0c8a63bd27b087e49ca638d27b089a42f2637d08d089a45e2636c66301c131863bf878b0d0910ce219881c98a716ec776477b8ebe5dfa204c6610811117e367813f090e1944068845f0ef6136a627c4932a8930e637296cc986f0a7c9ab4c31887630247104c278c6e142421d4c0d8c1a5c02604ce19288a10da603c59d0b2a184a602c24b266e019c99e4c038d1a57421bcc3791025300634d8bff8a0a12ea5fed45b01e92fe60fa80bd29992fde1ad82e52305066e0b5839d03352fd61ad94e897e309bc9b34bef85d60bbc5834bedab6206e25f5d42f00092f8e78a973a8ad315a4a704be18b3a165430c4bd5a9b20c325e4c5950c952f16177848720052bae3249274910f1084390816f29322bac45b81c9110e117a5d6c3a305652dc61ce95b696db0e6cadb4b698d1a0414a0c4b6384fa5eac16d40fb874653ba07ac0f5039203ea5adc3b12fb92d660f083908ec71e740b685310ec52d46068947e969f14842108aea9613080417780d128923f32576c6df06060d52575c57529f2140a573c72d2e290b2e24882ca954b1e64adb4aa3a3264cdc3424a91a712537a52cc25304aa406252ad013235529467679028949b) (q (ReplayFast.packedGroup 6 0x252423d92e925c61abc10681b322864664914810505d23e4a106c95d07b20f6c0b48a331b762a0411485a90b2e1cdc36582bb1bee371c5358421134e252423d92e90d5e081c1ea956921ba25ec1b292710622083215dc16914661cdc1ed83d91b762a042968025002e06142ab8572845305a4519895d0f2e1cdc1ed83d91b762a042968a850a9e07c44bf88c111b60e7caa341f182d228cc4d383a903e105a624e8169045213e415d89a71bca2a0429685970b4a192c6e383f114d510be5b69417281105a624e895d0a7e10bc2b7816915261e5c0b496fb0f8a286a2b7c95d057608a424e842f0e4237943a1853f0d621e5c38e86cf0da215ba3a1c53f0f2e5bec48688fb12de5c4a390c53f0f2e37b44368998885f1e8439083d707b623f424e853f12ba1ac43cb871d045216a42cb82bb0d9622146f289a90ac21d0c404864d07aa0f5c1ec846b134610bc9e3488587ae0f6c8b847a18e420f5c1ed88fd12ba08a46f68de509e515be53c816f0f4215bca3347a18b2e16942108e431cbd1c861eb83db11fa12744ae82bb0b0e14fc358879706e6371c39096fb12a22434489820111f6218472689808e871e5c3a147218a7e1ac43cb872114da52644588743920e5bea390c53f0e3a13442b7c8b1120e1cfa277c1fb171105a638e820502d10a4655f829109a1127615d83d707b613bc47e8a99045226dc4ae8a8d0a2a12745558919094222d44549595131d127615d8a8d045226dc28a83d707b613bc47e8a9912ba379424e8ab314fa1e8423b856f118623ec4c782050f420d94b7f45158a3e37045a744ef857608a44db97cb15663794555895d151a145451384ef14fa10841ea83d9297229a2277c55f1bf60f5c1ec83db1bc6371c5028abb0e421e7c46688ad157e12bc54c449d857608a44db8de507b20f6c6ad849d09dd1c8632d865314fa371c55d451587b20f6c38b87211ab62aaa114c229073a1c7415d81850a2a155c42785a90b2e1b2c4ae8025002e1d0c5408573910a031c1ec858721c2371c2b94885817a25223a1c79707aa0f641ed86b125de4bf49698743088e1314bca891084530e6415d8a8d109e2574114898e909f15142a08a8c8a2b0f641ed884f0f0a221428a484f909e54b4442c1850b52165c15d86cb12ba00941ea801707ae0f6406385871b8e22144a48965128a1ac49e493c7088e113497448858576161c6e380bd0a3e05ac2d4859705761b2c4ae83992b661fec4888885151a1e5c5b8488587b20f541eb83db2d0e29f423d93c921ce130c865484f87ae0f6c0f08f4e9097318c4e242bb857637cc27c446587620cb222ec36503fa5b72217c3df133d0aee6e284f90f5e009400b83d707b251bc15d857f03ba031c236842f134e268c4948527084211ec972442f8a5e10bc4a48a6b017a11ec874442f873214bc4ae85a90b2e16942cf884b045225f4740897684531e8c1b282288577237c232851f09f251bc6e287210abe25741eb83d907b60aec6f187a30c8e26c453b884b0842526454a92ff10aa1b3c96c92e308ba233215dc4650576191c4fe42bb88ca147c27c946f1b8a257415d89b11bda371c4d1865b0f46233a15dc8df08ca147c6e2895d03ee0e642178dc710960aec536888508ea294a15dc7a302de1c842af86cf123222ec42a8861109e23341e482bb0709212e1cc81f712ba1e8c0b783d707b623f442583c710be1fec42a81992932049c4bb442f87321e8c0b78959260e10ba46fcdc308cb147c6e2895d07ae0f643cf8465156e237c326865108d629aa55bc95d07ae0f6c55b48df8e42157c40488cf11be29ac6f189ef189e2522232c95d0f3e147c27c946f1b8a1c842af83d707b20f6c2328ded1d22233446788551346246425789a89d230f5c1ec864d0ca211ac4d14e4fa1963a4c873446592ba19c428f8dc502de1c842d481f707321d94b0c8465109a217c1c2945d2eea0a3417782eb260e0d5c1ae892d2a2624d2232c3990e420f541ed87fb10aa500c2328121098e4aa26e2c647154213e4a37895d0f3e26b4540854102d625441778399085d2afe25096ca956f1b3c3688dc4954f194432989451bc624c2545c6510ca6397c6f189f094f30f5c1ed86cf0da2393a4aec95d09f129961ea83d72282130c897495d951629944ae49b3899e437c0d9914492bb25746e38a79151616a4014859707aa005c1eb83d907b626cc5538df31bca1b2c9e397612586131c09c9130936725746e38a7907aa0f6421097612571257654585a9004a0f5400b83db156e3a446fb8abf28de26cc4ae80c7092602f487390cb2c323a4e26190ec94cb0f7c5324e91956e2a2c01280170b0e37cca378aa71366031c4ae8527017a124c8744e8187b20f6cadc4e7d941601ec49a449d87ae0f641ed87850f0e127273cc1ff2c9139d6248894088fb11f424a8a7692ff1e844bf4dfb87ae0f6c3678dfa9ce307fcba44e6987460bfc1914a9387ae0f6c36786d115252a3e2b0855f151d39964bb813f14d927e606880cf13f139861ce94009cbf0f5c1ed8a0d11fa29b26f7c3d707b637ba6fdc6d11bf527c61eb83db13be23f44f84e5187ae0f6c4e588fd137d37b61eb83db0d9e1b446f64e4d86ca5dd4ab88e4c9c9f2a3c47e8a16978b19445e24e4d873628da725c79d2b453916128900e93f329cc6f189f89c87371c3254e41888e) (ReplayFast.packedGroup 6 0xd841ec8dbb06ae13f422c816905fe387411989cf13964f844e289c91c0e01ec250906482d313f41ed83d91b760f5c47e8a8f004a1b6c162836103fa0d6c1b983571bbe0bfc0b497510276387411184db13e207c454c82e30aa2145441789a903ae0e9453f8a530a52134c24084ff29b91546171944289b70f6c1ec8dbb003e005c1eb84db13ea27bc250808913ce01ec1f7906489b7009436d82ff1c3a088c6ef813b2ea20f6c1ec8dbb003e005c171944310564e34454885709b655b41cb83250e16148e044828a89b71dac3ce84db1556128454644fd858a0d841ab84fd004a0f5c1ec8ddf03d2127401282ff1c3a088c6ef81e102761b6cba883db07b236ec1eb88fd151e07f44f58a6f14fa0b8c28a89a3074a0e3414682c3105639a43f6812102ba01ec525451582da2012269c02505fe38741118ddf03c20e3414682c3105639a419288a10242134a27ec0251bc61452162c36103fa0d6c1ab8025058a378c27e80d1141a14564e3823305fe387227ec4fd06b624d227ec35b03fa0d841628357004a0bfc70e823312590b161ab802508421b6c27e9751058913f606483d707b2033c068849d13d50b16210835712ca0b14012851509fa26ea28ac0c91ba6009406a89c709fb5f04aad42c5884203241ab83d707b224c44ac8aa7058a1276be08472858b1e7401281cf07b60f646dd80d514de397c53b8ddf05fe0b940f08e1d14d6088c29484a1287222dc45d882d10c20b141e4828d072e0e3223bc653084f14e46dc442193be033c49a43f18db60d4a1d6c4971ce908361118b5883e30f641ed8e3082d3502c4e182ff122900960b483d907b608341d68dc7004a13ec6dd8a2f08ea37c2012c1f1041a0eb42d4859709fa1b2c1f884f9004a371c4ae83d907b6155c2108427089a11dc976849d21c911de1ec83db098626ca213c3d507b24b043588a7d08ea29a2210c4fd03e208341d685a90b2e1b2c1f884f9004a155c6e3816912ba0f541eb83d907b610fc22184210d62434c9e381b314de0abc67a8b2f227210a4213894523c60ba45e095b4804b00941ea801707b24edc23b950f087e031c86744a3889a130c872449d898a06cc8a3447787aa0f641ed92bd25d6130c97743ad89f211dc0f883d9075a1454251849d0ebe4b92251c3d507b20f6c251451588ee07c42d4859707aa0f641ed86cb093a128e95c84c325c512761ec92e888ef07c40b4895d0b52165c1ea83d907b613e424e84fb1b7637cc3658a470d6211dc964449d89f208346e381f112ba16a42cb84fd0d961084358849d004a005c251950f018d128e1ea83db0aae06cc6c7449d87aa128c24e44219556108453e44fd8c8e08321d6c20d03e205a428f85270a820fc44b38deb14720eb44d6447787be37c2106c1f102d20f641ed820d148236ec5508515155e13f497f83d507ae0f641ed84af14ee11dc2108523257113f61068515155e0f6c1ec8169148236ec55083d709fa2a542578a7708ee5ab2291c3df14c113f64ae81f1041a05a452083db07b236ec550852709fa1454557855107aa148c9658ef7259d148e4ae81f1041a05a452083db07b236ec550852709fa145455785510d9e05d42d485970a461b2c73396a306260c6450f8143286a0d7488e45518d9e0f6c1ec8dbb15421ac455d87292e42287c55f88a5117e5022291c3d907b64bb421f92f48a2b15c427ec1f1041a13f453b89b100520f5400b8139130e5c8c53044fd841a0f6c1ec8169148236ec4d8802507aa005c1ec83db018e256405e84fd25fe433486f843f21cd13f61eb83d907b612ba251c447259112761ea83db1c9d0fc6427853f0a2a26da106c1f102d20f541ec83db041a12742c383f11bd63a2451c85270e42560c91592350ec20abc18c84a32422475c70991f487e3147c24e820d03e205a44ae83d507b61d7c59784fd0a9a15cc51e83f106ba3cfa27ec029002e04e224ec20d09fa148c2c3875f0b0e148c1ed83d91b7607c44ae83d5165e12742a8970f06220d749039201098647e224ec029002e1272291c3db07b236ec0f885a90b2e148c3658b4f0e41148e1ec83d51d1207c41ed856f074e148cac182af06324fe2291c3a707b60f646dd85270a822a744d687af040e05d429181bc8adf1ca41ed83d91b761c8454e87af07561d9a27ec3db07b236ec10681f10b2e169427e856f0c961ca41d586af0ece1ebc54e872187aa0f6c91d923509864872357c3d503e20f6c5978029002e04e42b9c4d70a9a13ca2b7c5a90b2e15bc36544fd841a161c27e856f8b520e9c0f883d507b20f6cb0c8e89055e4f0c9fc917d13320c642a0958289fb161c39483db07b236ec10681f107aa2cbc1d584fd0e5200a400b9721027113f65458029002e285c29387c714361ebc3b3849d8a9a04e21f8c3d707b628dc47e8a0885774a2c26192a684531e143b3420d89f2161c0b48df3041a28e40f8816912ba0f541ec82e513c6378ca598a2b22be28ba106c20d27860abc477420d87560b94177820d110e24c2106c025002e031a0f8c16912ba2adc51981f1151a0834543879f075608a4177894884530aec1ed83d91b762a04114864d0ca6532c4f742bb8916293a114c55f07b20f6c914922d09fa1872106c1f10c8e2a320f8c3db07b205a45198dbb150225742d485970e6e1b2c15d81f11bee371c5358421134e))) (q (ReplayFast.packedGroup 6 0x13b46f292fe895f00940b4870b06de054c01483d5002e0f6c25785a914a24c54b1e8de088fb054c1ea83d72d16130c2a843d98ada29840468a1f02a60f5c1ec83db027a07fca15847d09e116a601281690c222a1a257c02502d21844543802502d2184453087010e16054c1ea83d707b20f6c76793150b5213b42758aaf130e04ec8a7847d895e11f22d4c3db07b2023401485a9061a36ec1798a1f02a62a5497f86d302864d4a33dc153004a1ba41ea83d7240a47e48fd955f22cd05a60b4807f0e4225020b4c67b00fe007c046802507aa005c1eb808b02d2282c17487430e26318a3a1c153203105a600b801f011619ec03f808d02a61d0c174901905d200943868017003e022c0a9802500520f541ed81690402296c276897514a6293c69881630da63a1c3f48139114a379455f8a568e8701fc390c017003e022c2b7c153004a0f541eb905d0e2640d42b790368cf701fc04689d5137e24b44e2867b0902371c4e3467b938a054c0128969027a07ec33d89d109da371c4e58e071ab119ee0a996848b4b054c27f45978a663f7a046c02506d6023203fc07f12d21c844ba407f80fe250403c89c480ff01fc03d892c89ff1ea4aba408d89fe16944ea898702a6007c2cb83d50b3e005c1eb8a61011a185c03f85872069169627f802507ae0f6c47e867b07e2502c6f185a48e4301f4492467b83d2374c1eb83db11fa16969f0815307ae1c842d28969125a2714703867a8b4b054c1eb82e9129a24944a285a512811c869f0815307aa0f5c5d990191282271403c89748b4b01fc2d246af82a60f541eb92590832499a33dc07b206d13fe27f801f002e256404484ff130e0f5c1ed88fd152a04fc0a9867b155e1ea4a348a608cf7261c1eb83db11fa054c01483d5002e2984543855100f64bfc81a90371bca13142058139223516961f7903689ff007c00b808909fd161e81b840d208115ce0a983d70ae3103c20d926c8adf102c81d455182a60f541eb83db24d2497c207903c89fb1b4c55f4153803e005c044815289b31a3402084d882a7054c27e85508a4717b463143ad8ca62a4433d4153875a148c0a982e912d1148e01281530ade18441ab801f002e148a2b7c92505de261a1d6c153124905a64a08201075a1ea42bb8169118a292c3ec8de310c6279a2a8c15312e913feb648024893b1ec4308871488430ab419242c5808257420f8c7ab15e505a6068848527f65cc20aed16d2abe48620acca5914a9054e0a9815906c224b403d89c482b305640a9801f002e02242cb83d50b3e0f5c0ae861719ce0d84425415d82a60564a05801f002e02241ab802507ae0f6c1ad83611bba26fc4e2901f11fa0fc470381e91ba505660a9801f002e02241eb8de306b60d849e78e51125a271424083ef00f6418a0a9c01f002e02240b4835702a60d6c0ac8e051cf905666f1801f002e02241eb83db02b237bc0ae8e5f11fa03440f8415d9bc600945098a6d0db652b454a82ef287e17b4b83415982b2378c012815d127a282451786db295a12041f78b09148105760ac81fd1bc6007c00b808907aa0f5c1ec815d141a24d4068848107de0b1482a9061088e03ca0aec01f002e0224702415983fa378c01283d707b628ac5058941149623f436d94ad0ac6034452984ff14c204fc3e082ef090e12720a9c01f002e02240b483d707b6108447e815302b228ac4a089e714a613fc0fd80cf0ac204fc3e087ff0fd21f5c45d815d0aa2296c1d697a901f11546090802507aa0f6c5278e87024e1b144cf8a691bca134452b415982a6007c00b80890aa20d5c012870b049e056401286e907aa0f6c812901d20563fdc76b868d1c3d154600f801701120d5c1ea83d702b2318a28ac86329364f120acc02505161844983415382a624c403d89e682a7007c00b808902a6056498384fd87aa0f5c5db44db8f0e1d9a0acc0250c225b4a0a9c4db0446054c0ac83d707b6108447e81691456250452980cf0ac213f453084ff03ae20bcbd494431b8e292a27fc16f02d6295c4cf8de509e113f606782e70ca60b2441788c703ae5b1c0b7816b14b6295c6f2899e89b70d5c00f801701120a0226cc4c32ba112763eb80f8884305a400f8017011200941ea83d706b6282473e89351416277c21082c510c6126482e8611143d0b160fe80250fae1f64462959b143613b45098561027e1f040b7816b142e37944cc416986b60d841628169137e24d40f889df093a286c3d48e7d14160eb4ae244d3a65a218a24ec35b02d200942768a131cfa24d41628361137e0f6c1ec8dbb142e07c44ef82e3003e005c0448a11094240920f8c0251bc628340f89773143d07c649a81fd0f4e0bbc24381f114365cc446287d91cfa03e20f8c935090e00942768a131cfa2c241f78a0a82d305a401283d906ae0f5c6ef81e903e212744a241f182d20f6c1ec8dbb12a205a44a4852702d20d5c01286db2ea2377c1b082c5125a0f5c1ed88fd03e225241ad802506ae0bfc70e823307ae0f6c6f78931128224a425083ef074a4a4c1dd84d283e304ec1ed83d91b762a3c0fe81f102da1f4445484d90a62136a26cca99151a29a425083ef09b1136e0fe813b02da20044598e3483e300a400b818502720f6c1ec8dbb06e600941ea83d703e22a046f8812707de44bc89e8a6522761c2c20b913e82d300941eb83db11fa) (q (ReplayFast.packedGroup 6 0xb7c3ce8359078a216446d87450a522692199c215042e0e3c38b818b0a8a0b7c12ec1f72969065610b8213042a0e3c1c687852d41062e0c5819504ba120c41684851056255a12ec195031609742a6821704260854add936b05aa1e2c326878712ae03240f1954f072a1e94102893912661574290837f0762258419983af124d0cce38e82050aba05aca62853d117e515442487c106660e0a1bfc2170426085491e91dd06fe46fa290c93912860e5c402839b05722584b19854b0a42253a12ec1950406062c12e882f05de2c3c0c5819504ba20bc1778375842e08548f9837523a920be3d4854d105a20ac417839707360e6455c89af057256ecb19864d0a96148454f482fab761e2caa78a1d2c8a0d6c4c2425d8316065412e821704260854add936b05aa1e1cba58a3e905b1534109821526d629d212ec20305de2c3c2a6839704ba28b415c80b7275906560ca818b0a9a29c44158aad0ca2158c10b8213042a56ec16a895309061e2c3c380c903c6553c1ca8a191476085c109821505de1e9c10091f323aa46cc1bfc37d06fe0cd419b93b89057084c10a936a890706540c5854d1056120c4a9482b832a062c2a6849b090e29c2402c9390732249a241c483128519de33b944d1d85200661c84f484bb085c10a838d071e078c3c3825c8f8f1f1c4d087d184022f123e3c0bd16a23a3c53d47c5873655b23d0c3612dc9153606f866d04b90a463698290832b062c109821526d656ec3c082d503ba15fc0ca85470e3d06560c58213042a4dacadd878105aa07740ca857f2f1e155c10a876505650656a37871e831708540ca899303ee15340c58a030f3a0e7c159876b016e27cc1ed959313c11dae10a8575856602dc0cf454d8a9a06544c981f7125e02f40c58a030f3a0e8ca3c89e08317191c0c5454d832a264c0c585450a9906560c5857513ee065428f950e8aeb06540c585390a9b191c5014195875e1d244f0818b125e08040ca89f70f5212442ba88c111b6191c5b68a02838b1c74a5a41958b3200540ca854d13da4ccc501839b13ca12341ef9288832b279410b801d042a00544b5808900f6405c82783752061062e2d58217004e00742cc8015031607140ca899307661dac195896b13da4ccc3d089f70f5e153488084bb125e54ec9d5807b13c91e860ca899313f6062c0e283b30f4225ac0fe850f125d1e8610b835706491dae0c581c5032a264c1d989ed0a66149c4fb89f30f5e44020cac1c5074e27840c589fb0f4e085c0fb816b07320ec4195832502420d5c1e3885f0ff606523b4c7270ecd0716501876b13260e7c0fb818b042e1da40e2885f0ff61e8419581210f8a27841ed89f30a6238ba3e2c39f03ee05ac0cac195016e0ae23d0ca030ed6264c3b489fb074627840fb81c50e3a216446d839f0f4e257a3b4c21704260d5c4b5836506b61da44ff476b8316085c3b583572f751dae501874913c21c741cd89fb0f4e25ac4f681fd2746216446d853f0e891da670e89dc8317062c38f4749842e08541d48e0c831727ec35586c513fe25ac1b2892f05de062c2fa89e487b706041ed43a7842e08541d393f88e8f1e8cad147438f520ba4ad147218e921da43a346f9802e2baa230c3ef1106229423087772c8d134e269959a8de71b4409e87ed108623ec0af949d0de60484ac646af8cda5d6a33dc4e11ce5175e37e87070f2516a62dd85b322dd169636b85ea8b3f1e7475a83c48ae71ec438986848aa315449bd922b087e48722a8d229245e111490c4523802e1cb4398975e8a37249c4c8807d80fa267223fc6612a6911f686092a3031e44a21edc217042a1ccc1ca43d983f214ec2488d2087af5e3c15c43d5990a5a9a0a9cd3b05de0bac57f407f9a8e3522014c49308f22b32012c5bd0c95007e00f9045082a4a3200fc40f081a414200bc3d9005219c40a98025003e005c1eb807f05de4c1c17589551282378c49684ed128a0dbc4a6808905160fbc385847d206d01fe01487a702a600941ed8de307aa2504525848701a23b2c4ba95a32dca17b403f836f0cf50f561ed8de300521e9c1ec815307aa25545398201268e5b721eac3db1bc600a40a9801f07aa005c1eb80890a36251423f85230bad146e01284ed00521e9c0a982012dba216c9a387ed1cca552c4bb44af80f6568a1edc0290f4e0f640a983db095e296c4aa89f92b4601ec4c143db8052054c012801f07aa005c1ed84ed0112167c03f836f0a361c2c23e897514a6293c4a081fd027e3b3cb4c96dc88fb054c01286e907aa0f5c2a8968b0d1a15cc92c9177006a11f4ae8457382a60f54207841324b9146e03f801f002e02240a980250dd20f541eb8287044616942b986f924c6146c92c45a58052054c4ba89e7128207f432993c5271e5b722cfc02507aa167c1eb87430e260dbc1b593d518c6401c4e28a0b044a279a1ecc56d095e00a400f80170b4a0bbc4a0808907b116960148153164a39d42d2456f8b6e0f821ecc3d90add12be2578e7514b512be0148495093225521ecc153004a0f541eb807320ba1c4c357840f24b905a6101849b2999023620a9258805305a4046802506de00a41ec8a6105065dcc98c43d982a60f5c1ea802502d20dbc5c68029804a05a43088a8707aa00940b4836f02a60f6c257925f0e1649943088a511d9e12fc0128029002e261c09c83d9155e) (ReplayFast.packedGroup 6 0x62c17189850f3a0674a41885f0fb6218c05e851a930b084cb2f938513b5260e036941a930302f49be497f83021ccc1d1971e92fb060439995a509720e422b3c5390acd25ee06e802a92f3031406186f092bf12cc2379762845f18bc2e285dd2666003c0088405080e10ec231895f0a164d6c3c986130f5608ba000c001001204ba482c04104d6241447944ab820a12aa302c78b0f021c52301c20b1dd5160630285810c0525de2f09696802f005c66e4975802e35124b7c0171ac91b0e00b86c292d7005ca9748d9802e23624b4c0171819259e00b8c3691cf005c473409b802e026a4b2c0172dcd142e00b850a92bf005c4bc417b802e05ea05cc0170171257600b966e82e7005c0b9495b802e55ca4acc0172e01255600b972892a7005ca494951802e5d7a4a7c0172919253600b8a229297005c5004949802e5da24a3c0172681251600b92dc9283005ca8e493d802e56ba49ac0172afd199e00b86669263005cab0492f802e541a496c017179924a600b9414924b005c9fa4923802e4d5a48cc01720f5240e00b8902922b005c9ce48ef802e4d8246fc017270d233e00b93288de3005c995402b802e00aa2d6c0170b5919d62fa848b0cea1ddc37848c5863a021a45fc03d0d1e5742199c087072e062c10b821307620ebc5128a45136a25840fe8c3902d6033c1e18a970666217a45dc0870762263245bc21704260dac70e47df82061a3c3ef48b598720dc2459c0071da6098475c48b18f0e1a120f3c1e503cd10be3ce842e8bc707e42f1428784020a1a3e2c79d0f890eae1d594ca8ec70e7c3b148a784a22962287c2050a1d208e0208822914316fca7e430b8b560c2a443c36b1bbd221601c88e490e716ec4394779840a1de2332c2012db905162b2814488671994219488381223a7a43dc0911e4921b60488f7a909f024471d484b81223ee241dc0911f6d20e60488eee905f024479e482d81223d4a415c0911e0d20960488ec8900b024473647f181223e8a3d0c0911f651dae0488fbc8e9302447c84747802e0ad40c5940c8bc71e6ca8245a183e61fc22cbc3a52c5d15361b2965c86171b7c185454bab864e7a290c3652cd5140e2f1942289070d7ca54417182e25bca212c35b2b7d0f5ea229392870705648ad916704be3fda160c3af010d0ae60c582e32f46062a045c4910b2d021e0458647010d0a1e17183ca82d31e940b4408787060f5c045818b056a007410980150572021c21289892eee555c4ad8ab503f6194c887828716a5021e15c8383042e022c0c582b507aa021c49589d313ae080432986c5064a0d5c249918285730e0c160808712560ae44e94087803a084c00a80871a2d0ae610087a303160ae405b849329990b063d1818b042e084c16082e50906248c0fe836516a6216c47d86f3126630e41b4894b2e1a0c92241c2c10a06124c241450386ae39fa143c35701120a1a241c18b019e0b9410996c50e8d0b061eb808b0316255c171946f0581109604582170d8a0dbc1924395acaa0d7c37988c285832ab43d4808b042e084c4c282c1050e0c9419180730d8a048455a836502c10b064c282050f520d5c1b7836926e62ad41608a1c8707085c04588a70d8a1c4c192437d8b32168430b437585be062a19cc857271a217c0678201278a0cec0eb419d8f3a55b4a6489268117022c0ce82130502007400a8088833b0d5c15c836906de0674bc7837d06720e6c3ce818b0e9225c45038a4306ea24e21bec18b144a263455e81fd0f4625841bac2e305820f2a0cec19d144a263455e81fd0f465dd4160c6f310b506763ce83392746216c42c82c111b61d040ce87448583085c10a87170e3a0e3c4b88a070de6290a0cec52d033a0ce416083db0e9226aa19cc20103fa248a160c2170d560cac3ce82c106ea0ce45104375a746216c3f682170d560cac09083392c72262219cc6b1057202dc0c58599002a4ccc4a38539019e0b8c2128a83241210fc24142c1824225c45038a432e8228c20cec2b9016e071c42f88590ff6236c2a28217033a0e0c390409f81223d92045c2c1013e062c16f808b067229144b08375091a299a1bac18b05be0dd219cc39b0a42140a045c01d042600548d6916904aa022c80d42c1813e062c15a8217042608544ed89c1072a1e744dc892b235a3c5c8e991f1019e08043e282c106fa217c42b81d72b8204ec19c86cd06aa26f2290c939091a28a2281c18b0f3a0e6c49c80cf0f4225c2241c2b9241a3abcbc794e50e3d0e564ed839b138106560c582b503290e0e090958a86671584a9b419585be26e20b3c79d16d9027e0c58217042a0f6c1c7838d032a1c5c0b381750666276c5128aa9136a0b7c1ac81f7044a027c1c1852f0a050e0e45a88bb10862184acb937307962a5c55887a309da2af204fc33313b6065451283730316089416f821704260854395809f23590cce10b8215071a05d40ca83730316084c1998383072a089416f82b90a421cac04fd15b234a46a49d78627013e20e4412881f21fa20ec405831f090646da290c18b05be0f6c11282131d5e46c2241c87b11c90e561cf899687070e7c4c843338666085c10a838d02ea0e3c38b819507b6062c50a89bd132e0b7c0fb837f8a6252d2199c333042e08541c6817507b627344c8879d03ee1daa199c3db042e08541c78717071a05d40c583331356)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27bc94b8413254927be4f789f38822107482349f18f6203e44e8c9590e29007e00f89d1250927be20a929093db17ac46f49e793ce43024f5c78503e127a636d871493cf03b4073904a93cb021c4f1c1e303ba25540dc434b8446001c45d834b127e16b24e6c9e9139a4a224f0c24b02e6233c0f7495d803625724efc7850efa1c524eed68d13ba3ff420e919093bb105c20c9004835b06b40d281ee93b71e1c450876693ab2f8c45d832a93a7011419649d1a52e106c82349cd93d227324e7c3b9059e177c4e449cda546111494c49cba522412c20792889393184c4e3c9590f8d27163aa8be293870da476f45f18ba217c24e0cbb106ca33fa4dfc0f90c0926f63ef824c9377044401549b980be5aea48fc3b5060a247c01549b7963e0d745a449b58de213aa4d9c9b100c202224d8c3f106a6176c30949af8b7257aa4d6c2e3168126ae1ae8d3485bf2c3416f8afc8a27144c0f349a98e4e060a291c3b50a461b5a4d3c6612d492696222844b09924ba24d1c5bd2bed268685192190886485a4cfcb29249e338a24ac495296d267624b84fe93370db4a8949999d1a2ef2152c07903f60d84a4a866482fb0a940be94be932f01ac03381ee9327106c1378c5293231a3402d498d80aa09dc20a898c931f16c4997498d82ae00c40424989899e314a4c3c1a103dd26164c2898722a613248994987897a12fc89c498596f6455a4c1c4b31dbe0db49ae4977815e07ba4a4c3691291240e481802492e306041c98391267e5c0c6dd4961ac421b2a4abcf151305250e78a8976845f3c5411745d79e2a175a49fcf151add24e678a8d9c92673c546d8492f9e2a4d12495cf1517a9075678a81d481d73c5407549279e2a5d62490cf152d29247e78a97568d3f3c5434f49199e2a4c1248acf152ef1244e78a9576918b3c546fe48bb9e2a5362459cf152acd222678a956e90c73c5449748199e2a536a404cf1527790b4e78a82d28fbf3c549ed47db9e2a24623e3cf1512291bee78a86fa8f273c549ad472b9e2a4dc2086cf1502191b5e78a879283df3c540f7467786ae4ad4ade8d2a8cb71e5cb7c465983ee0e645b79402830f3c544c18404820304040c381308caf16742ca86168c0720343dd8d388b4f00ccaf34255806609547b345998066014c12a80848acb0cc4480451b8bbe185a26ec0392ba10f6e2dc8f0a87a3311c62e437f827e39e21bac6d70daa253a1b9c3b50aca1ebc394897686771b4ca94822509ba1a5440c8e5c867314e47ef433383fa3bf2173c645017218244a742e186c617dc33b42b9a6ee22ca147c39f07362e2a129c31d051d089636996ca838b0e6cb20419d890a121c6eb41958a72515207cc6c70d7e16b2078c2e305d231fa05dc283011d01f60ab8b6880b7041426284a880470c341878e8c803b00740c5802305c202fc04382170426016c1d183af148a24844cd879d2992215c9c6807d140e1cac11288c5063646a48ad93c5236e43f42dc86590cae1f7a03ec087072e085c1098c39146a25c409f807906c2525a02dc01d0316008c17080cf017e021c1cb83af0402016c4da871d033a217c3ed807d01e203e422794b480b7008c0438201003a062c170839700b61c742a294b480b7007402d83730316008c1708213017a422c84a822504a60ccc45d405b810e0ebcbc74023817e00741278087072e02ec0e28960803b021c00e802307622582011c01d0046062c067819500b6021c1cb83af07460ec452289b5040205ac15c8ab90cc221ecaad8abd0f4655b442f81d705ce04f44c642e7810e0e8c45d83650665008e171818a803b0654011818b05c6021c1d78087003a0054493854507461e7449c8b71122621840e3835701125cd2011c023010e0e5c0e2c3af0746249c49c854503ee0712011c023032903fe35583288047016c07f86612ab6021c011848d14c60ebc1d18797133a28a405e85451721008e00a85992666021c1cb8023002a0ebc1d180c7214e02f4659899b0402071207fc08701fe124c1d783a3135e0b9c51f40ff81fe021c1cb818b075e26bc05e879d290503fe07f818a832b24ac04383af07620e8c4c889db032a2704173d4c929da217a164c4910a72515a160c799189d0ae63d38087072e062c24980bd29050356386828280b7016c06a847b091a29220cdc1f50a8a066a06ac94300b611d449f405b8316035402d82e701ff194c04383972c85035606a82c1124d03560c5805b0ce2194c07f8339128624e405f89610f320ae40b5818b01aa158c0438397042e084c0fb83c910be215caac938d2b8204ec16486cd06760d544994339810e0ec402d8185010e0e5c3e340ff8746021a02dc2c100b629d405f82b9157226bc07f8a9f07b628fc38e816b12ae26bc0fa818b0cb6158c0438397042e084c3ce819d10be215caac880902761b3419c8355143903fe4ab89af03ea021c1cb871b06fd02fe1d8808680b7191c109851b00b6597c495938501770dd4495405b8a3625844a182c1124e021c0fb83d1074624e4493816b0f3a093c48f8087072e062c109854502ce51e44b69321122202fc05d82b7111255648b1949100b603fc301451b83160b8c160851b07a30b0400e80230b4e005421c978f0112093c043821704260854140831b214e46cc8ea91f322da408c9148fd5221a014c04a83d10206180a28dc087072e) (q (ReplayFast.packedGroup 6 0x322e9e98b2e973b2e741ad8c8a96db2e641cd8baa950b2db45424c9b99360e6c6614d358dfa1c1c49f977e9a3f427c90391f91a3e47ba635c31d18dd3126624839b18d51c260ef81b88dff1c2437f4d31aefe0cb2695cc1f19b233442f18c9e9a43251c2384cff8cce0b6a67ac7290ba9339e1b28cd6953b2a748c74cdd90062502664d2d5099a4b42662c1f3024e328e2a1896c87230bfc1c887851b2d32762c8859b2c753216a2284b292df08fc4b74c7fa3fe47e421f91fc98e308fc2d64c6faefe18c41594bc98b462f2261bc5a30b2a58ea4b7c2cd12dd0f5e25985e907ad304e45d834e97ef076c0dc484580662112291c7b10a45169e13785a680fb131c03e42e185d60b821d6c47907592dee3cb8c3692df00744b7490383fa2fda099c267026504063168902806f00dc08046f9874e1be24b5d5bb12d5236600e88d892cf164c4b34b738a8a304a4a5c6e5129524f600e893c92470074491472d96f62dca1c7c72d071d05f60fc939481af035c0be4c478082561a1c5c6a507151f7e11187de906f07cc41b44a3887e128a1d6c2e5075930de1af974097ef194c5fb4133806604ca28ac2e30a2930ce1ce953e98270e74bae4935ae3a24d2606d10723f2459c91c920697b711bc2594bd5a38a470c221909894b329644d0c9a12452111c8534bcd86060c8a5e3cc7124c52f1615b8af69783487486780ed2589286e6628a1a89a7125c2694a1b95fe0b8c63e42df85d20b7a22dd20b08b6483a494c3512e3a233a220c441125113062608a1b259d2e9681d826722f110de21a84370b362e4e00c824894af1ec410b868114ad2e2e34086830bbe29aa5c4cc6f22e92e1e134927a91231e5c4484953ae3a254a40dc81b23b12d3e930926b081e40fa40dd259103646e253dca7b24b9113e53d8b4f089e42c208cc11903dd2dee003825f04b238925b9c0071e26096c7154a97952e51546544b7191760c92542ca85173d2d461598b510ba92dbe857844d24992db61b08359178d2da660a839f195d2d7e3d8871496a30e241914b25acd2459258ecb2516392d3e53d9260968319743424a6594ca2f6a510ca2117552c961cf839919452c766098c22961f1c4c27c4b09860a0e321c7c307071d2bce0fb8aeb8f3a2dca55fc79d1df64e8a55ec00d13a92aee4948a99a5ca4b1422390e894c32984b0743d187a20e7c1cc8d56947314e451c4a19815e0aa249cd3e514324ffc4c24889911224e2532c39914c928e63cd94212ded24a654c93b71471190e32187ad1252237c2b44ab985e6568240dc2b710352ade18189248dc31b8436b45e3873a178a55ac5ff29aa23ca559c15922ce3fe412d915c914f198c8c9415982b2229c133826520112ac64cb8248955f1a6c1954a3782ee28da556c135155704dc0154a3783ca079c0ba8a3682c704fc0b184610fd12aa65548aab230e09ac8284aab84da09dc7fd4aa9a4aa45cc1379032878b1e8c1e24aa7882646224dfd1612069197632e865f137d2a8611182470fbf001c3ef4a9fa94212ccace8400953b0d841b18be695334b149db90ce88b7116c9064a97995e32a429e8c14952b021c0df81c1008a05ca549c9ff1b2d2a468c2904f04de4aaa51ec92b06551bfe37f8a3c87170e2c08c830c8017002c0064a7d80460caa47fc8ff14fa423a547c43f21c52a36195956906192a2eb11821e802f1ec463080170b861c52543cba506b63242542c35b19191106227844108964322299c53b0a66306233bc6772b092a0e66d8bab1986332447bc36511ed2a065c394b494ff2f8c3654a7d91fe424253dd3a724f2113485d4a79a13e47fc22691f894ef25642914a7593b24072539c03326bd29c66198a71083a10649314a71a06a105c8204a6f8b221674365407d806201f2536d0cb1bfe3f82535c3b70b5a27fc45d972694d313fc6544a67829a1b946cb4a65851e2e4a531c0051c4a106c7964a6195ce4f9a52dc6a5064929664d0844d087e429252bc8bb12a110965a48425163d2956964946b2261294e56e807b1829293e582807b1959292eaa693489493327438e8cd4948f055c7054a45859e0a02521c6e512912906396873111cd28561da86d70e571cac50a4a3fa4ba1bbc9644a3d927e03e251dc36f093928e621f90e0946f24fc39a454b8a965ac4b5c9196946b4d7473948b18efa22c2519c997048924663ef89188f7b1b443de4a3193fe1b5a517c36b01f21c52516c0670495257600c895c945713b44ab840286ab0d4c187835494531b6c1b581f0944f1eac48a4a2394462b0a512c663056a062c1dc87b112b21b5a511c35b15f128861ad8c96943f1f7c1254a1d93162d0a50dc4cb130928664c284cf27c9285e564835b1639193e3278ace942b1cb42d6495d801e2572370c5690dc216b21ecc1cf07b1284e5748b5f2d5e2d92508c7310b59283628597329417131426790ee94131a7c44493d2940f420484484c3210908262bd8208940b2fec1ad8d3e9407250c2024a01a07649ec20a926693ff1b8c36f85ac8c6f18dc36b475da1b6130c86c47538ea61d7436b47118e061c4436b49cb939627fc823840b208927fe2098419250927f6270840093f73f6c858840f216527e69289033083249324fbd01523b610648ec49f5a8b213da476c8ed237a4a94206929093e747948f549ef93de41444f9904a93df) (ReplayFast.packedGroup 6 0xa2412b808b0f6a007463080b92e0a242212bc25f051229c412b457195d22d742988b64811b02342b8858684bf0a0440d8939011626fc00e87b50d02206c303863f09da16f453b8647125e295c2858e1d02fe2f0c5428ac307be097c511807b091a415a4dfc81b011616f434087b5121226fc2ed85dd06a62a740f48bb715864d2414849bf92120edc00e863f129e27fc609481b811616f434087b5003a206c30389bf1cb618fc4b486d709da142c0bf842311f22324056847082ff05fc203801901ba23e440e49bf9036181c04585bd0d021ed400e8ab30c8e18fc4a782b1055e29dc9b589bf14360b7c1ef89f91cfa125a4dfc7b51e261c2c5b8481b81161a043da8d8110361fdc72d864714f22c945cc968b137e2c1458386b115fd2e663da8e50964b1fdc4df8afc9037022c3da86811b0219c459282af26d62e6416f8a1b07be39f440d4b99a3f247fc5d98c7f181a112c73f4b25a7fa191c5374939876e001454283df17850d8e1b18df08523399c6f8425f97562e5c5cc8ba305222e82045c08b04be1cb63d8801d1681125e583839b15f5097e045825f0f62387400e83031b8a254212fc08b04be001439683b90c2224e45e18a871446125c7918e651c7124e61dc8f131c560b7c20c8f5084bf022c30686070c221ec4374801d0d022c94323863f129e29dc4b48a5701f21a7c3c9850b12722f0c1ac8a850a9e0f7c6c6825f0bfd24e649c87f7137e2c1c57d8b010a72071249cd1f9240e24e42619200964b181c00e863f0562295c07c832495872edc12f827104b24044205900e956b1384bb249399272347a52dc40b20d127de52d8d4081170a0404589f51211264e811916d2462264c90c408b811629c44fb439583fe0e524fbc08b0512095e59282570ce20abc55a936b05bd022e2f6808b0fee2f1c49c84f728b23a249b589f7137e0a0457c8b0515862c0457b82b72bd13a261568ab305022c145618b012d822be43d185ff07292f1e04587f714f226fc1408afc927347e45e3901881171a0c3408ab3055e0a049b58d81011617fca91408b95fa32a416f808b12712ad68fc91ab240a459c2d485d115692fe65808b07038a2bea4dfc9bf1d1211345fc4e899fb6096c84b4e8196022b7458385e315f539fe7c692029b3b02cc6ce4d6d960235b45834e7da4ba03bc81a481b937e206a5e3c41923fd2e265a4836515950236931808d206917fe24684891601095e12b8671178e2e242da85ff10a208722ffc80d0f7617fc2e891b92376113484b4e79815a07ba193c8bb17c60c9a73ac49109fd080e10181f9158101c60f180709cdb394c1244d9b818a030c4a942df85be366a733cb9506ca38ea732c07b172924e66cd89389cbf1a7c25a4e5197c62a6a1b1c36106c62b62727c66319b90a8e15197da9c9b0a8c2d64d41864a3504196425f84be0964138900c84bf407412f91ae9b37366c57e4b9585c62e52721c1350fb538ee1718c829c6b099413890009c6301bc4a94bf9a076096c8dd4a65ab1e05fa147c28f14c92f9e3d38bf89443006c5f3435986b22882713cafd194a1f446554ab18fbe2ac26ffd7631bfd387e7398b588c6b085431a80f89c275cf40ac417da91205f2289c51303dd0e0e8b6902304d647fa0acc38315660564b3247f7a7661fdc8ff4e0b922616b2703c9ff06a537fea2c8401294217941a942dd8cda0b726fecafd092232a26fac0e915f90b7606f82dc9be32b0c1b28b049ae3533c2d64c058bbe301249cc93923f11b9e36b89430dcd2f9e00c8183132d0d3e4ff834e97b75c9c99b463997ca17dc5f346358c6a18e437d46bb83c60b7235ac6bb0b0a1ad253dcbdb282118ce0fe8b528a2349ec81d826f22f1113e2278a7a88cf18cc21c851108ce07ba589c92b16260c326b4cb5307961e8c6fa4c499ad231226b1d243248210349254d05995e0e6c64c402391f2008cafb4c498b86199c36586411be52df6624839f0732358a59ac3a32d6d2aee5be839b166911266b88d048883110455d8df108912d3623c8493169926162bc89850aad37ee49f8024951f11345474df7a50e4a2422190be9be71d543a58a309be311448cd4bf783c22fda6f7c1af034e07ba6f6c4892429008e2ca80229bd705ec28e4de586ae0fc4542411989ae3d8a08ac1150231261628586d69273314c8b344c19272261426684c09bc71d2c3ef88ee91131e343c187148a27144c4444dbb8c6610ea664c7ab0e2918deb2c8dbb199118ce31986369bc337848884d6faeb635ba6f0c505165d12de28284b68893432c22492b89bbf09cc132919e9bbb111c96b4d97a58e365c9734dd3a43245b491992392219371e0ea965105a5287e15b8108922b245450f4b87970e45e26e2c3b70db624fa4e8c64913a1370e37084f49a8b01046a2453b8a7631726e0cd47004936eeb2c915509964c023b9c773296936e63d589d09b6f361c5ef8cf7120634ba6d8c7ab0ecd28c61db8a30979f4a8c874818d22910d661b08359179d36766a88d3a9b2f111c875487590ea4db231dc63b0552135470c4d8f852a351410c4d6f91921b5a6b2cdb72ab9356e5ea909d088e47326abcc270dad0e1e1c38e27061931c614f8c70926b1b6c49a4d4983de0b341f84ce7898648b2410c82119ce2e9a410c3631041351e2cd85930c2d351601c803d210134ee70c84d52c1d))) (q (ReplayFast.packedGroup 6 0x2ac44ff81e31f8611b433740a58446001c0438637123203743d780a50afe35c426d81dd0bd208fc12082d908e20abc76440a58446001c043863728de1ebc2a3857b0ea21f7c4b28963014a288412540a58fbe021c320864913fe0d045188dc71d9a0b3c08d8183014a0aca287c50f05d20bac5a34bbd99fa2e6c6558bbd18f52e66a228e191b9524661d880dd12320a145cc80870f5e0da431b946f18be1d9c3938b6b1a5b3abc2a84c5f8446001c3d787511ca626f25ccc649010e24641428237055e5114b1982331d9e0ad412780dd0f5e0dbc31b8d7128de358471e854709ea12ec26b85871386374c5a68d868b0f161c5b3cd8705de2cfa2c3c44915663a1c439821b10161ee4af285870ce659fa2c3c58725be4b5c7c0913a9233317c06e82850446001c15980870f5e1904324836f06d2154c5b58ec50ea224645cc84f49233088c00387af0a8e15ec3a88e1912322d9c3374c5f81ba31163d783b9010e19043248285056608dc31d82cf11be370a591cb231d3634fa530cd2d0732311231dc215046e0b3c4e340dd81ba0abc156828d06ae39045308c5f0c76345a62fccab15fa539c63d4a619c82037415782ad050a18ee5308b6b0c620d5cbbf8a59196602cc31d831118be374a530cb6b0c620abc15686491d8a29643a8875b1f861f7c5304e4181ba0abc156829b09f238047618ec10c62192cafe86ad2ca25dfc76082cd07720dac1958d651c823b2699f84409d87380427c80dd053a0ee431882af055a085432489590e1a3a741678ec3126617a4aae8ec89d8718c410a8649138d3b0668b952b1a0a3b0274ecd171aa2143c52c436d850a0db476f416982d20702591cb2305de34fa721c4b915220caa720ce950ab1052e11180070b3a052c4934c859d2a22320b4c135026e250206ec35701ba02dc0b48223000e0ac40438c851ac238046d686371a5536b61958ff51332270c5598e8704ea143a6b0c0490bee50ea642cd85167e12446424d2b8d5a1bfc4144c859b0e2cfc177922682d30a1468b9281195632a457e820102d20bbc8c18c7b0c9a0b5a524c0c3018a00aa373cdf30dcd270e1958999165d18de3a587550d8239022fbc223000e390a2a9c9c30965143e57e82ef19550f5e74e85f684bb45a4909901b241634a402a8ef2833b1e9c32c40dd9d960d5c159839707620ebc18d83a301ba38042ac863681bb0d5c6e98e01033a3b042879281288a2cbc8888d170aa611b423580dd1dc506760ce8b2f221613841eb8d171ada34ac24d8cd5183a292412e419d9ac2284c761849b033a345c6428dac8c6f054c31b8ed51ada0bbc6954ed584d209d47eb4ed189c212e2176cc4b163a2fbc1768ae29d9f5114bb189232c220b52766c96511be1aa2765c31d05653b2626d975308813b16659944f245d32ce65990a30896429a0dcc1e303ba06e2761ccc3197a32fc57f978918313b06713930f1d7f5a6c8b6923104de408a75ec74726793ad6629916c9d5b369c1cf8c5888e712cc122919300ce11ca546c171151919be33786d692f703644bd4ea980ce11c2752d2fb2592106c8394ea3a58a314c8ce4e9f88e2036447c44db8f02136a114c77f04513a76953912b098a4a2a74dd34f230539063ef89648947113421f84a298bb390486342dd85ba317274ac1ab034607ba337c7df0cdd35de3a886a31aed28ce12391931466179c4994e919d623a4471b4e938bb624ca748d4ff141d1b9e37086e69d132ba41cc8b309b6f361c6db8e7f89262cfa73ec48d09162d825f3cc511b0e33dc5f38b3e9ccf2d941cf8ae89ccb23fc6298df6816b02d43784a978d5a57dc54b4e4d96260caa723c5b92c1a08822cfc39b0b3d317e79f8c5e9be34b1c97984c325f537762268ddc9b67356c226843f21350b4e28382d294ab3a1c559841d083629526c6c311100320041b848b5862222d26c5d2bf08864342251c4a321bd35fe7dd84c31f61143e6c28d870a1e2cfa6b8c0870c92237c3b349ed810e19243b3878713d921ce43985b90b6a4b52243cb4b1b4e121c6bf4d1f9696124c6d347d19bb636cc3e88b64854b34bc6c38ca717be0a9459f4d079b1631442988d8295231a7c9eb45f795224614629928a85c336246c38ca717be17dc17087770a9931feabc8cd898eb150429f8c2298bb341c7134c138a7e150462e42bb85764ab2606c67916a52f1e5ef8ca700f22cfa5dec1fd0ca6460a5d9d2f125f2130c9624b5d82ee145a51bca0d03050a9609e82a4911b003c4464a33848e28cc12291930bce2d742ce8a37001e006c63a4ba18f0a2e663c586e096e30c444cc84c096bb091c519838b0fbd2d06a758e26964b02f407a4679a89a19e2561c03b21252abe3c2878b0f1a1b824ccc9992bf112ee5de8aaf097526a612387df0e52088c0038247048a28cc3ef8019003626a2559d0f9259a45442619136954f1974a9a4a978a161472505c3df143526ae4d58da0940f281c50591a321a529de92e84c324ed27e65b48a9693cf3cbc73d80e71c8d20668fb903301ce42ba12fc8191c9a097a4dfd5f90e662ef24bbc95703de061c06c802a9273279c07680ef1fb9206e850920f01d2406a3deccad191232bc60a87bd194d161e8f091e723d902ae055897684bf20646b8425784ae2a9c7fe4257881610647ff408b803a097c12b808b0f6a2d0212bc64504be) (q (ReplayFast.packedGroup 6 0xa3c0b288312cf6049c1778ae0880759d406d80df08050596625883116fa0a3c3cf85f52cf6298457186b100f605921ebc0a519c627b44e180a5135227b438689dd10e60abc428829b056a1c44615905d19c600741eb836f06d6278c11093231aca59d46da880b1a2e51442708051102e125cb5e815301ce37c49c8901093db27b40528997a0ba265c6714597855e165c2ea49ed87ae02944d482af13520a6c6158ce327e65a6cb5e8e0116fe125c07390710bea31fc1cd8c9e87af02944d48ce327e65a6c38882af13ba214414d82b520ba00741eb89e304320e2c6da880b00a2205c6ad93911b2d270e1b783d48e23029482e8ce30e22265c4d4d44520ba221676797630b2259c2388c0a519c64174388888506da0f52442c0a513ba0abc9f996bd18561c443868ea5110a202c40b8ce32d36417414e829b056a0d5c1b7836b00fe33ac62193230f4e35446438d5b1b2e3d5499a4711814a338c82e8711132f154c14283d492c741ac22390568e230a6c14e80a51856417467193f3055e007438883d71c020bb2388cce32d360a146a88b7f19d617d46cb43d78c9219ec739863700de17a42738ecd1c0230ea052c0a50e2619bc1eb946f014a587c052871312c638f415780a504f60f5c3d785bd0c265eac2ed82d716d61c4449089330e4e34b24b1c3b1014a0acc00e827b07ae16f438986132f5616742ed896316d62964762961301661be24b1c7af077233fc499893983ba15fa49bcb4d16c211ec6d7475d9ab6397496b92b3088e1d7248fce651d120bbc633881b8732357a39acbd7171d1c4605b970900191c0e49c881a8de3096c12890008cdf0bd401241938322064c84145878b7a15e63a58755124114365bc8fe52f260e54593442586d21092247c1370de23a52212ca5916f23f94bc98b270f460e521ebc0a51c02587a1c5cd332c1d04ce83790e9245e473c8ce805302650d1e3a382d4868b336c669853d18410b869868493091e2d1216ececf09650a9699f82b2834b48bc87480e720dd05ee49989ec821b04346c1852f18a10436293854118a9037661080bd16090296086831d021a0e5c1ab80a5050a345c337952b1c4d02960d280a50d5a2f2408682ad05621c7c06e83af063605ec16e824882f7013ca22850f02f613b41b5824b054a006c645417b8a1e0d5c1b895e109ea08f4597817b222106960d280a517921ab408682b106d20ebc18d824d05bb006c169cb6b17ce2cbc8888bff14b10696052810d055a0ac4a2281a5072e0ebc18d83a31ba6347c6a7871d19662a020d2c10d014a1c7c06e83af056208cc11a8223072e0d5c1b7831b009e0b4c1118a2109ea0b740bd8c13178237a42678ff101ce421a0bdc57b0af2155c0bd81a485bb3a1c0738a0685a7109456541a589ca138c169414f97f60bbc567410d821a0a144b1810d029e345c14282af014a0b5416b81e30f0e0e4c68282dc829f053c0d2810d12c50aee18884d4834b053c08682b3053a3a720a7c10d0509046e62e928e821b046c08681a5014a03740a782af05c20aea0a7c10d034a029406e8347040e088c00382b30c62053c2bc8a330d5a0d147fa824900ce3a521a3c10d034a02943568247049222347fa41a5821a088c00380a501ba0da40d2820705c20abc318814f0d5a2f241268a8d00ce01ac64241a5821a0da405280dd034a043405280dd05660da4356824d003600645b58223000e2f9c446832b22220e1c2bd899685c30acc2fb8ff503490aee3568e6c834b1ab45e4824d0036019c0358e53040e17dc4598936829f06fc9e08a18821b043408dc223000e029438f8d2a821b053c086811b014a0dac0d282bb06562dc415242bb856617dc15d41a5829e0dac3818223000e03743d9893f09da043408d80a50e3e0abc14d82cf0e22390c0d283d105760f5c19584c11a0e57f41c58a9685772234356824a829f046c1b88347068a3fd40a79445056617dc02485d32ec63d3a0a7c11b06e208f408680a502d226a415d82e0821b037408d85790af61cd4287870309da0dac152810d0b0e36b2086c223000e0b3c1668e43165e1434086806b029d1cd61b88347068a3fd428685879ac20aca286c223000e0a6c14e82cf059a1b5c74a81ef021a14320d2d4ff17921cd208dc223000e029438f8d2b06de08dc1198235049e029438f80dd06ae29f4103811b1b7e05a452482b282d30abc16781688237081c15a8223000e1c7c2a48bc909ea288408d84d7055e17dc0628979034a3abca22832b1386247c0c395f90b0d29f653e836f046608d411180a506ae288415d82b316e2358419542bb855e26a460982bb218648449559185209e19ec0738bf1252929f605280dd06de08cc111835709ea288455582b31792155c71e8d6114f92aae1118007055e0a6c14e82cf07a22aac71b86f909ce5572555ca591bee24e462e8b490d622d2a510cd8717be3624697957b1082215c3328b3e93530abc14d82cf02d20f4248cd21b244212fc90e46f98af2355a08dc2b3151a05c414e8aaa814b0ec448c80dd06ae029408d86f892c70d5c37ccd170cdf32ac5de843789262bf208dd46f2a56090408d42d9a67e4dba120c6f90755046e68b8b40814b037404389190f5e19043248637014a12cc67e811b0afe1d9c26d81dd0e4e11c421b8550823712cc111800728de1ebc2bd87511352) (ReplayFast.packedGroup 6 0x3362074d02701d242a20dcc2351281053e811916d24465c94918411988b60972052c0a5284e008e052808f00460c74043831f0232053c05b800d1a55053e011831d023231ba011c023075e053a011c1b900461e443c3878106d2029416a82790bc20464b0e82d105b2038437a8b2908ce0cac2c38b13040e165cab14467810e0b44b0e87910f0e1e043c58279008a0c44044897b00c226e464286e71d5e06a423394d685b3021c1688bc90f221e1c3c0878b05b22654726804512aa02240308c8528da4f8c169d3ed09e9053e0dc830f07460c6c15682b1072e008c1b480a505aa09e412785e102320d5cbee85af029e03845948a592c3a23e46f08db6829f1934039866d05b2296415a85f1088223fc970851f0436202c40987e5029e0b4a212c48b08ea12345aa414f87be1f4449b8b23029e1f8c6b1813d117e148445e42d3902e2f5439a8e5d256106e60528e83014a0acc01183690bc204645e481b90656109416a80e116520cacb0e9767060a0b4a212c7910f020a6c58982d1802659da0dcc76d0149008e4048369014a0b5413c85e1023201cc5e48831075e0cac388961d037202dc157979f001a006c030805f00460c340d688b3040e13cc2a841b9875e0da416881b90566081c238933f261e1092289c4e509c6144a418c80906d2029416a82790bc220c41cb82ad05ae211c4718b28908f09e416b8e832c3a2dac52c862f087637845f34831814a3a0cb0e811917920b542f0807306ae0cac15982f30c6220c4154830505a62ca459397931fca04f4a4e81fd2a850b4e74182d28a432bcc290871d17a520c64ae829b0112004c18648098636029402282d52c3a02244ae806100be1db427c8207116617540d981a10afe1e0c404476d808a1d76446808885b354ac16c45f191fe351410d880b102e1d743b68bd50be2362a3b6c75d087e36cc2268e5d21a91d766ad8e5d21ae37749594735903e205c47a91df1cba469a388c2d705b60abc0dc44a392f611c208dc11b1bee130c25192a08dcf367415945e1814a0194bcf85e1249e19b48da808f14b20dbc07046af8da204f49a5466f95d62d922f0c0a5011e0dbc052806502321ab420384e7011e09e4202952b2c120224022979f2c3a01cc63584f906ae0da42f08b2f1b6e3b1452c8e7d1e461be22f0d69f1fca5e4c59383d70f2e1b4409e86b103fa4d2a2c3c2e11ba513ce5bc8fe52f262dac59393f32ad512ee14e834685b30b6435742d1875e2a32147c68f0891060e75782b282330294047836f023105ee2f0960282331b9c0bd80a5011e04642798183165223640704183814a192408c817b0dce13cc3c0808f04f2587400e946f16523a0c0708d510cce2f741478687011e2ca407082b50a9621cc970946f0f2209e4127873706ae136c15988ed0af60b4414d84f52382086c2248147101620444078183102e234441981ef2f3a12ec35c813b05e643fc55985d10bea1bac11687350b0e0bc2279c08f04f25874032883111691126b06821a82f70294047836f0dce1ebc052808f04f2587400e86410c920ec4224946f1d060dec0bd874b1b8505ee3d786410c9205ec5d084f488931ebcb0e801d0c821924032979f09e60dec388866f0e961122388c9391b691b9e0528e01011d19be67a876689e71904324866e8893271437341198232029416ac36f011d0a3e156876512720b5208cc847051e0abc0528e830e222daca3782e102310a3e052961d09f20a3c5b58884851f0a3c27c80a52c3a1abc224857b08811126423828f09f20294b0e86af17ba51bc324801d0cce0ad40478279049e1e042bf87650ebe13d4159814705a20a6c8e084bb110a2d9c8e484491566281c2e88d1b09e51c46021808f2f3e09e400d8346851f029427c961d051e51bc7418884851f0074052808f04f213e43d788470e222dac1d582d705b6257415681dd01120a3c2bf8013008a1d7c51e44f391fe247c439821b0eda1d7208cc08f04f2093c90c91b3244645b4479880b023213ca423c0a5011e0dbc423899709f119be3b2837b0cdd265e05280652c3a22d6bcf888594b23b142a388f88cdf1d94043866e908f02943208649011e09e427c88310f5e00743888b6b0cde24e416d4831811e493ca9580e08e230ee45b5466f8ea21d6c37089432c050206019808082cb05a476f40a5814a1c4c0b24587adea52a20b2c0a50b7a0bd4b1d8164814b02940b282ad20ba05a44cb450d8f2e595a1fecc39153d05960b2871307fa19bc0b243fd82ca0294b0f83fd0e261ebcb0f85bd003a184cbd5859d0bba176c20f8587126624842bf872703ba3484758946f06d2110471e940f2e120caa20fc005083e102c20c8e3287fb059438983fd02ca02949f985bd0c2617745db8fe50f460da4286441f800a211c71c43fd82ca09ec389952b077219042de86132f56176c16b89332e8e0abc2204165814a05944cb43d7883e5e6a147c6410c920edc4ff8df302f50596052905d02ca05a6a22888482cb00741eb80a519c6417461581650806054c0b484ed06e21384157829d05360bb41479763116a30e41898a54851f53fca95846f07fa30c20b4c0a520ba100c276837109ce13843248c4914aa0c446c685e91d99059620184e709da0ee41ab8369050a088c11a9763288a11bc33682af053a0a6c62281650df205a20b2cc4b16fa)))) (q (q (ReplayFast.packedGroup 6 0x23a301c5b504de34a420a860293a7104c9b449bb8e264ff2431c5051c311c2615b8c7a8d8709e404746658dc226ea1d9c71d073a35f21a9c5bf0e162a8454d41e585de2ff4332414f9b364c741a9402383ca053c32394710356008c1d9828300c60e1c281c9d30111079e43984f883cb023c0a7c1ab0c8e51c4011828b029d07563d58de31b71053ea37864705c251c40d580230c8219241d9808709f21eac6dc84f10e9623bc36184d70e12250c1ea814e83831de41e541ab8382191c1d9808728de192432081ab0ebe1d543a582e128e228f40f2970b2f5624842ed81d51be6079c0ef80071ea206f418c8f231e760cc459341e58d7a239a0d5d471035603143f381c103560ecc022827f065906aea37864707660b8432086490382021c43e8a3d03ca28fc37487ab0c16239c4ac91010f7e1a1c19681352efa225c0d581a3155624cc2818aaf2c3a218a281c6410c92140c45a82b2955f28f41404aab800a39ac7638d7f09ba3eea51fd46f09f107961d9887d147a191c06182af27860794b858c070bb6177c4a98d4083cb0ecc43e8a3d0c92070430587bf03664f420e0c6470766021ca2081c1018a030c3248641147a0abc9e186570c36146c4ac89530e1635020e0c5bd0c8e186c0e094410c8e0ecc043946f0f5619044ac86170cae0b8438489130e4e0792384c005147e3c8a0f2c3b3010e51bc4b2894527c6177449984f1263a13aa0e0c3b303ca0704323837c83cb07943844aa18eae1d345f18e0a953f03149994a97876e0c7c550808a952b4fdc4aec08f011524662e093f6897b246425e895c9483093c4e2c08f0ced26a60dd831b037d1f9e09b804e8e331d7c4ba463d8f5a16fc3a5863d0d022714705471193521bc420c840b04ae39145db46f18de24e12367c2ef09322a222bbc26d02b90dfe19f82232a550d9e36d951483ff29043884077827e0d9c3cd81ff0aee230c45495ab11f61fb47ce86cf151e5854788837f1f7e39bc03b85b11a7204143f3436780f20d9c38c4a8f827e552a546c65108f2460a544c1fb00f61e8c1b296ed2b451186068939908c21f5a540cf3f1b3d29fe1db890894fb0ebc54a44498b72112253bc397056529d62dc85bb24c926d636c89b48d6f16e410d881111a21adcae5868d248d298619882be86f7283c1bd4a558c620ab46b8864a939300e45dc80c092c316fc4b049bd8b7a272234bc6810d0626f45f1800704461a5c34d869d0c220a041918a4d808a0b4e1698088937b1a0c04382e685770c6c15d48c59dbe3aa4126414586d202944588c61118a29341428e010f6a051436b89bd2eda394c03381ad2a1d293646280a52f3e3a0c030805f035a543c70048c5814a0dbc46284f9050a3184458864506de0da43da81450dae26f43ef80e10cc200646b78a58918b02941b7961d118a13e463088b10f6a1b5c3308e3714b1231605288b106de31b434287b5118928fe1dc8a0b94160b7a51ec6470149120e24195412939278617189e0946733b41718b30945f0b8c680466fa69e19ba510cd0105c62d2a4d6c9ad19f1287664c8c1515fa2dcc6574a1997620b8c5654a079cce0b8c689839f185927b659e8b2d143a2d2a1fec4b307f9278e2968dd518c927865df8ce90666349a4eed4a50149276e2e280a493b334fc6ec833317f527468b6902324622fc491149cf81ae00aa4e3c5d104610df630d8d4706fa16f49ee8dc112b224ca378c6f12e6d270e0f1977b2f010a861d182a1056526ee4a1840690e71d7c43949b9949a4d7246fc21300de00aa3dfc08711be36c228ec40317310f9e2db87be822b37b494040af83de045405740718a3a01c46f5434387ce0d0c26a49a994ea27647fe8251201916a62d4916b0b6a487a43ac87511e50576918815d2445265e3d88408931f08cca95498baea618bc76e8438897b132425e92368813102434249758b8629fa288c5111b2d0be691982f919cd0e0e1c18e35174909b61368ddf170d09b6918916d04da47fa1ecc3d9059525c62a2896c8d871b0c4ac81d4854b1f7c12640f383f603ca0d2d383054903b65ba8b831672262c5ab40e9834a03b40744967a49a1144857495da46a130c91d494d98f20cb249cc641138d14465478d8a84ef144413b907104da400213bc27704d6467a042c7cd00120212300c5b50c0124de69a882890e719043ad89d08e2322dc439425784ae465231bc2610e210e1e1098636821f043c54440af815e0e1a49ac36b1269247e00e8cfe908b16e442248e38c5a35da151c7310545236600e89668677085c4dd414382860cea45fc21313c11bce1af86f2916b084c4e746758f3e19d2442c21512e921ce36d8a2e908f1e044ed434b842e0d2a418c73312e10e9e1d389648137170c04d4809810e2592101c2030aed02d60f081e901691f8e0c8920e8327064c5e740ed81de03b47f147dba62a49923e8d27124ba111c85b420383fe080a3b4c7af0a8e1da2058c0b11cf223e239ac23328b11c46377898e8dbf167436f97268deb29dc93e45f1900608f43c589528bc3088c00387da8b5f1dfc5574597a33a4be48748c0325e1161e51f92c68a4330fc1ae8c6889e727fc4a6447da61602f449d447584760a0a239cae316760e6457a44678732319a22dc2ef19d50cae9918dcb08e50b869f982e08327064c23e42d9a8e2029212ecbef1ace) (q (ReplayFast.packedGroup 6 0x13e43c69427008a0b4409c82d3036a152444b40ab800e088c3c683112bf6293404540938d021a0c00e809311760b9a049c683003a0b9c30884f50d021a0c30880e90e3218242de801d0c8602d42ab801d0c12184407480710d021a0c34f86dd0c861c642de80b509f203642bd85690e2e285406985a328e2147c0d182b30156249c09d81e901260a74247409391fa11ac15981850b46048412782a90296024cb0e828106ae047c52c88ff10a2086440988110faa214c0608a3302360e843ce93550fd6236c39f86b101da097c6aa40c1818227b4381839b145d03064e5825f01820e6cbe18a6c823f047c52c8a1913960e6c56d82e307362efa08fcac917a2380c5d740abacb6061c055846f0551036634186810c12184407480710e321d940da85bd003a155c05a84f481a7168c38c85bd1f8603642de811e80e31a0434181df00e22754069411f856604cc10880b58dba2832038c01d0d060b9c30886810d06077c07487651ca216f430494710b461a7c45d80b503c23f0c0d3811f035e1e14308801d0652509cb9c804f00e2155a0d7c1df016a1a042de860901d21d940d3801d025326142ac411f83c6207400e8a6527961b74a328019142a28da05ac0e90eca1a040ef868311761a7c3088e51055a0074304947102520cdc05a965b023e2b8c0278977035e086a05ac8bb003a249c05a8ae3009d0cde30884f484bf01ec246825992c63f82094c5bd01b31d9427a88bb17c61a7c36e8569141a560461381290022008406c965b12ee37bc10dc57b0ab108466ce8d3b267e08cc46241df8d0600741739471001a00143c68611049e077c108869b05a6060a108c00d000a18441278211284e060e00383b50772113445c8ec71e4638e4b0780530305084600683b70421077ea38800d076e1844027942703be084672d8e9908f9077ea38804f284e00341db86110d2e0ebc23e8e5a8307287c782417f83d60032074c0e90c2213e2074c6110d0615fca8781d903b607740ef84f501d218242de86810d06007431f82e704be1b84493850b026620749e5973f0032394c2ea41339c32060a074c6810d0615fc0ef86110c12007427a864312ea07740ed950f0b7a0e5c31f82e705620ab4a2086e10d3e249ca2387170a1613cc76f844108765874507828109820d5c76280e913c627842b840e981d219ba069c683003a0b9a028d22f00a21c4c2de9739239e0964a13906f0d021a0c0698d8125b65104962840f15fa03a415791e905ae1c22069c681245e014438985bd2e72473c12c942720de3ed434185ed003a0b9c34f8be31176467497892f9249216e410d80330216204c40882bf0fca234419b80d32bde52948a490e902662ce472a854c81a748bc02887130b7a5ce48e782590d021a0c7da801d05ce2f8c97c919d0b72086c40588931176492434f92f10c1218fca13906f00a64b145d98ea30422103c06985af25b613ec0bf40519f6a1a04341801d24f20d8c127860905ce1a1c34f8be31176467419492f125f2492419285b9043657bc1e9810b05620ab440592c5176643a454c91e9106a224c020820f1202159406984a900a20cbc8e784fb09ae093428e898a86c749e42de8429011e2a541b194a501d110a67da863f12d21e143408683003a1ba4385852314ae254434f842913ee0ac419485972bde2eca214c6811f6a1a0c31f801d12a21a7c9788a5724921c2c97c86070dd225a43c285bd065e29ac1a7883f06a24b14a2395ef055a3fd2108c893258a01041e68fb50b7a1a04341801d127e1e4c2d6850b0d3e4bc45d9821101a6024c2148dbb25c9096612c825b24f2509c83744078b8601bc2f4840709ce101477082130e0e24fc2d686990d3a15a4336898286a307a41a88a2c8423084446b44bfa40647f422291f885730ae43ed928285730ae493f84c324c10ae698a84bf24bd07ae15881eb0ad60ae405b8099155d0ae63c887830d0a0ae4300c00704460edc04795ef1c46022a15cc6090c2200740f587890f1a012405b94a5129e026435485d309f2352ca8741eb97060ae419081ea85730c7c5be8f571d72001c7158f1315662faa0f5c3b706321d745be831f0c020ae4003822303d61e241da87830f1a0ee453f81f10d8e0d6458e8de503662a7c0478a9707aa14fc79446018572001c1db8ebb1eda3d1479985d127de288c1988601172e01ec0478e2c97071d740474b7d8eba1e243c183b9011e57bc3858a970c351d765be870b063e16fc00382230f1a0124140875d05a613e4a37960496fb0c7c5be475d80921d725bed6ef000d25ce49a897296eb5e7c31ec063017515e62e1863d0af12dce168979f09f25c24030805f040e261a5b8d7170b7e1a6c4924b578f6a50b25aac5b70d712d3638e81f302d6150c70b4b458a7e2a925a0c545154907560ea864a967710746fa490ba9e2242a59cc68d1c1d2cbe59f84911b092316739955d11892c9e74f8eb092d31a0c2de801d0f26244c4b486189647099c9b44a4784d6291a3e5c5bf0f952c4e30d93f701152bd62dc803304d6087222fcbd91a720fd4af2845f2c612bce7c78e3e95c7509c19449d381de274a559c5d1104620343dd880b102e16ec128841b1eaa57fc7af4ab1808a174a557c0a506492aae2598aa1855e05a22a9c28b15420ad42a94aa185e219c416c402f80aa103c0174a3f84fa) (ReplayFast.packedGroup 6 0x984072800500760004003800d01323c4c13085ed04463acc10f880d0f7602ec00680991e26001400085b30bda001c5318e250c6e014cb158082801b003404cc0a5000217b40a0400d800217b40038223017600042f6800704460ee4144800b81160f52000c005076a0ee4000800b020e39dc2238fa92c1e0aca005c00b020e000400283b507720accb0788b88017000404c800b001a08b45574107816e05fa000c109000200340838005089a001c11180a500ba023c3788182820f003400288b90c5e16f40038223020e58ea084c00103d6042472b822d000a11442238f291e421d944d1422d80ba1802084c00704460ee418d810907aa0a040c7c3af0ed9042618d80070446041e04580a780ba023a000c00106420004003822306360a0c7ab888914fd000600380051e5a3b4c411881111a2204c3f2880b106a205c40f8251020e3a9c118803b1c220ebc1d880a71fa2133c01b82ad1e1e025415b8109052e002402b80010b12163431086251f2607cc11684dd0a1a1ae2053c0071e5a3b4c1288e1104460edc3558317063a3d0c1418f5702060cc417b80a705f6304464b82bd0d22063c1e0971a846305fc73b40e5800e17440028099001603940068041043e07ac4058e7b1cb2205c1988230801705fc00544bf8d36577a25bc74d0eae1f7a247c5df17b5084e10989250cc61b7c45343f789c20fda017c7cf005d11f627084b700423922237c4d70d2a016a20fc4cf083d11ae0c690a688b7329c1748b3e88730ba422d442983ee187a20fc5b702061a3c349441195fa11ec65243e787ce15ba204cce3113e2eda1ffc2d928e219042de83ff055e102403b8a7888130a7445a8d5108450ffe2de82b307fe01dc204859d0bbe248a204c6410b7a021c30988ef0f5635c4bd893d087ff06ac32087370b7a021c8fc916700820ffc74182810bbe184c2d686e911de1a1c723920687ff3c4c32085bd0c36185c1be87ab097e5aac4894231857e002411840ad815a25ec21c4085807a26bcaf180851025071645b81c487d316ccbc240b58b5602d20bcc17916110f4e32289da874306a40f58986823327bc08c41438286565a1cac21317150dee9b98d6886db0ee431d436386da0a2a19bc3b91a910b9e12a8d80851f16e414740b58b3a02d210ac21518e106060c087332fb50b7e249847b1af50b56b71828a838b1b6c4a4407796d60b7c03b8611003a0dbc32e955a80ef2dac33882df276a1e8c13c8cfb05aa1eb4322863f14420b9c0e282e3092230a41d78a19138201dc1ca89ad1296337a0e2c27919f62dac16a87ad144214e4173877d040a4ed43d18ae5075e28641b28e71038a230c59686f32e422c7a173cb6b05aa1eb4510827919f60b9c9da430b929613da173d74514310b565b582df05a731b412a427996d60b7c131cc6d04bf1ed412a425b86d239a212ac05d0d0908ae308836f0cb9086e2a483a912f908663308ee484230844936841320810846208841d206d07b6273840283bf589c14541af870e0a0a0d3c5dd00ba26ea0d1c7a30f5236820c3c187233e16cc8c641878b6a16ec9634133811e19a423585dd026617a4141413385aa19a423583fb09ee19a440e81dd08d617942ee88a302665b5435641338f5e24cc2bf40ed8cd211ac1fd83ff08de03b42ee83d5132e10243da84f681db19a423585dd0bd2228c14185dd0bd2164414283e9028903a68a680e901da029489c844d2be64222076d44101da540c7f940eda22603b4a52908881db456407380e9229a10743398b4681d3444c076824f01d23fcc12d827504e2440c8ac91230237177c4dd40ed81da4224a52913902364532076c0e901da04cc0a5c05d050904ce07680e91fe6444c0738afd02960ab489681330776456489186830d021c4c8a68d81082645020a5d103222644149b58bc481db03b4322801d1d5604cc8ac85df0d061a049fb894f11761c4c194413381d23fcc59d914c81db03a47f991130ce201748ac90fb0c0634a48a0880f1066039c2a940e9aa0644e41ee80e922820194076979f211103a687d913901d245643389113023f01042da8269043e5354bc2411b82361134844411b8c7e191408d801d055e43ec88985bb0082047c7f980ef1646099c7af8afd00aa0874881805d2282203c4198552823f0104889811b01d2010c8ac826915e617242e785d1087e16b48a09103228e2aac0b280a904f20c2a08dc419082e3fcc8ac80e9a1f657d489c914d1d5603a4226844b087e42248ab91470c5e3abc284896906f903a6afa9139222609f488188231016205c40f824f003a3aac02e811b21120abc88282b71cba23d48a09147236a177431780e8823757d489c80ed889a4532074c5bd137a192a041c2630ba2014c019821f1016205c118880d0f76204c3e685b508363c9c041822b04aa1e7c27740d981b2151429c8c5681b314ec6d140d38b7a5eac3098e930d59030602e8141028902aebcf8e8300be01840d640938446001c729806700d606b2038c6850cc2267a02ec6830d02017405b80e928e25ec4158801d157a0b9a02ec0e928e218443408683003a01c4049878d0f12001c11184f909ea02ac0608281063e017427086a905cd0176003822305020c6c0f6824f08e20dec20f8005000e0ed4a3785491d2227b452c89e70b6e22e447f8e631cd6385402e89d28183))) (q (ReplayFast.packedGroup 6 0x184401784c52f5a226443485c30c661d7c22387f12bee18bc00e864d1096245c7cc884f0e9258748da8065184e19942eb82268c9b1d7c34186810e161be2319c61107ba0742308c02f2c0221b2284c69502163822282c023141d138eb00802e886b10343088f98874318b42b841cb80c2017c1d040f18ac61584b40409f8b5e1b749f184e30a0e1592017d47110f603c43b5809f03962014436882d088e1fc401787a11f3e227440a81b5104900be078862f105a21b440281d12b5211f4b0e8749005e213a173c64b0e021c3c30441cb81e2072c0e8c8051076114443641cb814a18fc43d809f01e21dac402886d088e1fc40e585090a0a1e847cf889d102a0744425805d0dfd07467ac8824839700742af855d086a10ec33080110042128c2b982e70f6a373a04fc87b01e21dac04f886c836b16e413295f0813f027c264883a805f09c4073802f07e5027e40284c3013e20ac3d0844710c61fc204fc4c3099e13242db877503a2072c3b780950c66027c3b2882511061e840da8ab1109e039c3e987fd07be2d2a319c28d14ed18469b18eda81e321ec07882af0aba5294415882510da0a54405886f111e1fc431796331d5e51145bc94a5014a0ac43b483d5004a0b522adc40d1db503c607887b510f6529443682af10561dac412804111ca202c437888f0fe258cc330944504aa282a078c87b294a21b4157882b0ce21dac2ae82b1104a027c02088e5101621bc44787f12c663abca228e8d01e201744258077023e106c3a4884f00ca12ea078c64701e22aea29ec7332fd50fce2b1856100aa103c1f9449d84ce0872114c8730d8a08a40f8437580aa274a17dc6ef2c463c72058c0b10881098e10094fa83070ebc8e841638936286c24e849b04c6062cb4f83750e122c4424d849d2d3e0bec68696db1a0603441318077091a2ed403d81fb03160dbc0c186c70d7e13b4141863f0b5a342c11d816306b6338217dc2630316126cb4f83750f62127429e855b04560ebc145828305f615922adc36f04c514f6689849b04c630b4503836f0a7a098c0c5849b2d3e0dd424e8b11176a07ec5af86ab0ab5127624d826314361844b4f449b96222ed40fd8263031618cc1ab874d06b60d846708c7d0db6127468787a7093617b4305860f0cf2344cba8858d0c9a23a433e8d0d11d61cfc430956c8cf3126c2f6849d1a1e2c445da863306c231f4131835b19c21d341a38ced0cf21f1224dc263176a18cc1ad8ce11452344c24e8d0f0f4e0d8463e8b11068e33b41cd87c50e3a216446d849b0d561d0224dc49d1a1e098c3198bb506b6338436d835716221c543d9849b1a1912761318633176a0d6c67086db06c231f41ab818b0c22127435f8475129d1d36588848d19ed18ce58886331cea3432319c63310b61fb45888bb504c633dc54784ed1a1518ce5888bb503f618cc1e58d0f0f3a191c689472b89660af2131cd11162233dc5da82630d9e343a131c4f91a2233dc588872b1a0612045da8a8904c6286a395c72b09f11cfe67691a1073651bc689472b8e56343c33087b519ee095463e808f264a1a1417393f707c61c42395cb1119ee34443678bb48e331cd427847178d921b0449e45798ec2021c2bc470986de07c21bccd2900660de2383d023246644348b6922d0b7201f2000c00116e515e600085788157000405540d38002034a332c0010cc91c0e0008a2a86a700041a946ff800225a237dc00113790516000814486fb00041be46f9800225d2057c001015d1bce00089368dc3000449c40b1800202c2289c0010a251b760008a908daf000464246b980021be2354c0011d291a7e0008e5e835b00040d64697800225da193c001064d1a4e0008dfa825300040944635800218d2348c0011b7519ce00089148cdf000452b465d80021d4a321c0010dc118ee00086fe8c6f00045014621800222fa30fc00112ad185e0008942845f000411745d78002175a304c001127d1806000892a8bcb000449045af80021a7a2cbc0011225163600087c68ae3000437d456980021e4a2b2c0010dad07be00081ee8aa70004504449b85de126c58a4211842228022a6c0010f5a1c9c489453b8002068455681a912ad148e5f08a9a8a1b07eca5544f783fa2fd2279c001125d13be3c2872a823709ec08d44e78ae64fda1dbc011076d1376179949c867f216c42b884310922bbc19f44bbaf3e0aca1dcc2332a260a744a943b7804212ea1dac3b1166506e60dc896a8613004c1848928868f0dbc1d181ea85f7219c16a961d16a10bde000902305ee2cfc597947108f61ed480e8d73089a10fc22586612db63f64810902704aa18bc757850912d10bde8118e7f1b0d0af6127808f1a2d0ade32b891f07a903a6b0080e88513103cbb7425185123fa4a81912504a244ac225912884a30a247f49503224a0944000828901563fa2144d471224a0a2415791092252106421f91272c66511403b4297856a01da144d12504a341fc2269128846302f460a422d810e1eac5148dc511cd07ae04386db16b2379cba7823b0d8e1afc508418386ea28ea0bfd5b712da241c090884915720ca20a0c1fb2896552a084c9450c09041e14d838d03c6242a072c235068d026682e8076810748c42e79222807700043af8936801b01ec57f400783861654aef4005923a4d52000d471000e000400680991e26) (q (ReplayFast.packedGroup 6 0x17dc4aa82da882735d466a853f19790d2e20a841322950c9e4568276852f5694b0789c30a2d09d62ff8dfc84d316f4145400380061862014c02917e611ec56b42499ce60a02117c16b03ae21341c240ef811e116c08f40e984d216d454540aba23603bc88a85c5015641f40779433222902ae07480ab1fcd03a687980ef222a08bc2dc80e8845f441c133824922420074077911506ea110c88b822f223109262f68275220d03be88380ab1fce1064077867107ba43cc1248c53089a10fc225907d2232447c31795c90ef62942077d0f3008216ec88380ab1fce10640778249093a203c419829705e10b161db8d508157540c88d91150896113488f80ab20f909d6890911b083a03bc13a807305162bf2138c2c51e610926133827121e5091e222841914b5084e2f4806f0c4104ae1ab821302560b54bc3821306ae04ac322824700460ab4141828b00c654ec4a64247848e00741ab812b0b2a168c2ce89f0848f04ac00e8357002d084e1ab812b0e5a023c1ab89090426022c2e2801d075e18fca5281c317ee381a109c213096604ac3228a9d011e0f8c82e421386ae242411e823f003a0ebc109829d155a2f344a742138cc6007499e81e92946253a095c05d06ae04ac1d789090492023ca20808b1fea16fc54a412b89c6092402e808f06ae510404585df048e084c193823d06960a7421a812a86971ec436d860d0bbe017499e834b06a10c9e36d805d064e123a109c2470c1a0d5c02e808f2882022c00e89250606084a271c60d00ba023c1ab9441011600740ed824700b22adc193c60d0f62177c1a542478c1a1ec4124835700ba023ca20808b0bbe007412388a7180a0a7c1d783270b59092602e808f06ae510404582490bbe4ff2124c05d011e0d5ca20808b0bbe1ec409a8137125a092412388a7180a18d4a6083af0c020c92124c05d011e0d5ca20808b0db604dc09a85df00ba17dc72783af0492123c00c8d9289972f2c54344bf827e5aca137c13f03f601ec137446192b613ca137c48108c102162d8826f0109018602f80610dad12be8ff9023221a4864523922c894b006471844a3840218a223fc5650a161a420e5c1cb1d05111696492b70826417a21ac0c5009d103e01e89af10261f9440588930b0614ac2989358881b04743c74405a84e575c38585bf00ba2a521f9c94b09e90bd638588a105ea301c1a943e185de2b7a1d0c2e91c750d8e3ef824885ef0074492418b856a062c33342a585060a2c03182a48003000430e415b8002056a071c00101c50b36000951a83af00040eb42c580021f0214ac0010ffd09de00088cc846b1d643a7856484330cec49441d18506219c14541ad846a0a520aec0612a7504ae16686208123197c3308090823f2f1c17b40718cc25d6c00c942500221a0433186452666587482e80770d0219844cf94250cbe198c338807101220514145409184920af42084071a2da48c491186032045012e33186df2326022a017c04b005e00743858aa680971c34017c7b1003a18fc158864512b200bc38a866f064900bea5287b106ae1c4c2b9802f08fe50b432f807100961004b05976306c613b415e821914d1012e38986e906de4f5415e841102b900bea5287b12a6a11fca16865f005e01dc055905d2cb61014baa81ad1ca500be00e86450f6202e4343847f2c6654d432f942d056252943748671139a00bc10c804b01224be48ce92f70082047cae892db13fa2eca048c9a5088a4ba4162919880974b14964918d258e1cf41348448805f54d4276950f2eca01dc741905c800300041f9802f008716fc2ee870b0c2601743f7400180021d24425804309c621b441285b5081a20b4039809104ee074401783a10f4212fc1fb888301fa055c025812a87430e8444183e111e63bc4284440d8c22010c017882510961c34137841b081a220c1d087a10d36314c26596191075103618f802e87e700043a44043909e0744021800129a61d221d0c4c52f5e245a0e5c1cb2a7503c607887610742021c4a240f18e3e1ab407843a18af21d2c2b840f1928a16fcb8583a10b5902a608985e12901012e0c28e3c800300bc2e180010f42138c436804b081a0fcc425404b81e2213c02587b911a60744021802f00021e84271886d07da15741f9884b0b9e4e049df86e92c0a02a46c2946f1d0502a6017869b03a25814b0c87611076021c22284cb0fe2220c0548e370226251c25143f387e600ba078c02f00021e84078884b07e71c2c2bc960481e3138c43683f310ee205469488248097138c436802f01e2156c257400183a2000402588d5005d0006000886c87f31fbc2df870b000701743094001800613141fc8509112a21c400043e187c200ba1fcc02f11060f8618c882e8007000c43287b911265eb40004003805e158c2af8561086a5eb428484a7094a000c00485850b160f841fc840f10ee20543198e1b063238a2319c883005e023c18c824f11e63ada21ac89510e210d4000c55b01e20744017863310961c2cac480011d0918ce1f9884e886b225443883f3109e10d444a887101e200bc257c8392b12212a256c35b095d0a56a9d828a844f0c8415941d183a21e84113802f11060c6441786110abe15840858695095a227440a82951049089e11387a103a318441ee81d10c2200bc4028633088e1fc2319c62f2b5200846004227900a) (ReplayFast.packedGroup 6 0x43c11381b1055e12ea113c10f07ba5e6402d410f80a60f7402d80bb00c60114136923122da01048ff8ec514b2043c7d78b29010609c45588a0f245a00fc71b8c27098655749198885044d09c68b6812b00764e2caf3405387ba016c136916d0b7647fc8118ce30516014c13890a71d8a2964118802318a604ac01d8bc905f108c6118936884e309b41ee805b19c60a2c91880492876008c0d98caf245e14fc01f4053a046014c02a91b324460a2c25983dd04e23b142a895492c6509c61ee805b051609b491883dd26465ec452c847d245a00fc73984c326ba0c64919405b84da016c886420fa2da48641078c530cf609c4671805b0506569c8864271877a16f404582812a65083e13683bd070507ce90c818d8b7a015e81185dd07f248cc8b685bb2a66000c374871323fe0a0457a867b102248b446884c31ec100fe90c85ed00ae443475a841b16520634919803f00b506362f6921900ae443475a8ce3165201942d9805b062645b48f981031f265e7c1da4057a4323ad42f68ce31f5e2ca201fd0230d8617b48d982bd0ba2015c90c803f0b6e45b410f880d0f7617f433880a480af17b415e91b32432133c01f902300ca16dc8b6821f00ae202c4098811241e20d43f288d1083e47cc0f9818d2f3e429a0f9d6eb1f2648b407e86a709c24f4a02bd2190082087c40987e500ae22f418791f280af015c1588ec480af486426786ed0082087c40888d1101620d41ab83cd0a3e0c3c8f981030d1e0f6cb0382fd1df20cd40b581f304e251e46d58057041d0ed6853818d063a483a03ec5bd00f90bee5db922680fb08d4811922d246648642db807d076a0bec5db43b5a46648b411a9023243216dc03e916d098a314c12793f70de10bee2ee800280fb1ba4389807d23fd08d6a138235011e093c30582fa846b08d41da808f243248b42628121049e017420780d3245d0ed620280f0846b509c8ff801d02420ed42df83f90e1610142cd85d90bb6581417a861b004608d4917963f07e61f8c29043b5a70245b490c942723fe0ef4911812111e60bec405859d0bbe205c8d983b50aaa47cc197840c85f748648b691ff07f248cc479880b11260bec9118463245a205c0908a3f011e0b448d983e90aaa1a9c197878e88c723cc40888d10b762ce437481e685f712c41de84d7132248b202dd16d243223cc409841705f6016a20bd23123fe1f348b6812120460a2c2578ce31326055c4c685992c7e488c8d984e108fa29ea02dd16d243223cc40888d1082e48cc09084630dd2016cb1f84c52c3648b202dc6e9243223cc40588930b76314c59496092c0648b426b81052dd6129c02d852f0d0e58649174463a2da4864479881111a248c420b9233101a1eec40588930b7615dcb049603245a135c08284c5094e016c7c9858b0a5e17f491786710075105e91891ff243245b42dd86ef1672133c2bb922d2c12264a17dd23123fe45b490c88f3102223442dd803f0b92105c91986ef05f6133c35a86710e6e1ab220bc4170bd202ea20bc59d246245b490c88f3102621ac090857724461ba47cc96192c7d0fa68b691f306ae048490c824f082e23cc8d9881304fa21ac91883e90bd215dc91186e90dde3e64919963f096e29ba1f4d23122da4864479880d0f76202c449835708d215dc91186ef07d248cc338846288d35824739846f2459118e918916d243223cc409886b0242488c7cc803b2c7d0f8e20b91b323e60d5c081824f2046055c145916d00ba177c1f192190b76578c26787cb246511265db963124450f8e20b91b306ae0a2c2ef805d22da408c09085c12d260fe437492330e0e16e433d83e32445105e1ab8223050247cc198822306ae040c127828322da00f415f92332bae0ed6198921911e6202c40b88350aaa240491183bd24590c1e88893e3097909ae132826b20350a961ad8b1e835b0ed43ad87510ebe119418382a5035a0a0a183c75f0eca0c943a884650c82191c01180870eb6165c06986fb11ce0c1c50797b10eda0acc52285d4876b1d943af83b50b7a105c13443b58c820ed220bc0bb0472140a1dac765010e1d6c3a88a312efa251423a85ac83cf16f40014109a8e204241da8765010e21cc32486410c8e1d6c3a8875f03ce1da427a8643082e47fc8fc8a79087e3abc8fe44178a1e01dc16a866d1d62108a0f3c3b50eca021c0f343ff96920bbc6d243b58eb61d442cb85bd000604243b284f30d020ffa084c75b0ea204241da85bd08f50ed632486410eca021c3ad87510ebe1cdca388b8d14e2185cb2d96092c06582c40484d70c861a1c6fc8469076a51bc2bd91c101562944224841724c6499492f85b1020a23c42544417882e31da224ca51015649f492e927716aa226c4c843b589f204263b2808710e615742ad868128e206ac08484ed076a4fccbd8888d2a464f2c23187d0821306ac08495db111a0ed2084c75f0eca021c2ad810927ba093c34394710dd21cdc2ae968b089259322aec1ab0eda4f422adc75109e503c60788c070d7a2f22222c4452e1514ae2ef8cee8a2f177c1fc450d8bbe198c677450986ca2fea271c0d1045d12762cd85930005091e12397c4891f1f74286447f89e611ee2cb800288b71c3c380847e888b5a4430d43e380aa01cc1f6962b0c1e0f8c5db41bb955a06ea21ac48d09162e02207d22d246645b4207910c883b))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c2df9692801b009c919800d000e093c02992192c7e089a029c02724660034886922f06260c748f9920f02060644a20916d221a001c1278035007e48c414285b50cf6014c7c94057ad1257941fa8d390d161a2437695950ca20c9a013d471001a44348b6922f099a001c127803f2432264c629805d031a2eda006c00d0037001c01a803f05160a1418f83110cf6004e91991f30d1e01f2006c007007e017400692330e1616fc18f9692801b45b4af79219006a48bc003824f007e132402b871304f613d48d984d709c2025a003c0072882003490c8035000e004c00d9233099248bc267910d004e1c3c9ee809e804f003490c8035000e004c00d9233099248bc267910d17c2186c24e93e30a0e1bfa00dc70b07f2148c69e854d0c35004e01a808509ca00340038075002603f4013801b022604740a3910d00b2127443e92192c7e133c9198b7106a5025e9119219176e21d2042c0350972021407e801b022e044c27a8059807e408c886803123e6001c385871300b248cc8ff973d22da0e0c53091b2810b00d425c8007007e4f4c3518be10cae13cc3899441009501d62ee84e12bba100400d93d30b2a1a8c5f089a709e5001e0068007221a01d40419233099e08d2041c03f204648c48b6910d006a34a4409869b07ee004c46a8417031258fa03ac007001a014e8868037a46245b42da820b007e3afc8119223082a01541e78031006a127c69489d106f2202c409880d03f6048c0a887b90f9a1eec3db845f0196027404b815a800f48c401a803f204645b475f803300ea47fc0299219009a001c9118415006e1bbcb444075a46245b42da803f1d7e408c0418049009a429c6718b9b15fa01d409b823081070c7c919923122da16d401f8ebf006a044c006902306360c4409c920f23e6008c694868f1022234403e84e101061acc39d8739010a0226a388ce2810b34a440687bb0b4e16042e585cd0001020e37486b1150501f601f9023246245b4694880d0f76204c3e6880b0f7216d4019820b1d7e00d424f9223010627441e7841517b20fd469c880708be1bac37686550c46000201bc8d524650036006910d006e15ac01f8992806f003488695ef006e015e01a803f00ae083c5db4057a43200fc8b6838318a500de01f800d221a57bc90c80350e2645b401b8bb721e900de5f095de801b00fc811805702ae47fc01b8713001a010e2ee81e6801b00fc811805702ae47fc01b871305f62464378800d178d00de01f902300ae05540a88035093e48c48b6804300fa1c149118083082a34a44e885a710161ee4af283f52b2a034445588af0fb20a5401b80f680fb01f48f9803509c248c401f902300ae055c8ff916d008616d446884f50dd21c34ae5923280fb3b4401a4057807e408c018803500861c148b68057246604bc08191f3010a48c403e8ed1244502160428035007e408c01880430e0a04bc08191f301fa2e7c35382170de20e0c2ef8341061e16b41869337054e2662042c03f204600c4021870500ae04bc08191f3246600d4768916d007e408c911807d2462170490c8bb7247101f620a808480af45b40218705007e408c018812f025a040c8f983130706043c18b9219241e56c4235404390d2204401a803f204645b402192330d36015c2e38d2924621c2c1f2861b0d96004c1fc854d1a79015e01f90232432245c62380892461010e8b68869102200fc8118031006a26bc75f86f107061c4c48c92190ade19ec5db4035a45a00fc811804324661a348b680330b7200d48868105098e015c40588131022224c3f288d1095604c468484fb030a14c439b8557245d015e01a910d22da010c919803f20462bd44d791ff049e3afc3788713123201f201ac03f204645b401a92311a5200d49188043246648b401f9023102621ac2b58f41243100d601f902322da00cc0219233245a57bc90c84c3006a47cc085805723661bc442282bf10160cc444991ff2bb21c4cb1b4057a45a010c91995ef006a47cc90c84c30216015a037c5df03cd015eaf79219007e408c8b680330b7a046c1c18c53057e2edc197805700ba4c8a01ad22d008648ccaf79219098608242ef806f042e57bc52c85bd0c5e16b435086a50ad2268c39b803480df0444af7921922da00fc02483110706314c5db81f300de5d8c46f805d28e619b40514209a46657bc90c84c322da00fc378831101160a042048c52806b48b4919868d007e408c90c803509863b141f389a1176e18bc2ee965b1f8617bc0f786a90411010e02191ff245a00fc8b6838304da443413895ef24320c648f988f3101620d448083310a2e46ca138c053285e4862136c03f22da010c0909471095d010e021922d063e44342628235a8e24862021c03f00861bc428b8ebe8087010c886942f044e4862021d22d020a00fc8118031046a47fc0ab812f0fc21c143e48811008648c4694916c808700fca2080430892408a11ad22d044e486411a9441246108d6113921922da16d4b7595b10769089e8b6810f87ba00fc62989930113010c5db403f821e4e04a1392312a0600fca819219021e022488684cf24661c3427a810f270245b4044910d007a509c91895032432087c40587b9098a48b436191b309ae13849118b2926d9043ea818089221a486411a805281130114044950300c2072c762405380a60f7402d80bb00c6) (q (ReplayFast.packedGroup 6 0x57dc220402d809a0044052802d001e13e43da83110182200408d8685285a3b8a016c011009a029438987b10036011400781450d0a001c671942d0121007e9878006802b28d470e4011803e16f40228041005a003c00a8011155a007c00d8045009a016402b808b02b233bc32b80f106fa37046538c9d1b621c9c183405780b24f742de85df2e7a146c1fc894f0dc21b6c341811f0b5e04a425e402d803e16f4022802d008301d414096930bbe02642de97dd020213ca016c00f002a0044556801f00360114026804900b23b141be8647011615645db84ed1ce5007e007801500222ab4024804d008a006c33b828b005a422c00f8c15017a2bf2016c04d008a006c671802d008a19dc026801b0b52087440687bb001e00540088aad009229e41458ca7182a150457e80bd215242ac54e8c150dd221ccaf3858116d2172c2499460803f45ac7fb841b22dd006e034800f002a004455680450092048403e801b00ae007c0208dff080605a4702952b029a0fec14694a3042a192467795bd00a74d3c0a980fd04b9007e0248045001e004400a806900fa006c02b8aad009a007c1cb831506420ec40298e052d3e5e4c1eb879d011a0b8c1778c35169a33c2046c349169a5e82029d35d07aa014c677808c81fb027404f80f7983e028e1778adc813f150c619409d95f60bbc64f408d89e213d4042c7b313d1014e2c8859b047e0d3a00fc0570baa381400f85910dc608fc33580530bd5007e67780830a1e0bb400f4083aefa259202bc3a3175a379c5ac83d5070e0a2c1a3896080a7146c02b89b0808f5b3c1d18e1e8083006c03e8069008a012400885d5062a4d7412483d4803701f4034800f008a01240208bad010a1fdc007804500d201f404180410036011c0248bad010a00540088aad269e013409080530a3e0234051809d076227dc6d8409d813e11cc04e82ad2499028e034800f002a0044556804d00921b14190847312cd023628f840309da0234362870b051635b2046c29f09c20ae407b4053801e0114034807d008201245d68085002a0044556804d02420414029808d24ca410c20c927c811b0054026804500d201f4024800f010601045d6808502420044556810500a6023400d829f01f21b1419085dd08e630aa046c08d169e0bd4b4540538242003c00a8011155a01f40418049008a01a40208bad010a041400d804d00a6028c07e4105965a2b940ce8b4681fb27ecaae9523267e110c20c840b20c1028e14f86e9080613b427080a322f6130c07bc15314260a04145860f06d9028e26c90b9089a49da029c6ab001e01140348047009201f40418041175a0214374801500222ab4026802d24c245d453a822110222344029840309da138492f95d31815014e81a805324b1006e007804500d2011c024807d010601045d68085056a00540088aad0dd201340168121056605a4a228397062a0c841d887f7013e006c8c09259206a29d4029c05506ea548c9b4401ba69e006cb268b6715962b94b398b4a803716dc110880b101e207c419801a808f093c023401b85e2014c7ed9015205a0254149828f00362722029c5b7051242cc2268052813f49948bf904324de29d41338288813b13245988b6115d2006c5b24085801e0114034807d010600540088aad269e048404283c1013a0ba41779667140a0a2c305860f0132027c1ad8c411946353204fcb8f1946303a04ec3c1269e193c04e807f15820a2c305860f0132328c56d409da69e0d6c1b08af915c20a2c305860f0132328c595409987621b1404bc1ad0f7d02165bb82ef142d020e03e8069008a013404184450515020e30d850f121229c203ec04500d201d4026808b002a191403e8083162656f4042807709660a440464085847e253cb9694a28107005431f864500fa27fc323804500d201d4026808b001e0044556804901060e54303850d0252116c220408380d2005431f864500fa27fc022804d011627c45af823f0bd20c8403b808d0776007a03ec647008a01a403a804d0116003c00a8011155a0124023973d04964c8c12285e700fa2d7c19083190566041c1468b1d003e287203ec909011a1ef203ac05d051501a6007801500222ab4022804d00920c4418d80a5147a0f4c31f80c100ea01f437384410ab2388c034407dae7a09144588a2506e101d61b588012e7213e4034c7b511625b6c5ab8637013101662de8b1280af07a415b40538512111c71b92d6808f384cade404187aa0a2c14085df049900e602380410072432a023cac3231900fe0e8808e806f198c32f866117265d6a01ad32319ba12ca018d0f705361aea013c79d0dee388200dc79912e1004e259919308e10036047804700c60a0a004c835102e0cc41308fad0012271a001c5bf0005001e01380132bde001c02e8035001a352c52c89a30c5e1414ad440138036009c003803f05160c7c1888012803700d4013800d0036577c2ce965b2bba01a436b4027807e408c01a910d000e009c8ff83e309721384911805502ae45b4a389219176e2412013d10d006a003401380310b1e48ca018d16d007e408c0188007049e00d424f85b9135e202c40687b90f76510491882850cf6488c03e841500ae0de2013c00d000e009c02e871301a5009e886803f004e48cc4c98083006d009e90c84cf13250036003803f004e48cc006828b00ba) (ReplayFast.packedGroup 6 0x6145818241087105760b5809682b71b542d585950b3a1eac664858d076235c40d693dc82ab175c365415181c22ca20a3c3e11ab905169888cf105c62cda070d05d01c25e7c0a2863d20b903860a2905d0c7a4174a9d814501c218c40a382ad065a023c0d7977e828f051439686450c8e0ab44a640e1a0ba54ec0a2801d0566023c0a3878101c208ac16940e18c56023c1d88c3716b65dfcb2580e12d52056a0a3c14520ba023c14182b307620ebc1cb8b8d0a960994a9d8d8f028e0544126955d2ea611040aa8c370076056e168878e82ab2d5c2ac4151828a2e342a582651b1e0acc1cb83af076241740478283028e0074039859d193a005c169825f0f2a4c2c49d83d91115051e82e808f1016207c0a28b8d046605440a3825f1fca0d94bc94147a0ba023c0a386450c7e0c2a0a3c80b103e3f941eb82e116f21e8c0a34151828a2e3439686db07ae0f040a582e116f2051e0a389f282971ecc3798714828f080c51c85391182189438e887f27764ebc22a4145a0ba051404741438bb6079a089c3651b49042e1d28b5905fe5c8411d93130e6207fa084c71d0b3d03ce07984fe81d715144c040cd86be1aba052ca0f0036071204cd529044a042c0a1406182121d9a024c5bd0d02139a015c0a50046029428f8413040e044c0bb802b0a7e2c1c5d5806104ba023c0958dbd195e0f7c03d9035075e26a4024850080c32eac5838177040e36f4657808f07be051a015c113014a104c28f8b9f15fe00ac06e8061194e12345444061814a104c28f950f02a500ae661879d15fe2e7c2768cb9194e04fc03d802b02a6086c0958c9b292d00ae1038ca709da32e43d9879d15fe2e7c0bb801d04de5ba46588c8d2a1e32fc066809906ae19b406f806103de03ac5ae8149086200ac06281ba828f01ec80e41138226330c2938cce822714fc2968cba814b029463a8c190a8a330a052c51f014a15042978cbb0e4e191c57f8ca7197e02f4246811301ba1b3c5cf4113997e329c5cf807b03ca2a1451383b1108e28a2052c533183a30642938c1b014a1b1405440a5982a02945c240a987621da2052cadd014a1b3c06e40a58c8e307a043c545038e0e7ca7a404980925294052802f09e901260e581a9034206c4043897903de030c0248151022602a4188814709da20040a589dc828f13e4700802f028d05460a881a90362021c4bc80c3036614ec275877f0afd05460d880870186012427c853b1369051e00e874712f60f5400f4091874602420a0c00f0be104c632382d8825b1df427740e5801e0392091c48d05bd047e00784a4823b008418440b58b2a02d208dc395266d02be32486e080c3144c2a9405f886a347a022c18f023654ec03180bb008a000e38580030af229ba022c0452a76018c047811b017601742de89b300c258740ae811d064a017c387860b14a9017e2de808f00ba017c3188b63055202bc1c485e50afa13e208ec1cb0565046e0479503284e0512079c56d05c2191c248853909122d2a06ec0f316fe03cc66b87a70246334c08d946f184207dc06e83c910be1fec08e8cc10a3e151c6668e2f024e2ea208ec0dd0246334c08d946f184204c46568cc10a820f7ca38928a81bb048c669811b28de30843d7813101e6186c65689d70732328439480dd0ece190432486c12c0216b466083730a82489206ec11b0246334ca378c21023e147c2a38cc1199a05b406e8ba9025a50f458c411b995a03cc66b812319a6336c08e8ba902362c12098c0f3023e335c1cb8cc10762336c5d481fd0a7e04be3b99002825b2c145278b24823f03cc66b8cad09322c12079cb05025a03cc58283a1000d03ce0918cd301e63084a378ba90262023c6568a4f198251c41ef83af208903ce0c2864719b604bc08f80f31751047e2a2818501ba1e743b18b91023d04be3238cdb030a03741cf879d160a320ca41812d891a32b2091c12d1842048c650816b025e336c1ce879b05962c12091c123160a320c0978cdb025a308406783a12aa5048e0978cdb025a15b41a28c2105360e7c5829445196e1214a2b8123175104be097864719ae05041728241190505063238cd7025a30840fc856d025e05041bd885f118e1254656414186ae0234484412f998232840968c21280e2ea2094c7a927e2232c43081270a6e07e42b694290382039c094412d960a04bc0118cdb025a320c09882c8825b0814097812d19ae008c23b8cda825f2dfc096c12d0046336c582812f074204c409581948263275c1cb8d6b020e530418280db14922792097c12d0046336c0958338825b12445824129918623043f687f502be07340cb412396fe198c1d580f3823a2c141d0866319b630841cf81f70f3a32b4527848d017a03cc65080fb033e3332079c0bd03361c743f987f910921f6433f80f2823b0474610411f994203ec666411d99b62c147478cd682371e9c5bf808f093201ecb748c95019a0d5c1d7811b16b202441118c830ca6145208dd46f1ad6412a066c49900f6392c0e981408197202c06680cb0f6d045e5d38ba90bea2e6a087d1350c7104165d38b0300f632aa080c6bf0d8e24f207ec32d005a2c8204cc4992fc6126c067848f2a89025ea64839f29e61682048c17505fe246a02bc6c50c9208a43058056811b0ec4bbe97510dc60e9a03ec34b227501a68e285552565015e1d880968083))) (q (ReplayFast.packedGroup 6 0x57e0af80f518ce2d8403c836105d20804a37950b1bb5057e07a8c6716c201e41b082e903a6057c6eb946f1bb6023472540f596c202f407a415f89221d0a0a4c0231bb503d61b08b6105d2080407a87d910ba53241e184290796376c1cb83991bb21e546af86c50e52012403040f596c201e417480f5011b12346c34087817a021a02bc05701222fec1b0808c80af00745fd80571bb20d94046c149011a357a0a4c02318ce0524011846723ed05260a98369030a03f4058c6c50d9202641c380bb03bd02be0e481cf16c2033c0b180d11b5e54446af952b04465114146814918ce19b4058832f0732281400e833f27465dd46ed80af1bb1052606980231bb61e741cd833f078d04c642d884310be0e7c5b08201025204c469f814303ae04fc6e687352d9e1b94b4f80f11abd050e06780d102c6263c6d7413190b6210cb77957a825305ac0b68d5f1ba20e8c4bf84d509ba34fa060c1292d3e2d84100801d0232376c3ce83cb10b61fb45fd8d87151e03042768dcc82532d840b180cf2d3e080400e835701a6041463381191bb60e7ca648a0510ae1b6c1a38d5f0e3a05ac1664119876208a2082c5091bb103c6100871d0f8a0b3442b40d3940a034c5fd80ed803a0d5c1b0836501223764b549513293e0a7c47340d386ae2d8410080231bb60ebcb4f8a0517f60d841b280911bb2034c36d8d5f27b21c741cd809728e2482485084512969034e1ab8a0517f607ac1b28dd88183375c4ce8d868173316c0d18da107b22d22024c2d9009251c406040b598ae1244a2a40b1846e54aa024c04905b101b60738afc8093003c058806d0f6a069c024871302860ab4158831d18e60dc459a835501a6076ca5d40b180da1ed400e800f0b7a4f740d380490e262f84a1386470c7e0dc405a835301a602c441e8b350172052455640d38b7a11ec47188fd09e902e61b883430aad02d61b886472a1e52ecb4781d903b607740d28391269251042a8827913961c4458e40b195260dc2036c2d9161e003a027c08f18c5012e392872311ce277a00bc15100ed003e630801d011e003c02780172a6a2d7c34e96010095013e027806d01262a72036c0b1009e003c047821109f22d5cb6d806c8163003c4e2404f801e023c05a8037a8e2022a007c64518c222c400e80370172198432f82f7009e003c1b8802f0c762ad4bd282b2809f00dc05880b8806f023c02780d30d0a1ed407680371d7e557477240ed809e034c34287b506ae191c4588275000e00ac0498caf00ee32a44fc842f132a3262069c04f01631984331803700da024ea38815080db104403b8006809f007405a804f01a6253a027c36b1162024c30b400f801e51c4027400f855e0ab4322863f0c8e02e433086630cbe0bdca12800f003201b499982a928be20c457381d90aae02c205cd53506e1013e15782ad011e02d40458357057a19143238c61003a03c44a782f701721ed413a8007005603b4188830105fe013c1c58bf912d609645ca807b00ed03b63738a4b01da0ff2078c59d01a7596c57640b58c8a12cc99182dd1ce6257c5ab829d042a05346048303294630bc05a4037857a00dc55187b106e100de1b5803701271ed427c403781260af404784b30c8a22c43428363006e003c999815100ee04641588a5881270dac15e84b30c8a18fc32388b1003a0e5c27c87b52db602e41b181a5001e4ccc0a8807701260e3c1578a58812700641cb85d507a2024ca874067a9861a12009c24500ce004a063c05d0081027e2588248813301740784041811e0114078827f0b7a010423297dc808302640478041003a1ecc3058701015e1a4a04cc08f008a03c413f849d0286009432e832c8083010415780991ca60ac425d4099811e09fc02081cb01e23a62020c08f0132183c02082e704fe06b2020c08f013203c4305860f2bea01041d887be81330b84047800704fa57d42de80d30082110431782c50356051c0a197ab0086197459382b3034a064c5588296812f031406189348123024404f8b03011e32ac082848d2095024604b8c1f013e031c39b8ba7197e2c0c3ce839b193e0264048897f05fe32041ea8ccb1c1a033c1468129050e216c42b88a9271a0b1c1618777044612fc5338cc682535c843c282ff01220d5c356972681332e9c649813d2cce031c1cd8c9f0f3a025c60f809f160632acaa596e90fd20f541718841114a041ca60829b132a02644df81e902d21e142758cc6812f031c1cf809f174e32fc0938251030a031c0948c9f0262025c0b68ccb12fe0aecb3391f682630f5400d8b1b020d04a60638ba7197e5d0c06e879d030a283c4468543024e05ac32c80972cce006c49a409f818e2c0c5d381fb197e0e5c1d783a3183e327c3ce81270a865d0c0b5871d013e398432c80dd012e0a343f983572cce0f54a2286db196a034416640c799b20ec466c8023183e2e9c65f8b03018e3344a038129193e0d5c0469666818f336406386c5197e2c0c3b48ccb026213b466384a102b632ac082808f096a1234836413199b2008c60f8cbf018e2e9c0938b0306ae0dac649813d02620f540c4815f01c6327a098c08f28e2102465540c7818e04c466c40c7974e2c0c65f8cd90046307c410812701564f7c507816107aa006c0af80c7103105865d38cbf19b2008c60f882101ba1e8c093810502c1062612083d482bf) (q (ReplayFast.packedGroup 6 0x1bc03682ef016a369c38e80b10a1e01dc00e83af2f0e01a4024829f017202feb3681132d52527c47340b984022bac40c851f2a06113a05bc0bd010502d60418023018202f4041806f00da008c060816b07620bbc05880b505660a3405b8d990a5e5484a3b40b781060bbc01180c100de01b40b580b1076202d402490af07820b2c6cf8547218615045b340b58a1e01dc02480be81630e6c1cc8da700463162037c08305de143c03b801d00de090405c8eac810701dc5a380830f4e02d406080b1165a090407d8bad16962d0c05b8c24817f02fc38b86c90d8a036cbcf81de817f0ec4192832d0222006c0dc81ad09b502c62878077017e2d2c1d88049035a02c4192832d09b6044400d81b8817f02d40608069168e1e9c6628b66816b143c03b801d017202d459640b9975a031404040b58092008c5a5839b0e3a01a4041850f00ee02d400d813503722d9c3c5853f07720a9457540b580462d2c1cd871d075e01a45a387a70106143c03b8e9906461aac1798741157e241c1b2835b10920ffc58f8381051a266a041c1fd00d1020614d83a302f203944e7407385e60e640b596352b3d01be177807700de03ec6cc406f874613ec03980c105de01dca888d7b0536080406b80810726078c99e948500dd020614d87291b4e1e742ba407385de01dca888d7b07522654a7b80d70e6210f46cc806f82465bc2036c2ef1aa50106020828280cf0124323807700ba2d5c03b806d0cc601741d1806680db01b403b805d003a0ebc145828300c654ec11b850306461a744a7406d80ba01dcb5483d1285a5dcc3ca80810516020c03980d9017201bc036408380ba3b94a2282ad05160abca818b6e8103017403b942d0f2a5dccb54828b00e6036405c806d00de156493c406f936e0f644d5406d987a2b941ae80b480d32f941778aca80af01242224055809200e2023c5f50bf2037201cc0bf023100ce2b5800a804b4ea40aa400b8072002a00bc02d0675002e00b8033000e011c1ab800b00ba01040038033002e011c1ab800b00ba5e4c00b804706ae001c00582811dbe08e4019805d0bba007402b802d2796027c9ae8a43062a10cc04180248017023c259800a808f012492e4033807200cc00780490c7e191400b82831dbe252c73940398092497400b8039000d00ce00b80070066012492e803982d20ab403440338066012400b808705063b7c739935d231a4b1c0038047055a0ac48f090cb007202547ac880b103e01547f280e909da16245bc8a29075e0a641eb83b3028d015602483170b0d011e024925d00d2001a019c04924ba001c0348007010e005c02482831ce64b1c03b85f51fca13b45bc8edf008e28a41d7814507ae178c0a34017802e015402480330b7a01b431f811b12b901b600b8055010d00ce024925d002e015400392c702a2003c1398c4c802f0154003803300ba005a019c055000e005c02080af00ba415c127801d009209a404c92c9231a0a04b4980330bbe1ba438787010c1216b434395ed10f10156024805524ba001c158806987764a22017d3dd055e16f402c82d7005e146a02ac04921964634003925d04ca015404080dd00da05442f68003259206d4405881707760efcbdf806f00d101b6040918d000e497413290cb01a601b482b40d3811e020602a918d000e4974132803921964acc04092c7030e0544b61821f101a1eec69c82ef136d02060038265056a034c10e880b102e39748e2827d0466415c073930a80ab4634003925d04ca00e486582b525661ba407680f101a608744058813102e20d43e68e5d238a09f482b805501ce020402b835b077600b49448315075e49042e98901258503c6003918d0072497413286e901da432c959808f20ae0154073800325920eec2dc8a7325120ebc02b8a2300220c54507888d12e5034e2dc80d281db4acc96381512d11034e04c92c8818331641778ae4815f0124145408dac5212e4192408787aa001a030c3d70a8a051a02bd05702ae44c2025c04b012203d45fd404b809604141ab808d18ce2d845fd8a0502861b6c07683472fc603046af860b073205ac0788ddb07621b140ad88088097015c6ec836f00ae376400e80870f560ec4362804b00c1021e0468bfb010e37346338b611bb6071c42d87ed151e361a02bcbfb010e37340468c670f46034c42d885f108623ec05796fd00ae17b40988dda810f2d840468c6703ea2fec0838dd901a6216c42181490252021a0a4c1071bb2034c42d884310be2fec6ed8057015f2d840468c6703ea04a41b480ae80af2fec5b0808d18ce07d409483b100ae02be69f813d015e075a083c6d9020e376c3d5836f03e20ec4362860b035a35c2083c737020e13b46eb41079bb602346d440d38f462d840468c6703ea10a40e383c72d3e05246ed408d97f6008c6ed879d16c2361c046807b01ea02440698dd72ca6134c46181630fda13dc69f83690e31034e07a80911b0e2d8403d80231bb61e7400e810706de05846e6813f02be042c6af839b01a6525a0afc13f1b0e2d8403d80231bb61e741008d3f140a3564b74949707de5a7c1cd815f1b5d0586276810781ea02440118ddb1b0e02345b08dd915125a7c1d7804909ea1cd469f89d909060e6c17981071abd057ea888d5e811b02345b041498482206a07acb6105d20d8407a8c6702be375c24883390291) (ReplayFast.packedGroup 6 0xec41924053975a003c09085bd27ba146c15b808f05ae056403b828d00a5008601689410042086203ccbe9195e01e45a540b9824611e459e4081884a002a00ec01d010102de00e8aac815b007405640b5803a0752058c01d12f502be00e86968157007407c40a7803a25e204dc01d12c9022e00e88e68107007404d407d803a05ca03bc01d12a901d600e88ce80e7003c3794071811e00743d980030e1a1bf4038800f0b8618240ea407180060352032c4b11ce60a0a026c00f00ad00f6007800480133feca3890450012412c007803d089610fc827904913463abc2a382e0807b51c4822904b089a3f72004d471001100ee00780908013412c822804920661134225843f1fba413c8248f8d04a2412c135803d00ba087c40687bb1022234440585b5009a00ec82986ef1672413427084b9205e002433d900a8077003c01d404d80ba16d413590471d2e406a021c3af040e05dc2a480432a7a06f2021c3af037e06f46df85e1029d00de0089018804f0d84a0f400597ca01cc0388da7009201345f2804300960074008853f00ca081c00286ab0d7e1b1c01381091aa605d415185ad12b201d469b8037023a20f41218a49155a507203acbe503fa01c46d3879d00220f2c42d88a9009a010c02584ed1b22086c27e8d98804f00143558be5009201340388da700ca07f4021801d2cda0d8436d809102164f646a980970736009a002cbe5009201340388da70f3a010c3d9801109da364409f80052cda1b6c3498714800b5ee4002407197ca0134021804900960044a378c59024e1b142768d91027e0ec40ad87691b3204340b683eb000a59b41b0822d012101360388d9f0086012c0088be5009a3164b368361280a02441a38d52809b012c0118da70a6a2f940218049003a0044b36836127d202441cd810b1aa5010e6d287a300ea3164024804b00222f94021812711ee00140558d91027a34dcb67935d1aa62c6c18a831907321964026924d0992495a038cd9f002201c203ac0431b4a012c0248be50046369c358801109ea07f421580750da20e6c69b96cf1aa501d602586b117ca00441e281fd085621643b888db0a7e196a039c3af18b2012c00883b10746369c0ae8d5280e303cc540402780960044a7f946f1b32369c294802680df0b8400340698a6207dc1cf8e8a80cb07f43ce80110e6e3ab41e4885f0ff63164032804b0a865b82032cc59017a2d1a02ed2a500ca540c946805d00ca540c94692a5089610fc00792ab253a3b64757854905c101968c392a5001e0124a388aa9251a30ac032844b087e4aac94e8f8d0c5e09443bd8989255d01969529471251a017622690c480a3031c0474043801e5daa01bc3a516b100565c4800f09265daa007c0490c8a18fca38800f00ba1a04341800308fe023c3c2808b1626046c2ef866f06a21084a23400f806e003c77286612a6a13e2007c049001e0b5400787b504aa0054a388151002201c452c4033a0ce00cc03e8fec806f00dc0088006806f51c401b863f0c8a01240458075002a0074005825720ba0e0c1ef86810d06000c23f85df00d200ac12389310dd219bc02888e30d6d00dea818015000e00440538150802b012400a976328e2022cb1680ba802b198400a808f006e0174a9a8e7300ca54ec32380490c8a18fc4a5806f129900de00a808f00ba01241414015802a017405740158cc2003c02485bd0d0611fc021862d0cde0054991803680df0124141806d855a0592034c05d27ed019e595835b15b501660a88010802755740094011809201a4033808f00d2019c008806d057a01dc9b5828d0536016450e934903ba078c00e808b12aa0ebc5f68e9880db01dc034806700222364047934903d2007404581590b8250c457e8b9b1c0e471c3fb40598c8e01a2008c01109f201a4033800f00ee01a4008866300ce0074303860d09e61184096806d00b204ac041806f00e5020e57e8361159501ce1748ca880df01a403382e9182a05f464c405980d201dc33184f3003a1834303850b08c20044033808f28e2153c017844e802301a403380770cc600743da805909da03bca38800f0c0e183400184f30e021184285869f0a3a232400882b914a25ec421140118cc604ac5e18557100613040088a0f043101660348067011e003c48c805880db01a40338caf05d22d2a034c01d00ee143c041820105de01bc03680b1016a369c05b80731092215c9d180cb053e02fc0344073816e020c177850f00ee02e403980cb148a0b3c0204073803a01dc287808305de01cc05b80b900de01b405880b51b4e0304065d5132cd9030638e828d055652f41c08c5905e6107419140b9810601bc03682ef016a369c38e80b100ee02e41c2828d288a35ec06880770a1e02dc041806f00da0bbc05880b51b4e1c7405c82010f3a0f1c42f80c100d102e605b808305de01bc03680b102d602e462c8d9f075e124492840c183ae0e1409e828d2a2634da05cc0b701060bbc05a8da700de01b4058816b02de31646cc83af0a92494c29f8b66816f020c037806d05de02c4287836906de01a469b833307fd01ce024808305de01dc287820100de01b405880b51b4e1c7405c80c100e6034c69b80b702d61e7452f8a5d049e01a4b36813d078e42b484680e310be040cada81250196075a069c233131e544c1a68d7b051a04ec27140b98106)))) (q (q (ReplayFast.packedGroup 6 0x2b1432980d915aa1de4213401980260e6c564839701a6081c0228ac50032012cab494ff02e204dc56980b1075a2b32025c1752a12034c062804b016202b456683ad0a7a2b4a025c2af02f10066069839707362b240228ac50ca6081c0ba8799116604ec00c80c50186029c03a8ad1010e2b1c3698ad32e561c6c1d684a104ee2b34456950d09bd0066103839b1592034c0ba83972a1253fc56983ad159a012c00c861f087611b2025c2072ad20a8405b404582ea55443c3891b060a0a6ca608ebd018a2792020c0d315aa1de42b3403fac3a35e40bd96031d421ae4099402d8bf60202002c0050c92015402480ed008d0016a38800528de023c741961d008223e422040058f5e151c2bf81dd03b22f74393947100aa02a43608761010615e40168617086201640028006805b1c9c3b386c1010638dc334861708e100960228057008d000e001802300be001a010c00d09da01440328150803b126400340038046038c073804b00060ebc012801d0466008200ec01d06b6019c17780a2804b0dbc1d784ed004601cc016813500ee02340dc81010cda592c01281c30de9007605582ef15b5000e01180e301ce01cc0018049005a04d40dc878b003a0ebc1dc8d410b2a039401f80f080070c7c00181d080970264025403980723a62039c023009201cc74c404780920a2c33b8091012651c4024828b0cee0244009801b002e004402c80470056122c0b48403154207b428892f701664cfc27084e91bf21ae2049c089086e001a044c089009251040498bb68103011c01d400f801e0202079c00f0289018600780608097003c02540f1801e077a077c00f029501ae007806a81db003cb494029801e00a2074c00f028d039e007825c81cb003c60340e3801e0f5a02fc00f00bd03860078dc081b7003c0a94033801e00ca03fc00f00fd0366007979281af003c7f240d5801e186a069c00f15ad03460078bba8197003c68a40c9801e348a063c00f162d03060078cf0817f003c68e40b9801e30d205ac00f19c902ae0078c0e8147003c6a6409f801e349204ec00f1a3100960078487001e0092037c00f00dd026e04d800f05d60ba4578409b801e03da04cc2ef16c9015e007805700aa007a049c00f0b7a004ca99809f09da015a002c00f00090036afa800c806f00dca38903481230a2c33b803a806f00dc048903b089a10fc7ed903905623e341964091a07e112c81d4037800600dc1ee8a70811732bc7478c14810f15244be40558762015438980230d8a03f2035c10f022d007e387801e80a703143f34041809206b201cc00f105100d600780868067005c5bf4031801e1ab2017c39d02fd0076016801c804b122c5c084811b91001621280b90009007e00787010d25004e007802f0026007c010861b011e0af408a8091004a048403794710022006c0198047076e35445508510804b0094024801f065a0c8c34e802f001e004c010861b0eaa026c3a5806f28e2185c02c4025803e012419685c30026007c010800f00de56b4012402180920a04141804501320cb200fc013001e012400f80410501007e1d783a307620ac40098021005e003c30d808f057a0374740804927de1fda009c0210062007c9918012803f003c018802f0c360084991801f01260042018c021005e003c024806f28e2004401a81e700620a2c5e486c1008a119201ac5df0bd20382018c01128e2003c02481e701360a2c070804502ca18c41568d30804300bc007804900620084119823b03ce0a2ca81806f05c2004400583df2d3d0086017800f0c3600c4024806f28e2004400d80e1047a07b473984e902d24fac01094a3055a25bc7fa4031805e01244fa402f801e00bc007806f006a1c043878031001e1a4a01ac04905060044018800f05c251c45e4815100165d8c20383df0c0a5a7c1b381692a220ab46a04031801e0124324864100de005c01880b5050500c6007806f002e0124320809902b6022a017c01700dd009600d801705661854a528aa100b1006e00783d4802f003c1ea80490036005c35f86c70316175a00dc017005e1e1c00d88d9004a16940554025802e5804007801b2a5600bc15e878705b6078c0ee870307da0b5c0f483370122023c0088a71173a288c2658fcd0f4a54e4acc401b8036005c00786c7004a1cc432540258072005c017801b00621b1c34c8787004a593c01a4039805e005c39780ab0bd200d6b0080588063511400b86990036003c36382152bee0caa00dc02f13d5005e00b802f0c0a00c4192832d0036044401a8cdd1d7a250414d806b2bf218043d98d428063003c0178a410122005c03f803904ba18144ef839707460ebc04e80a302d600c499e828d017e52f2018c00f0122036c06f86730f6617cc1d980c6802f003c03f802f0072097430289df076e0af416b82db0062024414680c903d2036c04e83f10e3a005c1cb83af01464d3c11781b7027a323c2768c90802f0c9400b832c805f003c029802f003604440608cf31d790306029802f062a0c64007829d0536005c0a086571a8100be060808f286200ba063c2ef16010306007852b00063a64047800f065a0ec412e8397175a014c0ac80910146030414693dd05ad0306007809d02d61c7403f82f3070202fe42687fb0b42054a029c05300060ca2029c003017e014c19283af1c7a006c09c40bf8d8a) (q (ReplayFast.packedGroup 5 0x2e145cd84990f32008c5d180450e36001c32980010092038436680ee804300141cb807f0017003c1008bab001300ec0158493025d001e0038009161a122c0b183df28e2002a003c00909260bbc00340098012027c00280408013013405c83af0082013405c80d10f3a031c1008163001203241b286b10042009c025871d0736224425185290da2027402180b4804f058c0648027006a1ac439b803902422dec1bb80b52dbe032a010c027006a0344004816301921ac43ce80c704020da405a80cd00f600f2004c027006a0dbc02680b90082081c06880c7004e00d401080b5068e1b6c02593d9073600f404b807b00120144a818a7d09da00fc4764021804e00d402080d1018e0d6c01e807b004200da026c0d1009a02d41ad81c710b61fb406394a900790136027804d073e0614068879d018e0804013803502c6150cba1812701920d1c052804b0e3a05acb8c883705e603fa027c02706d200d2026d4c910be0e7c063803d091a03aa020c041017d012e0798b0b0182124c00340418ada004a013c24f006a009c020800528e2006c0254027809a00d400d808f0092009c5d8404d961a006ca38803500de0014025c0e10e56013a01ac03b15ee124c01a4041803601ba00fc01f009900b60168c0c8067036c04d803301ce5d0c03f402d805a0ebc1ab808f121213e427a82070a0251640c189b928e214640298212805b0d5c09a8137121213e427a820700861b94a2c814d1372047c2f4807d015d008e276821a80331ba4016400f8026001456d80d30082003c569801915820e7c034947b01b2008c5664041801e2b4c00c8ac10a4a14c456a800515b5003e0148adb00322b0400780d92992216446d8857271a217c3fd885b10860e7c9a780d30f322b143298041159206041d1897f09aa0a3456382f3058e073c0e985450e4206643a286ab02421dc41968357067901060148adb00322b0400780d92992216446d839f1682034a007c00f15b600a60028012801f003c07d8ac8801f00a415a84fb00322b041ce854501a62a9448888810f3236ac5658acf07be115c22980950c4e23d441387c3085a1164a38800e8053006456080290a8a008e33680df01a61e6400c8ac1288a51f41468dab1591006600c802315b5006600c8ad50a72010446088db02ce2b240258ace8033001456d8019159e13b402a401995b22b3c06980190d625a1c486890f11f6237433a8aca80ab2b440258ac90032081c069853f168a244442a84d115a615240bb8acb1b7a0f7c1d7928a8097012c1d48044809700640698ac501b2194c025853f00ae2b4c02a88e080af0ea42a4921080ab122c565404b81a6) (ReplayFast.packedGroup 4 0x5c00d80030012000c1cd83970016006c01d87a70002003c64c8045000e124c48180a11912088c0248b58801f006400b801b003a00ea001c0130006002e00d8019002e00040fe80290076002ca2e885f004200040fe8019002e002c004801a8017002c00d8019002e00040fe802900760e5c58e829b001e008c1cf8c1109260d6c09e918316a62a343bb885b182e210c1bf4023872e00640148b1d00160a6c007801b000200ec6118359017a124c0f2807b00f1002e00d8019002e00ec3d380290002001c0678023163a009c61180bd0926098ca6383590fae4e340054027802e0e7c58e8397019e00ec32987a716d2294c24c84ad0a2a392c60883570419008e00d80070032005c00081fd005200eca2e885f10ba237401d82c10043308c01d802b0926260200dc019011e2bf400b8088803300a406e80210036023c06a8afd0032009c0118088804f0ebc022849700b9008e01480328037008400d808f01122bf2010c02101ba00ec00086cf005232bc22e885d11ba0bbc0fe87a7189e00ac2498007025e0e5c0228d04804300ec00080dd0d9e00a4045400b8746002c007c2ff110e07841c6400b851a0a6c9d280068003004c010800f040201fc0028bab00762e6c24c8e8f170a0004035802c8003001403f800b16da2eac01d800f1d1e))) (q (ReplayFast.packedGroup 2 0x4e040008003000f1754b5495908007004c9a7805116ea02ec9c080032c3a00040038151001201b2003c011000e29e2004d6c3000a05440328d9504a6002407180e901e6035c0308797005d00260a88ec514b246d435c40078022005402d400385a201c419683a3065218143d980850c01000600081fd0032) (q (ReplayFast.packedGroup 1 0x4c002805127020004168961d01762dd40318009000e0ebc00980052702000402880bb16ea018c001800984b62eb4018824c800701445ba961d05a2) (ReplayFast.packedGroup 0 0x260014000801f008e00060128049001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39077 : (runProg 6 (evenMask 217) (s39077,get4 s39077 0) p39077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h72 h76 h82 h86 h88 h90 h100 h102 h104 h106 h108 h118
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s39077 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,(R (R Z6757 u82 82) u104 104),(R u1 Z3 1)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4364,(R Z7506 u88 88),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1812 u100 100),(R Z5044 u76 76),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2671,(R Z5899 u88 88),Z2671,Z2671⟩⟩,⟨⟨Z162,Z3677,Z6891,Z162⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4656 u106 106),Z7677,(R (R Z1017 u82 82) u88 88)⟩,⟨Z2037,Z5219,Z2037,Z2037⟩,⟨(R u118 Z2886 118),(R Z6103 u82 82),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u1 Z411 1),Z3864,Z7062,(R u1 Z411 1)⟩,⟨(R u90 Z1264 90),(R Z4780 u72 72),Z7850,(R u90 Z1264 90)⟩,⟨Z2318,(R Z5472 u100 100),Z2318,Z2318⟩,⟨(R u108 Z3105 108),Z6311,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4104 u76 76),(R Z7238 u82 82),(R u79 Z660 79)⟩,⟨(R Z1469 u31 31),(R Z4902 u72 72),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 Z2509 49),(R (R Z5768 u100 100) u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),Z6554,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,(R Z6798 u88 88),(R u65 Z28 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4462,(R Z7530 u88 88),(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1873 38),Z5071,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2713 49),Z5966,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z218,Z3710,(R Z6948 u88 88),Z218⟩,⟨(R u86 Z1057 86),Z4700,(R Z7712 u104 104),(R u86 Z1057 86)⟩,⟨Z2084,Z5256,Z2084,Z2084⟩,⟨(R u113 Z2953 113),Z6146,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,Z3927,Z7115,Z459⟩,⟨(R u90 Z1333 90),(R Z4830 u72 72),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u38 Z2350 38),Z5505,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3140 63),(R Z6370 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z702,Z4158,(R Z7282 u82 82),Z702⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z4931 u76 76),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2533 113),(R Z5784 u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3270 63),(R Z6602 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,Z6826,(R u1 Z45 1)⟩,⟨Z962,Z4504,(R Z7590 u104 104),Z962⟩,⟨(R u38 Z1926 38),Z5124,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u118 (R u86 Z2788 86) 118),Z6015,(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩⟩,⟨⟨(R Z268 u22 22),Z3759,(R Z6985 u104 104),(R Z268 u22 22)⟩,⟨Z1142,(R (R Z4733 u72 72) u76 76),Z7747,Z1142⟩,⟨Z2143,(R Z5296 u106 106),Z2143,Z2143⟩,⟨(R u90 Z2998 90),(R Z6198 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4012 u72 72) u100 100),Z7144,(R u15 Z525 15)⟩,⟨Z1369,(R (R Z4862 u72 72) u100 100),Z1369,Z1369⟩,⟨(R u38 Z2366 38),(R Z5636 u106 106),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3199 u54 54),Z6434,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z722,Z4206,Z7350,Z722⟩,⟨(R u32 Z1624 32),(R Z4979 u76 76),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2570 113),Z5830,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,Z6659,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,Z6848,(R u65 Z116 65)⟩,⟨Z979,(R Z4580 u100 100),Z7648,Z979⟩,⟨Z2002,Z5168,Z2002,Z2002⟩,⟨(R u127 Z2840 127),Z6063,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z349 u72 72),Z3827,Z7012,(R Z349 u72 72)⟩,⟨Z1188,(R Z4755 u72 72),Z7795,Z1188⟩,⟨(R u108 Z2217 108),(R Z5436 u106 106),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3061 127),Z6246,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4046 u72 72),(R Z7178 u82 82),(R Z589 u44 44)⟩,⟨(R u32 Z1411 32),(R (R Z4886 u72 72) u106 106),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5691 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u118 Z3221 118),Z6502,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u79 Z747 79),Z4322,(R Z7446 u104 104),(R u79 Z747 79)⟩,⟨Z1736,(R (R Z5015 u76 76) u100 100),Z1736,Z1736⟩,⟨(R u113 Z2632 113),Z5855,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3413,(R Z6724 u104 104),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3467,Z6767,(R u1 Z9 1)⟩,⟨(R (R (R Z810 u72 72) u76 76) u96 96),Z4424,(R Z7512 u88 88),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1817,(R Z5050 u76 76),Z1817,Z1817⟩,⟨Z2680,Z5915,Z2680,Z2680⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3686,Z6900,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R Z1021 u88 88),(R Z4666 u106 106),(R Z7690 u104 104),(R Z1021 u88 88)⟩,⟨(R u38 Z2041 38),(R Z5237 u100 100),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u49 Z2914 49),(R Z6114 u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3874,(R Z7084 u88 88),(R u1 Z424 1)⟩,⟨Z1273,(R Z4800 u72 72),Z1273,Z1273⟩,⟨Z2329,Z5487,Z2329,Z2329⟩,⟨Z3110,Z6326,Z3110,Z3110⟩⟩,⟨⟨Z677,(R Z4114 u76 76),(R Z7248 u82 82),Z677⟩,⟨Z1491,(R Z4908 u76 76),Z1491,Z1491⟩,⟨(R u49 Z2514 49),(R (R Z5772 u100 100) u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3256 127),Z6566,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,(R Z6803 u88 88),(R u65 Z32 65)⟩,⟨Z935,(R Z4474 u100 100),(R (R Z7539 u88 88) u104 104),Z935⟩,⟨(R u38 Z1880 38),(R Z5092 u100 100),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R Z2724 u54 54),Z5979,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R Z6955 u88 88),(R u65 Z227 65)⟩,⟨Z1075,Z4706,Z7722,Z1075⟩,⟨Z2107,(R Z5273 u100 100),Z2107,Z2107⟩,⟨Z2961,Z6159,Z2961,Z2961⟩⟩,⟨⟨Z474,(R Z3980 u72 72),(R Z7121 u104 104),Z474⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z4836 u72 72),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2354,(R Z5591 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3154 127),(R Z6386 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z708,Z4168,(R Z7307 u88 88),Z708⟩,⟨(R u86 Z1534 86),(R Z4935 u76 76),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2537 113),(R Z5788 u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6618,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z6831,(R u65 Z66 65)⟩,⟨Z966,(R Z4558 u100 100),(R Z7614 u104 104),Z966⟩,⟨(R u38 Z1933 38),(R Z5131 u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6027,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩⟩,⟨⟨Z300,Z3763,Z6993,Z300⟩,⟨(R Z1154 u31 31),(R (R Z4739 u72 72) u76 76),(R Z7753 u104 104),(R Z1154 u31 31)⟩,⟨Z2153,Z5302,Z2153,Z2153⟩,⟨(R u90 Z3009 90),(R (R Z6207 u82 82) u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4024 u72 72) u106 106),(R Z7154 u104 104),(R u79 Z555 79)⟩,⟨Z1381,(R (R Z4866 u72 72) u100 100),Z1381,Z1381⟩,⟨Z2378,Z5645,Z2378,Z2378⟩,⟨(R Z3203 u54 54),Z6455,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4228 u106 106),Z7361,(R u15 Z728 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z4986 u76 76),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2594,Z5836,Z2594,Z2594⟩,⟨Z3352,Z6671,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,Z6855,(R u65 Z127 65)⟩,⟨Z983,(R Z4588 u100 100),Z7654,Z983⟩,⟨Z2022,(R Z5176 u106 106),Z2022,Z2022⟩,⟨(R u127 Z2849 127),Z6071,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z366,Z3831,(R Z7018 u104 104),Z366⟩,⟨(R u32 Z1199 32),(R (R Z4761 u72 72) u106 106),(R Z7802 u104 104),(R u32 Z1199 32)⟩,⟨(R u108 Z2224 108),Z5442,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3071,Z6258,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z619 15),(R Z4056 u76 76),(R (R Z7204 u82 82) u88 88),(R u15 Z619 15)⟩,⟨(R u90 Z1422 90),(R Z4890 u72 72),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5698,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),Z6518,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4338,(R Z7470 u104 104),(R u79 Z751 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5020 u76 76) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2636 113),Z5859,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3432,Z6737,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R Z6772 u104 104),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4444 u106 106),(R Z7518 u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1824,Z5060,Z1824,Z1824⟩,⟨Z2691,Z5943,Z2691,Z2691⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3696,(R Z6909 u82 82),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1043,Z4678,(R Z7698 u104 104),Z1043⟩,⟨(R u38 Z2045 38),Z5243,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2927 49),Z6127,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R Z7091 u88 88),(R u65 Z440 65)⟩,⟨(R u90 Z1317 90),(R (R Z4806 u72 72) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2339,(R Z5492 u106 106),Z2339,Z2339⟩,⟨(R u108 Z3116 108),(R Z6350 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z690,Z4122,(R Z7254 u82 82),Z690⟩,⟨Z1496,(R Z4919 u76 76),Z1496,Z1496⟩,⟨(R u113 Z2525 113),(R Z5776 u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),(R Z6575 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3545,Z6814,(R u1 Z37 1)⟩,⟨Z941,(R Z4486 u106 106),(R (R Z7549 u88 88) u104 104),Z941⟩,⟨Z1912,Z5097,Z1912,Z1912⟩,⟨(R u118 (R u113 Z2733 113) 118),Z5991,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3733,Z6972,(R u65 Z238 65)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z4718,Z7733,(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2122,(R Z5285 u106 106),Z2122,Z2122⟩,⟨Z2977,(R Z6174 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R Z484 u26 26),(R Z3992 u72 72),(R Z7130 u104 104),(R Z484 u26 26)⟩,⟨Z1343,(R (R Z4842 u72 72) u106 106),Z1343,Z1343⟩,⟨Z2358,(R Z5611 u100 100),Z2358,Z2358⟩,⟨(R u127 Z3165 127),Z6402,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z714,Z4180,(R Z7312 u88 88),Z714⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z4956 u76 76) u100 100),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2543 49),(R Z5821 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3295 127),(R Z6630 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z88,Z3598,Z6836,Z88⟩,⟨Z971,(R Z4566 u100 100),(R Z7636 u104 104),Z971⟩,⟨(R u38 Z1942 38),(R (R Z5150 u100 100) u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2814 63),(R Z6035 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3774,Z6998,(R u15 Z309 15)⟩,⟨Z1171,(R (R Z4745 u72 72) u76 76),Z7763,Z1171⟩,⟨(R Z2157 u44 44),Z5307,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3025 63),(R Z6219 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z567,(R Z4032 u72 72),Z7160,Z567⟩,⟨Z1390,(R Z4878 u72 72),Z1390,Z1390⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5667 u100 100),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u118 Z3211 118),(R Z6466 u104 104),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z734 15),Z4240,Z7387,(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4992 u76 76) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),(R Z5844 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3370,Z6706,Z3370,Z3370⟩⟩⟩,⟨⟨⟨Z139,Z3644,(R Z6866 u104 104),Z139⟩,⟨Z987,Z4634,(R Z7660 u104 104),Z987⟩,⟨(R Z2028 u104 104),Z5184,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2859,Z6079,Z2859,Z2859⟩⟩,⟨⟨Z374,Z3848,Z7033,Z374⟩,⟨(R Z1205 u22 22),(R Z4765 u72 72),(R Z7819 u104 104),(R Z1205 u22 22)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),Z5451,(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108)⟩,⟨(R Z3092 u44 44),Z6270,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4074 u76 76),(R (R Z7214 u82 82) u88 88),(R u79 Z645 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z4894 u72 72),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2476 u44 44),Z5707,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3237 63),Z6534,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z758,Z4348,(R Z7490 u88 88),Z758⟩,⟨Z1786,(R Z5032 u76 76),Z1786,Z1786⟩,⟨Z2656,Z5866,Z2656,Z2656⟩,⟨Z3439,Z6744,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R Z6794 u88 88),(R u65 Z24 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4454,(R (R Z7524 u88 88) u104 104),(R (R Z885 u22 22) u26 26)⟩,⟨Z1831,(R Z5066 u106 106),Z1831,Z1831⟩,⟨(R Z2697 u100 100),Z5958,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u1 Z207 1),Z3703,Z6922,(R u1 Z207 1)⟩,⟨(R Z1048 u22 22),Z4692,(R Z7705 u104 104),(R Z1048 u22 22)⟩,⟨Z2049,(R Z5248 u100 100),Z2049,Z2049⟩,⟨(R u113 Z2943 113),Z6138,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3882,Z7110,(R u65 Z449 65)⟩,⟨(R u90 Z1324 90),(R Z4811 u72 72),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2344,Z5500,Z2344,Z2344⟩,⟨(R u63 Z3126 63),(R Z6362 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z694,Z4140,(R (R Z7265 u82 82) u104 104),Z694⟩,⟨(R u32 Z1503 32),(R Z4925 u76 76),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u113 Z2529 113),(R Z5780 u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),Z6590,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3557,Z6821,(R u1 Z41 1)⟩,⟨Z951,Z4496,(R Z7561 u88 88),Z951⟩,⟨(R Z1920 u102 102),Z5101,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2744 113),(R Z6002 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3739,Z6976,(R u38 Z251 38)⟩,⟨Z1132,Z4726,(R Z7741 u104 104),Z1132⟩,⟨(R Z2133 u106 106),(R Z5292 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2990 u26 26),(R Z6186 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4002 u72 72),Z7136,(R (R Z507 u76 76) u106 106)⟩,⟨Z1357,(R Z4847 u72 72),Z1357,Z1357⟩,⟨(R u38 Z2362 38),(R Z5615 u100 100),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3184,Z6414,Z3184,Z3184⟩⟩,⟨⟨Z718,Z4194,Z7333,Z718⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4962 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2550 49),Z5825,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3318,(R Z6643 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,Z6842,(R u1 Z102 1)⟩,⟨Z975,(R Z4574 u100 100),Z7643,Z975⟩,⟨Z1977,(R Z5154 u100 100),Z1977,Z1977⟩,⟨(R u63 Z2824 63),Z6050,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3800,Z7003,(R u79 Z341 79)⟩,⟨(R Z1179 u88 88),(R (R Z4749 u72 72) u76 76),Z7770,(R Z1179 u88 88)⟩,⟨(R Z2211 u44 44),Z5311,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3050 127),(R Z6231 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z582,(R Z4040 u72 72),Z7171,Z582⟩,⟨(R u32 Z1399 32),(R Z4882 u72 72),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2400 u102 102) u106 106),Z5683,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3216,Z6490,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z742 79),Z4248,Z7424,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5000 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2621 113),(R Z5850 u106 106),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3395,(R Z6717 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z158,Z3661,Z6880,Z158⟩,⟨Z1004,Z4644,(R Z7669 u104 104),Z1004⟩,⟨(R u38 Z2033 38),Z5210,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2882 u54 54),Z6091,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨Z378,Z3859,(R Z7047 u82 82),Z378⟩,⟨(R Z1257 u26 26),(R Z4771 u72 72),(R Z7829 u104 104),(R Z1257 u26 26)⟩,⟨(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R Z5467 u100 100),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108)⟩,⟨(R Z3097 u44 44),Z6290,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4094 u76 76) u106 106),(R (R Z7231 u82 82) u104 104),(R u79 Z656 79)⟩,⟨Z1455,(R Z4898 u72 72),Z1455,Z1455⟩,⟨(R u108 Z2492 108),(R Z5764 u100 100),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3242 63),(R Z6542 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4356,(R Z7502 u88 88),(R u15 Z762 15)⟩,⟨Z1791,(R (R Z5037 u76 76) u106 106),Z1791,Z1791⟩,⟨Z2666,Z5879,Z2666,Z2666⟩,⟨Z3455,(R Z6752 u82 82),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3463,(R Z6760 u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z767 15),Z4366,(R Z7508 u88 88),(R u15 Z767 15)⟩,⟨(R Z1813 u100 100),(R Z5047 u76 76),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2672,Z5903,Z2672,Z2672⟩⟩,⟨⟨Z164,Z3680,(R Z6894 u104 104),Z164⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4658 u106 106),Z7684,(R (R Z1018 u82 82) u88 88)⟩,⟨Z2038,Z5220,Z2038,Z2038⟩,⟨(R u118 Z2896 118),Z6106,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,Z7067,(R u1 Z414 1)⟩,⟨(R u90 Z1265 90),(R Z4781 u72 72),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2319,(R Z5481 u106 106),Z2319,Z2319⟩,⟨(R u108 Z3107 108),Z6314,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z669,(R Z4108 u76 76),(R (R Z7241 u82 82) u104 104),Z669⟩,⟨(R Z1470 u31 31),(R Z4903 u72 72),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2510 49),(R (R Z5769 u100 100) u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3252 127),Z6555,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,(R (R Z6799 u88 88) u104 104),(R u65 Z29 65)⟩,⟨Z917,Z4464,(R (R Z7532 u88 88) u104 104),Z917⟩,⟨(R u38 Z1874 38),Z5072,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2717 49),Z5970,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3713,(R Z6949 u88 88),(R u65 Z221 65)⟩,⟨(R u86 Z1058 86),Z4701,(R Z7714 u104 104),(R u86 Z1058 86)⟩,⟨Z2089,Z5257,Z2089,Z2089⟩,⟨(R u113 Z2955 113),Z6147,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z463,(R (R Z3974 u72 72) u76 76),Z7117,Z463⟩,⟨(R u90 (R Z1335 u82 82) 90),(R (R Z4831 u72 72) u106 106),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2351,Z5506,Z2351,Z2351⟩,⟨(R u127 Z3151 127),(R (R Z6374 u88 88) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z704,Z4160,(R Z7291 u82 82),Z704⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z4932 u76 76),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2534 113),(R Z5785 u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6603 u104 104),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,Z6828,(R u65 Z62 65)⟩,⟨Z963,Z4506,(R Z7598 u104 104),Z963⟩,⟨(R u38 Z1928 38),Z5125,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u118 Z2790 118),Z6018,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u86 Z281 86),Z3760,Z6988,(R u86 Z281 86)⟩,⟨(R Z1150 u31 31),(R (R Z4734 u72 72) u76 76),(R Z7748 u104 104),(R Z1150 u31 31)⟩,⟨Z2144,(R Z5297 u106 106),Z2144,Z2144⟩,⟨Z3002,(R Z6202 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z531 15),(R Z4018 u72 72),(R Z7145 u104 104),(R u15 Z531 15)⟩,⟨Z1371,(R (R Z4863 u72 72) u100 100),Z1371,Z1371⟩,⟨Z2367,(R Z5637 u106 106),Z2367,Z2367⟩,⟨Z3200,Z6438,Z3200,Z3200⟩⟩,⟨⟨Z723,Z4208,Z7354,Z723⟩,⟨(R u32 (R Z1627 u31 31) 32),(R (R Z4981 u76 76) u100 100),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z5832,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3326,Z6662,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R Z6849 u104 104),(R u65 Z117 65)⟩,⟨Z980,(R Z4582 u100 100),Z7649,Z980⟩,⟨Z2015,Z5169,Z2015,Z2015⟩,⟨(R u127 Z2841 127),Z6066,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z356,Z3828,Z7013,Z356⟩,⟨(R u32 Z1190 32),(R Z4756 u72 72),(R Z7797 u104 104),(R u32 Z1190 32)⟩,⟨(R u108 Z2218 108),Z5439,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3062 127),Z6250,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4047 u72 72),(R (R Z7181 u82 82) u104 104),(R Z590 u44 44)⟩,⟨(R u32 Z1412 32),(R (R Z4887 u72 72) u106 106),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5692 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3222,(R Z6506 u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z748 79),Z4324,Z7452,(R u79 Z748 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R Z5016 u76 76) u100 100),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2633 113),Z5856,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3417,Z6727,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,Z6768,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4432 u100 100),(R Z7513 u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1819,(R Z5052 u76 76),Z1819,Z1819⟩,⟨Z2682,Z5919,Z2682,Z2682⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3688,(R (R Z6903 u82 82) u88 88),(R (R Z190 u72 72) u100 100)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4668 u106 106),Z7693,(R (R Z1022 u82 82) u88 88)⟩,⟨(R u38 Z2042 38),Z5239,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u49 Z2917 49),Z6118,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3875,(R Z7085 u88 88),(R u1 Z426 1)⟩,⟨Z1277,(R Z4801 u72 72),Z1277,Z1277⟩,⟨Z2330,(R Z5488 u106 106),Z2330,Z2330⟩,⟨(R u108 Z3111 108),Z6334,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z683,(R Z4116 u76 76),(R Z7249 u82 82),Z683⟩,⟨Z1492,(R Z4909 u76 76),Z1492,Z1492⟩,⟨(R u49 Z2515 49),(R (R Z5773 u100 100) u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3257 127),Z6567,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3539,(R Z6805 u88 88),(R u65 Z34 65)⟩,⟨Z938,(R Z4476 u100 100),(R Z7542 u88 88),Z938⟩,⟨Z1887,Z5094,Z1887,Z1887⟩,⟨(R u118 (R u113 Z2727 113) 118),Z5982,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3721,(R Z6956 u88 88),(R u65 Z232 65)⟩,⟨(R u86 Z1110 86),Z4708,Z7727,(R u86 Z1110 86)⟩,⟨Z2108,(R Z5274 u100 100),Z2108,Z2108⟩,⟨Z2965,Z6166,Z2965,Z2965⟩⟩,⟨⟨(R Z480 u26 26),(R Z3982 u72 72),Z7124,(R Z480 u26 26)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z4837 u72 72),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2355,Z5595,Z2355,Z2355⟩,⟨(R u127 Z3162 127),(R Z6387 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z710,Z4170,(R Z7308 u88 88),Z710⟩,⟨(R u86 Z1535 86),(R Z4936 u76 76),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2538 113),(R Z5817 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3291 127),Z6619,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R Z6832 u104 104),(R u65 Z68 65)⟩,⟨Z967,(R Z4560 u100 100),(R Z7615 u104 104),Z967⟩,⟨(R u38 Z1935 38),Z5135,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6030,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u15 Z302 15),Z3764,(R Z6994 u104 104),(R u15 Z302 15)⟩,⟨(R Z1155 u31 31),(R (R (R Z4741 u72 72) u76 76) u100 100),Z7755,(R Z1155 u31 31)⟩,⟨Z2154,Z5304,Z2154,Z2154⟩,⟨(R Z3012 u106 106),(R Z6210 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4026 u72 72),(R Z7155 u104 104),(R u79 Z556 79)⟩,⟨Z1382,(R (R Z4867 u72 72) u100 100),Z1382,Z1382⟩,⟨Z2384,Z5648,Z2384,Z2384⟩,⟨(R u118 Z3208 118),Z6458,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z730 15),Z4232,(R Z7363 u104 104),(R u15 Z730 15)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z4987 u76 76),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2595 49),Z5837,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3355,Z6691,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R Z6856 u104 104),(R u65 Z128 65)⟩,⟨Z984,(R Z4624 u106 106),Z7656,Z984⟩,⟨(R Z2024 u104 104),(R Z5177 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6074 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z367,Z3832,(R Z7019 u104 104),Z367⟩,⟨(R u32 Z1200 32),(R Z4762 u72 72),Z7804,(R u32 Z1200 32)⟩,⟨Z2241,Z5446,Z2241,Z2241⟩,⟨Z3073,Z6262,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z621 15),(R Z4062 u76 76),(R (R Z7205 u82 82) u88 88),(R u15 Z621 15)⟩,⟨(R u90 Z1424 90),(R Z4891 u72 72),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5699,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),Z6519,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4340,(R Z7471 u104 104),(R u79 Z752 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5029 u76 76) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2645,Z5863,Z2645,Z2645⟩,⟨Z3433,Z6738,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z6776,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4448,(R Z7519 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1825,Z5061,Z1825,Z1825⟩,⟨(R Z2694 u100 100),Z5951,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z194,Z3697,(R (R Z6910 u82 82) u104 104),Z194⟩,⟨(R Z1044 u22 22),Z4680,Z7699,(R Z1044 u22 22)⟩,⟨(R u38 Z2046 38),Z5244,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2930 49),Z6130,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3879,(R Z7094 u88 88),(R u65 Z441 65)⟩,⟨(R u90 Z1318 90),(R Z4807 u72 72),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2340,(R Z5493 u106 106),Z2340,Z2340⟩,⟨(R u108 Z3117 108),(R Z6354 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z691,Z4130,(R Z7256 u82 82),Z691⟩,⟨Z1497,(R Z4920 u76 76),Z1497,Z1497⟩,⟨(R u113 Z2526 113),(R Z5777 u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),Z6578,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,Z6818,(R u1 Z38 1)⟩,⟨Z948,(R Z4488 u106 106),(R (R Z7551 u88 88) u104 104),Z948⟩,⟨Z1913,Z5098,Z1913,Z1913⟩,⟨(R u113 Z2738 113),Z5994,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,Z6973,(R u65 Z239 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4720,(R Z7734 u104 104),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2125,Z5288,Z2125,Z2125⟩,⟨(R Z2987 u26 26),(R (R Z6178 u82 82) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z485 u26 26),(R Z3998 u72 72),Z7131,(R Z485 u26 26)⟩,⟨Z1344,(R Z4843 u72 72),Z1344,Z1344⟩,⟨(R u38 Z2359 38),(R Z5612 u100 100),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3166 127),Z6406,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z715,Z4184,(R (R Z7313 u88 88) u104 104),Z715⟩,⟨(R u86 Z1546 86),(R Z4958 u76 76),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2544 49),(R Z5822 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3296 127),(R Z6631 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,Z6838,(R u1 Z91 1)⟩,⟨Z972,(R Z4568 u100 100),Z7639,Z972⟩,⟨(R (R u38 Z1945 38) u54 54),(R Z5151 u100 100),(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u63 Z2815 63),Z6038,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3793,Z7000,(R u15 Z314 15)⟩,⟨Z1174,(R (R Z4746 u72 72) u76 76),Z7765,Z1174⟩,⟨(R Z2159 u44 44),Z5308,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3037 63),(R Z6222 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z573,(R Z4034 u72 72),Z7162,Z573⟩,⟨Z1392,(R Z4879 u72 72),Z1392,Z1392⟩,⟨(R Z2397 u106 106),(R Z5669 u100 100),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u118 Z3212 118),(R Z6467 u104 104),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z735 15),Z4242,(R Z7400 u88 88),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4995 u76 76) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2606 49),(R Z5845 u106 106),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3375,Z6707,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3647,(R Z6868 u104 104),Z141⟩,⟨Z988,Z4636,Z7664,Z988⟩,⟨Z2029,Z5191,Z2029,Z2029⟩,⟨Z2878,Z6086,Z2878,Z2878⟩⟩,⟨⟨Z375,Z3849,(R Z7041 u82 82),Z375⟩,⟨Z1235,(R Z4766 u72 72),(R Z7820 u104 104),Z1235⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),Z5452,(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨(R Z3094 u44 44),Z6278,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4082 u76 76) u100 100),(R Z7227 u82 82),(R u79 Z646 79)⟩,⟨Z1447,(R Z4895 u72 72),Z1447,Z1447⟩,⟨(R Z2477 u44 44),(R (R Z5761 u100 100) u106 106),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3238 63),Z6535,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4350,(R (R Z7494 u88 88) u104 104),(R u15 Z759 15)⟩,⟨Z1787,(R Z5033 u76 76),Z1787,Z1787⟩,⟨Z2657,Z5867,Z2657,Z2657⟩,⟨Z3451,Z6747,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R Z6795 u88 88),(R u65 Z25 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4456,(R Z7525 u88 88),(R (R Z886 u22 22) u26 26)⟩,⟨Z1834,Z5068,Z1834,Z1834⟩,⟨(R Z2698 u100 100),Z5959,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3704,Z6924,(R u1 Z211 1)⟩,⟨(R u86 Z1051 86),Z4694,Z7708,(R u86 Z1051 86)⟩,⟨Z2050,(R Z5251 u106 106),Z2050,Z2050⟩,⟨(R u113 Z2946 113),Z6139,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3885,(R Z7111 u104 104),(R u65 Z450 65)⟩,⟨(R u90 Z1326 90),(R Z4812 u72 72),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2345,Z5501,Z2345,Z2345⟩,⟨(R u63 Z3127 63),(R Z6363 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z695,Z4142,(R Z7271 u82 82),Z695⟩,⟨(R u32 Z1504 32),(R (R Z4927 u76 76) u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u113 Z2530 113),(R Z5781 u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3267 63),Z6591,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3559,(R Z6822 u104 104),(R u1 Z42 1)⟩,⟨Z952,Z4498,(R Z7563 u88 88),Z952⟩,⟨(R Z1922 u102 102),Z5115,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2745 113),(R Z6003 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3741,Z6978,(R u38 Z256 38)⟩,⟨Z1133,Z4728,Z7742,Z1133⟩,⟨(R Z2134 u106 106),(R Z5293 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2991 u26 26),(R Z6190 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z512,(R Z4003 u72 72),(R Z7138 u104 104),Z512⟩,⟨Z1361,(R Z4848 u72 72),Z1361,Z1361⟩,⟨(R u38 Z2363 38),Z5626,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3190,(R Z6422 u104 104),Z3190,Z3190⟩⟩,⟨⟨Z719,Z4196,(R Z7336 u104 104),Z719⟩,⟨(R u32 Z1617 32),(R Z4963 u76 76),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u49 Z2551 49),Z5826,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3320,(R Z6650 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,Z6844,(R u1 Z103 1)⟩,⟨Z976,(R Z4576 u100 100),Z7644,Z976⟩,⟨Z1978,(R Z5155 u100 100),Z1978,Z1978⟩,⟨(R u63 Z2826 63),Z6054,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3809,Z7008,(R u79 Z343 79)⟩,⟨(R Z1180 u88 88),(R (R Z4750 u72 72) u76 76),(R Z7778 u104 104),(R Z1180 u88 88)⟩,⟨(R Z2212 u44 44),Z5312,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3051 127),Z6234,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z586,(R Z4042 u72 72),(R (R Z7174 u82 82) u88 88),Z586⟩,⟨(R u32 Z1400 32),(R (R Z4883 u72 72) u106 106),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2401,(R Z5688 u106 106),Z2401,Z2401⟩,⟨(R u118 Z3217 118),Z6494,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z743 79),Z4250,(R Z7427 u104 104),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5001 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2622 113),(R Z5851 u106 106),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3397,Z6719,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z159,Z3665,(R Z6884 u82 82),Z159⟩,⟨Z1005,Z4646,(R Z7670 u104 104),Z1005⟩,⟨(R u38 Z2034 38),(R Z5212 u100 100),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2883 u54 54),Z6098,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨Z379,Z3860,(R Z7052 u82 82),Z379⟩,⟨(R Z1259 u26 26),(R Z4772 u72 72),(R Z7831 u104 104),(R Z1259 u26 26)⟩,⟨Z2295,(R Z5469 u100 100),Z2295,Z2295⟩,⟨Z3099,Z6298,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4096 u76 76) u106 106),(R Z7232 u82 82),(R u79 Z657 79)⟩,⟨Z1456,(R Z4899 u72 72),Z1456,Z1456⟩,⟨(R u108 Z2493 108),(R Z5765 u100 100),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6543 u104 104),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4358,(R Z7503 u88 88),(R u15 Z763 15)⟩,⟨Z1808,(R (R Z5039 u76 76) u106 106),Z1808,Z1808⟩,⟨Z2667,Z5883,Z2667,Z2667⟩,⟨Z3456,(R Z6753 u82 82),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3464,(R Z6761 u82 82),(R u1 Z6 1)⟩,⟨(R u32 (R u15 Z768 15) 32),Z4368,(R Z7509 u88 88),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1814 u100 100),(R Z5048 u76 76),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2673,Z5907,Z2673,Z2673⟩⟩,⟨⟨Z165,Z3682,Z6895,Z165⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4660 u106 106),Z7688,(R (R Z1019 u82 82) u88 88)⟩,⟨Z2039,Z5221,Z2039,Z2039⟩,⟨(R (R Z2910 u88 88) u104 104),Z6107,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z415 1),Z3868,Z7081,(R u1 Z415 1)⟩,⟨(R u90 Z1267 90),(R Z4782 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2326,Z5484,Z2326,Z2326⟩,⟨Z3108,(R Z6322 u104 104),Z3108,Z3108⟩⟩,⟨⟨Z671,(R Z4110 u76 76),(R Z7244 u82 82),Z671⟩,⟨(R Z1471 u31 31),(R Z4904 u76 76),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2511 49),(R (R Z5770 u100 100) u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),Z6558,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3522,(R Z6800 u88 88),(R u65 Z30 65)⟩,⟨Z922,Z4466,(R Z7535 u88 88),Z922⟩,⟨(R u38 Z1875 38),Z5089,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2718 49),(R Z5974 u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3716,(R Z6951 u88 88),(R u65 Z225 65)⟩,⟨Z1063,Z4703,(R Z7715 u104 104),Z1063⟩,⟨Z2104,(R Z5269 u100 100),Z2104,Z2104⟩,⟨(R u113 Z2956 113),Z6155,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z470,(R (R Z3976 u72 72) u76 76),Z7118,Z470⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z4834 u72 72),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2352,Z5507,Z2352,Z2352⟩,⟨(R u127 Z3152 127),(R (R Z6375 u88 88) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z706,(R Z4162 u106 106),(R Z7293 u88 88),Z706⟩,⟨(R u90 Z1532 90),(R Z4933 u76 76),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2535 113),(R Z5786 u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),Z6607,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3578,Z6829,(R u65 Z63 65)⟩,⟨Z964,Z4510,(R Z7605 u104 104),Z964⟩,⟨(R u38 Z1929 38),Z5126,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6019,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩⟩,⟨⟨(R u86 Z290 86),Z3761,Z6989,(R u86 Z290 86)⟩,⟨(R Z1151 u31 31),(R (R Z4736 u72 72) u76 76),(R Z7750 u104 104),(R Z1151 u31 31)⟩,⟨Z2145,Z5299,Z2145,Z2145⟩,⟨(R u90 Z3004 90),(R Z6203 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4020 u72 72),Z7146,(R u79 Z550 79)⟩,⟨Z1375,(R (R Z4864 u72 72) u100 100),Z1375,Z1375⟩,⟨(R u38 Z2368 38),Z5639,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3201 u54 54),Z6450,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4216 u100 100),(R Z7355 u104 104),(R u15 Z726 15)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z4983 u76 76),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5833,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3328,Z6663,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,Z6850,(R u65 Z118 65)⟩,⟨Z981,(R Z4584 u100 100),Z7651,Z981⟩,⟨Z2016,(R Z5173 u106 106),Z2016,Z2016⟩,⟨(R u127 Z2846 127),Z6067,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z359,Z3829,Z7015,Z359⟩,⟨(R u32 Z1191 32),(R (R Z4758 u72 72) u100 100),(R Z7799 u104 104),(R u32 Z1191 32)⟩,⟨(R u108 Z2219 108),Z5440,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3063 127),Z6254,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4048 u72 72),(R Z7185 u82 82),(R Z591 u44 44)⟩,⟨(R u32 Z1413 32),(R (R Z4888 u72 72) u106 106),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5693,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u118 Z3223 118),(R Z6507 u104 104),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4330 u100 100),(R Z7454 u104 104),(R u79 Z749 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R Z5018 u76 76) u100 100),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2634 113),Z5857,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3418,(R Z6731 u82 82),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z6769,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4440,(R Z7514 u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1821,(R Z5054 u76 76),Z1821,Z1821⟩,⟨Z2684,Z5931,Z2684,Z2684⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3691,(R Z6905 u82 82),(R (R Z191 u76 76) u100 100)⟩,⟨Z1023,(R Z4672 u106 106),Z7694,Z1023⟩,⟨(R u38 Z2043 38),(R Z5240 u106 106),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u49 Z2920 49),Z6122,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3876,(R (R Z7088 u88 88) u104 104),(R u65 Z434 65)⟩,⟨Z1287,(R (R Z4803 u72 72) u100 100),Z1287,Z1287⟩,⟨Z2331,(R Z5490 u106 106),Z2331,Z2331⟩,⟨(R u108 Z3113 108),Z6335,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z688,(R Z4118 u76 76),(R (R Z7250 u82 82) u104 104),Z688⟩,⟨Z1494,(R (R Z4911 u76 76) u100 100),Z1494,Z1494⟩,⟨(R u49 Z2518 49),(R Z5774 u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),Z6570,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z35,Z3540,Z6806,Z35⟩,⟨Z939,Z4482,(R (R Z7546 u88 88) u104 104),Z939⟩,⟨Z1897,(R Z5095 u106 106),Z1897,Z1897⟩,⟨(R u118 (R u113 Z2731 113) 118),Z5986,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,Z6959,(R u65 Z233 65)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z4710,Z7729,(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2109,(R Z5275 u100 100),Z2109,Z2109⟩,⟨Z2968,Z6167,Z2968,Z2968⟩⟩,⟨⟨(R Z482 u26 26),(R Z3984 u72 72),Z7127,(R Z482 u26 26)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R (R Z4839 u72 72) u100 100),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R u38 Z2356 38),Z5597,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3163 127),(R Z6390 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z712,Z4172,(R Z7309 u88 88),Z712⟩,⟨Z1536,(R Z4953 u76 76),Z1536,Z1536⟩,⟨(R u113 Z2540 113),(R Z5819 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),Z6626,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,Z6833,(R u65 Z70 65)⟩,⟨Z969,(R (R Z4562 u100 100) u106 106),Z7633,Z969⟩,⟨(R u38 Z1937 38),Z5136,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2806,Z6031,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z305 15),Z3765,Z6995,(R u15 Z305 15)⟩,⟨Z1167,(R (R Z4743 u72 72) u76 76),Z7756,Z1167⟩,⟨Z2155,Z5305,Z2155,Z2155⟩,⟨Z3018,(R Z6211 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),(R Z4028 u72 72),(R Z7157 u104 104),(R u79 Z557 79)⟩,⟨Z1388,(R (R Z4876 u72 72) u106 106),Z1388,Z1388⟩,⟨Z2390,Z5651,Z2390,Z2390⟩,⟨Z3209,Z6459,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z731 15),Z4234,(R Z7370 u104 104),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4989 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2596 49),(R Z5840 u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3357,Z6698,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R Z6863 u104 104),(R u65 Z129 65)⟩,⟨Z985,Z4628,Z7657,Z985⟩,⟨(R Z2025 u104 104),Z5178,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6075 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z369,Z3842,(R Z7021 u104 104),Z369⟩,⟨Z1201,(R Z4763 u72 72),Z7807,Z1201⟩,⟨(R u108 Z2274 108),(R Z5447 u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3082,(R Z6266 u104 104),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z622 15),(R Z4064 u76 76),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u15 Z622 15)⟩,⟨Z1429,(R Z4892 u72 72),Z1429,Z1429⟩,⟨Z2454,Z5700,Z2454,Z2454⟩,⟨(R u63 Z3234 63),Z6522,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4342 u106 106),(R Z7473 u104 104),(R u79 Z754 79)⟩,⟨Z1765,(R Z5030 u76 76),Z1765,Z1765⟩,⟨Z2647,Z5864,Z2647,Z2647⟩,⟨Z3434,(R Z6741 u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,Z6781,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4450,(R Z7522 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1828,(R Z5063 u100 100),Z1828,Z1828⟩,⟨Z2695,Z5954,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z200 1),Z3699,(R Z6918 u88 88),(R u1 Z200 1)⟩,⟨(R Z1045 u22 22),Z4684,Z7701,(R Z1045 u22 22)⟩,⟨Z2047,Z5245,Z2047,Z2047⟩,⟨(R u49 Z2932 49),Z6131,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3880,Z7108,(R u65 Z446 65)⟩,⟨(R u90 Z1320 90),(R Z4809 u72 72),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2342,Z5496,Z2342,Z2342⟩,⟨Z3119,(R Z6358 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z692,Z4132,(R (R Z7258 u82 82) u104 104),Z692⟩,⟨Z1499,(R Z4922 u76 76),Z1499,Z1499⟩,⟨(R u113 Z2527 113),(R Z5778 u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,Z6586,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,Z6819,(R u1 Z39 1)⟩,⟨Z949,Z4490,(R Z7553 u88 88),Z949⟩,⟨(R Z1918 u102 102),Z5099,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2739 113),Z5995,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z244,Z3737,Z6974,Z244⟩,⟨Z1129,Z4722,Z7738,Z1129⟩,⟨(R Z2130 u106 106),Z5289,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2988 u26 26),(R Z6182 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4000 u72 72),Z7133,(R u90 Z491 90)⟩,⟨Z1355,(R Z4845 u72 72),Z1355,Z1355⟩,⟨Z2360,(R Z5613 u100 100),Z2360,Z2360⟩,⟨Z3175,Z6410,Z3175,Z3175⟩⟩,⟨⟨Z716,Z4186,(R Z7317 u88 88),Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z4959 u76 76) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),Z5823,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3298 127),(R Z6638 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,Z6839,(R u1 Z92 1)⟩,⟨Z973,(R Z4570 u100 100),Z7640,Z973⟩,⟨(R (R u38 Z1948 38) u54 54),(R Z5152 u100 100),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u63 Z2820 63),Z6042,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3794,Z7001,(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R (R Z4747 u72 72) u76 76),Z7767,(R Z1176 u88 88)⟩,⟨(R Z2162 u44 44),Z5309,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3045 127),(R Z6223 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z576,(R Z4036 u72 72),Z7167,Z576⟩,⟨Z1393,(R Z4880 u72 72),Z1393,Z1393⟩,⟨(R Z2398 u102 102),(R Z5670 u100 100),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u118 Z3214 118),Z6478,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z737 15),Z4244,(R (R Z7404 u88 88) u104 104),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4997 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2608 49),(R Z5846 u106 106),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3378,Z6713,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z146,Z3649,Z6870,Z146⟩,⟨Z989,Z4638,Z7666,Z989⟩,⟨(R u38 Z2031 38),Z5192,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z2880 u54 54),Z6087,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨Z376,Z3854,(R Z7043 u82 82),Z376⟩,⟨Z1247,(R Z4767 u72 72),(R Z7822 u104 104),Z1247⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),Z5453,(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108)⟩,⟨(R Z3095 u44 44),Z6279,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4084 u76 76) u100 100),(R Z7228 u82 82),(R u79 Z647 79)⟩,⟨Z1452,(R Z4896 u72 72),Z1452,Z1452⟩,⟨Z2478,(R Z5762 u100 100),Z2478,Z2478⟩,⟨(R u63 Z3239 63),Z6538,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4352,(R Z7497 u88 88),(R u15 Z760 15)⟩,⟨Z1788,(R Z5034 u76 76),Z1788,Z1788⟩,⟨Z2664,Z5869,Z2664,Z2664⟩,⟨Z3452,(R Z6748 u82 82),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R Z6796 u88 88),(R u65 Z26 65)⟩,⟨(R Z887 u22 22),Z4458,(R Z7527 u88 88),(R Z887 u22 22)⟩,⟨Z1837,Z5069,Z1837,Z1837⟩,⟨(R Z2699 u100 100),(R Z5962 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u1 Z212 1),Z3706,(R Z6925 u104 104),(R u1 Z212 1)⟩,⟨(R u86 Z1052 86),Z4696,Z7709,(R u86 Z1052 86)⟩,⟨Z2055,Z5254,Z2055,Z2055⟩,⟨(R u113 Z2947 113),(R Z6142 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3886,Z7112,(R u65 Z452 65)⟩,⟨(R u90 Z1327 90),(R Z4826 u72 72),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2347,Z5503,Z2347,Z2347⟩,⟨(R u63 Z3128 63),(R Z6366 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z696,(R Z4150 u100 100),(R (R Z7274 u82 82) u104 104),Z696⟩,⟨Z1510,(R Z4929 u76 76),Z1510,Z1510⟩,⟨(R u113 Z2531 113),(R Z5782 u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6598,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3560,Z6823,(R u1 Z43 1)⟩,⟨Z960,Z4500,(R Z7581 u104 104),Z960⟩,⟨Z1923,(R Z5117 u100 100),Z1923,Z1923⟩,⟨(R u118 Z2781 118),Z6006,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u38 Z262 38),Z3756,Z6979,(R u38 Z262 38)⟩,⟨Z1136,Z4730,Z7744,Z1136⟩,⟨Z2141,(R Z5294 u106 106),Z2141,Z2141⟩,⟨Z2992,(R Z6194 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z518 15),(R Z4004 u72 72),Z7139,(R u15 Z518 15)⟩,⟨(R Z1364 u31 31),(R (R Z4860 u72 72) u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2364,(R Z5634 u106 106),Z2364,Z2364⟩,⟨Z3196,(R Z6423 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z720,Z4202,Z7340,Z720⟩,⟨(R u32 Z1621 32),(R Z4964 u76 76),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5827,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3323,(R Z6651 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,Z6845,(R u1 Z104 1)⟩,⟨Z977,(R Z4577 u100 100),(R Z7645 u104 104),Z977⟩,⟨Z1983,(R Z5156 u100 100),Z1983,Z1983⟩,⟨(R u127 Z2834 127),Z6058,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3823,(R Z7009 u104 104),(R u79 Z344 79)⟩,⟨Z1181,(R Z4751 u72 72),(R Z7779 u104 104),Z1181⟩,⟨(R Z2214 u44 44),Z5431,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3056 127),(R Z6238 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4044 u72 72),(R Z7176 u82 82),(R Z587 u44 44)⟩,⟨(R u32 Z1401 32),(R (R Z4884 u72 72) u106 106),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5689 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u118 Z3218 118),Z6495,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z744 79),Z4318,(R Z7437 u104 104),(R u79 Z744 79)⟩,⟨Z1712,(R (R Z5013 u76 76) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2623 113),Z5853,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3399,Z6720,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z160,Z3668,Z6889,Z160⟩,⟨Z1006,Z4648,(R Z7672 u104 104),Z1006⟩,⟨Z2035,(R Z5215 u106 106),Z2035,Z2035⟩,⟨Z2884,Z6099,Z2884,Z2884⟩⟩,⟨⟨Z406,Z3861,(R Z7054 u88 88),Z406⟩,⟨(R Z1260 u26 26),(R (R Z4774 u72 72) u100 100),Z7839,(R Z1260 u26 26)⟩,⟨Z2312,(R Z5470 u100 100),Z2312,Z2312⟩,⟨(R u108 Z3100 108),Z6306,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4098 u76 76),(R Z7235 u82 82),(R u79 Z658 79)⟩,⟨Z1464,(R Z4900 u72 72),Z1464,Z1464⟩,⟨(R u108 Z2499 108),(R Z5766 u100 100),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3248 127),Z6546,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4360,(R Z7504 u88 88),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1809,(R Z5042 u76 76),Z1809,Z1809⟩,⟨Z2669,(R Z5887 u82 82),Z2669,Z2669⟩,⟨Z3458,(R Z6754 u82 82),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3465,(R Z6765 u88 88),(R u1 Z7 1)⟩,⟨(R u79 Z788 79),Z4422,(R Z7511 u88 88),(R u79 Z788 79)⟩,⟨(R Z1815 u100 100),(R Z5049 u76 76),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2678,Z5911,Z2678,Z2678⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3684,Z6897,(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1020 u82 82),(R Z4664 u106 106),Z7689,(R Z1020 u82 82)⟩,⟨Z2040,Z5235,Z2040,Z2040⟩,⟨Z2912,Z6110,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z420 1),Z3873,(R Z7083 u88 88),(R u1 Z420 1)⟩,⟨(R u90 Z1268 90),(R Z4783 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2327,Z5486,Z2327,Z2327⟩,⟨(R u108 Z3109 108),(R Z6323 u104 104),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z676,(R Z4112 u76 76),(R Z7245 u82 82),Z676⟩,⟨Z1490,(R Z4906 u76 76),Z1490,Z1490⟩,⟨(R u49 Z2512 49),(R (R Z5771 u100 100) u106 106),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3254 127),Z6559,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,(R Z6802 u88 88),(R u65 Z31 65)⟩,⟨Z934,Z4468,(R Z7536 u88 88),Z934⟩,⟨(R u38 Z1879 38),Z5090,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u49 Z2719 49),Z5978,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3718,(R (R Z6952 u88 88) u104 104),(R u65 Z226 65)⟩,⟨Z1064,Z4704,Z7719,Z1064⟩,⟨Z2105,(R (R Z5270 u100 100) u106 106),Z2105,Z2105⟩,⟨(R u113 Z2958 113),Z6158,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z472,(R Z3978 u72 72),Z7120,Z472⟩,⟨(R u90 Z1337 90),(R Z4835 u72 72),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u38 Z2353 38),Z5508,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3153 127),(R Z6378 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z707,(R Z4164 u106 106),Z7297,Z707⟩,⟨(R u90 Z1533 90),(R Z4934 u76 76),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2536 113),(R Z5787 u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6615,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,Z6830,(R u65 Z65 65)⟩,⟨Z965,Z4512,(R Z7612 u104 104),Z965⟩,⟨(R u38 Z1931 38),(R Z5128 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u118 (R u86 Z2794 86) 118),Z6026,(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3762,Z6991,(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1153 u31 31),(R (R Z4738 u72 72) u76 76),(R Z7751 u104 104),(R Z1153 u31 31)⟩,⟨Z2146,Z5300,Z2146,Z2146⟩,⟨(R u90 Z3006 90),(R (R Z6206 u82 82) u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4022 u72 72) u106 106),Z7151,(R u79 Z551 79)⟩,⟨Z1376,(R (R Z4865 u72 72) u100 100),Z1376,Z1376⟩,⟨Z2377,Z5643,Z2377,Z2377⟩,⟨(R Z3202 u54 54),Z6454,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u15 Z727 15),Z4224,Z7356,(R u15 Z727 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z4984 u76 76) u106 106),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2575 113),Z5834,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3335,Z6670,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,Z6853,(R u65 Z126 65)⟩,⟨Z982,(R Z4586 u100 100),(R Z7653 u104 104),Z982⟩,⟨Z2019,(R Z5175 u106 106),Z2019,Z2019⟩,⟨(R u127 Z2847 127),Z6070,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z365,Z3830,(R Z7016 u104 104),Z365⟩,⟨Z1192,(R Z4760 u72 72),(R Z7800 u104 104),Z1192⟩,⟨(R u108 Z2223 108),Z5441,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3068,Z6255,Z3068,Z3068⟩⟩,⟨⟨Z618,(R Z4052 u76 76),(R (R Z7203 u82 82) u88 88),Z618⟩,⟨Z1414,(R Z4889 u72 72),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5694,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3226,Z6510,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z750 79),(R Z4332 u100 100),(R Z7468 u104 104),(R u79 Z750 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5019 u76 76) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2635 113),Z5858,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3420,Z6736,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,Z6770,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4442 u106 106),(R (R Z7515 u88 88) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1822,(R Z5055 u76 76),Z1822,Z1822⟩,⟨Z2688,Z5939,Z2688,Z2688⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3694,(R Z6907 u82 82),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1037,Z4676,Z7696,Z1037⟩,⟨(R u38 Z2044 38),Z5241,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2921 49),Z6126,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3877,(R Z7089 u88 88),(R u65 Z437 65)⟩,⟨(R u90 Z1315 90),(R Z4805 u72 72),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2338,(R Z5491 u106 106),Z2338,Z2338⟩,⟨(R u108 Z3114 108),Z6338,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z689,(R Z4120 u76 76),(R Z7251 u82 82),Z689⟩,⟨Z1495,(R Z4918 u76 76),Z1495,Z1495⟩,⟨(R u49 Z2524 49),(R Z5775 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),(R Z6574 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3542,Z6807,(R u1 Z36 1)⟩,⟨Z940,Z4484,(R (R Z7548 u88 88) u104 104),Z940⟩,⟨Z1911,Z5096,Z1911,Z1911⟩,⟨(R u118 (R u113 Z2732 113) 118),Z5990,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3724,Z6971,(R u65 Z237 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z4712,Z7731,(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2121,(R Z5276 u100 100),Z2121,Z2121⟩,⟨Z2976,(R Z6170 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R Z483 u26 26),(R Z3990 u72 72),Z7128,(R Z483 u26 26)⟩,⟨Z1341,(R Z4841 u72 72),Z1341,Z1341⟩,⟨(R u38 Z2357 38),(R (R Z5610 u100 100) u106 106),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3164 127),(R Z6398 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z713,Z4178,(R Z7310 u88 88),Z713⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z4954 u76 76),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2541,(R Z5820 u106 106),Z2541,Z2541⟩,⟨(R u127 Z3293 127),Z6627,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3596,Z6835,(R Z87 u82 82)⟩,⟨Z970,(R (R Z4564 u100 100) u106 106),Z7635,Z970⟩,⟨(R u38 Z1939 38),(R Z5149 u100 100),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2808 63),(R Z6034 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3771,Z6997,(R u15 Z308 15)⟩,⟨Z1168,(R (R (R Z4744 u72 72) u76 76) u106 106),Z7758,Z1168⟩,⟨Z2156,Z5306,Z2156,Z2156⟩,⟨(R u63 Z3024 63),(R Z6218 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4030 u72 72),Z7159,(R Z562 u76 76)⟩,⟨Z1389,(R Z4877 u72 72),Z1389,Z1389⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5664 u100 100),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3210,Z6462,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z732 15),Z4236,(R Z7379 u104 104),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4990 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),(R Z5843 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3359,Z6699,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R Z6865 u104 104),(R u65 Z130 65)⟩,⟨Z986,Z4632,Z7659,Z986⟩,⟨(R Z2027 u104 104),Z5183,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2855,Z6078,Z2855,Z2855⟩⟩,⟨⟨Z372,Z3847,Z7026,Z372⟩,⟨(R u32 Z1202 32),(R Z4764 u72 72),Z7814,(R u32 Z1202 32)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z5450,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨Z3086,(R Z6267 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z634 15),(R Z4072 u76 76),(R (R Z7212 u82 82) u88 88),(R u15 Z634 15)⟩,⟨(R u90 Z1435 90),(R Z4893 u72 72),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2475 u44 44),Z5706,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3235 63),Z6530,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4344 u106 106),(R Z7489 u88 88),(R u79 Z757 79)⟩,⟨Z1770,(R Z5031 u76 76),Z1770,Z1770⟩,⟨Z2655,Z5865,Z2655,Z2655⟩,⟨Z3437,Z6742,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,Z6789,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4452,(R Z7523 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1830,Z5065,Z1830,Z1830⟩,⟨(R Z2696 u100 100),Z5955,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z201 1),Z3701,Z6920,(R u1 Z201 1)⟩,⟨(R Z1046 u22 22),Z4690,Z7702,(R Z1046 u22 22)⟩,⟨Z2048,Z5246,Z2048,Z2048⟩,⟨(R u113 Z2940 113),Z6134,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3881,Z7109,(R u65 Z447 65)⟩,⟨(R u90 Z1321 90),(R Z4810 u72 72),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2343,Z5499,Z2343,Z2343⟩,⟨Z3124,(R Z6359 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z693,Z4138,(R Z7262 u82 82),Z693⟩,⟨Z1500,(R Z4924 u76 76),Z1500,Z1500⟩,⟨(R u113 Z2528 113),(R Z5779 u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),Z6587,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3555,Z6820,(R u1 Z40 1)⟩,⟨Z950,Z4492,(R Z7556 u88 88),Z950⟩,⟨(R Z1919 u102 102),Z5100,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2743 113),Z5998,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z247,Z3738,(R Z6975 u104 104),Z247⟩,⟨Z1130,Z4724,Z7740,Z1130⟩,⟨(R Z2131 u106 106),Z5290,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2989 u26 26),(R Z6183 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4001 u72 72),Z7134,(R u90 Z502 90)⟩,⟨Z1356,(R Z4846 u72 72),Z1356,Z1356⟩,⟨Z2361,(R Z5614 u100 100),Z2361,Z2361⟩,⟨Z3177,Z6411,Z3177,Z3177⟩⟩,⟨⟨Z717,Z4188,(R Z7319 u88 88),Z717⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4961 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z5824,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,(R Z6639 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,(R Z6841 u104 104),(R u1 Z100 1)⟩,⟨Z974,(R Z4572 u100 100),Z7642,Z974⟩,⟨(R (R u38 Z1950 38) u54 54),(R Z5153 u100 100),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u63 Z2821 63),(R Z6046 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3799,(R Z7002 u104 104),(R u79 Z340 79)⟩,⟨(R Z1177 u88 88),(R (R Z4748 u72 72) u76 76),(R Z7769 u104 104),(R Z1177 u88 88)⟩,⟨Z2189,Z5310,Z2189,Z2189⟩,⟨(R u127 Z3049 127),(R Z6230 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z579,(R Z4038 u72 72),Z7169,Z579⟩,⟨Z1394,(R Z4881 u72 72),Z1394,Z1394⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5671 u100 100),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3215,Z6482,Z3215,Z3215⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4246,(R Z7407 u88 88),(R (R u15 Z741 15) u31 31)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4999 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),(R Z5847 u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,(R Z6714 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z152,Z3651,Z6873,Z152⟩,⟨Z990,Z4640,(R Z7667 u104 104),Z990⟩,⟨(R u38 Z2032 38),Z5209,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z2881 u54 54),Z6090,(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z377,Z3858,(R Z7045 u82 82),Z377⟩,⟨(R Z1256 u26 26),(R Z4769 u72 72),(R Z7827 u104 104),(R Z1256 u26 26)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z5466 u100 100) u106 106),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R Z3096 u44 44),Z6282,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4092 u76 76),(R Z7229 u82 82),(R u79 Z648 79)⟩,⟨Z1453,(R Z4897 u72 72),Z1453,Z1453⟩,⟨(R Z2479 u44 44),(R Z5763 u100 100),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3241 63),Z6539,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4354,(R Z7501 u88 88),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1789,(R Z5035 u76 76),Z1789,Z1789⟩,⟨Z2665,Z5875,Z2665,Z2665⟩,⟨Z3454,(R (R Z6750 u82 82) u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R Z6797 u88 88),(R u65 Z27 65)⟩,⟨(R Z888 u26 26),Z4460,(R Z7528 u88 88),(R Z888 u26 26)⟩,⟨Z1871,Z5070,Z1871,Z1871⟩,⟨Z2700,(R Z5963 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z213 1),Z3708,(R Z6947 u88 88),(R u1 Z213 1)⟩,⟨(R u86 Z1053 86),Z4698,Z7711,(R u86 Z1053 86)⟩,⟨Z2083,Z5255,Z2083,Z2083⟩,⟨(R u113 Z2952 113),(R Z6143 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z455,(R Z3895 u72 72),Z7114,Z455⟩,⟨(R u90 Z1330 90),(R (R Z4828 u72 72) u100 100),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2348,Z5504,Z2348,Z2348⟩,⟨(R u63 Z3139 63),(R Z6367 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z697,(R Z4152 u100 100),(R (R Z7275 u82 82) u104 104),Z697⟩,⟨(R u32 Z1516 32),(R (R Z4930 u76 76) u106 106),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2532 113),(R Z5783 u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3269 63),Z6599,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3561,Z6825,(R u1 Z44 1)⟩,⟨Z961,Z4502,Z7589,Z961⟩,⟨(R u38 Z1925 38),(R Z5120 u106 106),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u118 (R u86 Z2783 86) 118),Z6014,(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩⟩,⟨⟨(R u38 Z265 38),Z3758,Z6982,(R u38 Z265 38)⟩,⟨Z1141,Z4732,Z7745,Z1141⟩,⟨Z2142,(R Z5295 u106 106),Z2142,Z2142⟩,⟨(R u90 Z2995 90),(R Z6195 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4010 u72 72) u100 100),Z7142,(R u15 Z519 15)⟩,⟨(R Z1366 u31 31),(R (R (R Z4861 u72 72) u100 100) u106 106),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u38 Z2365 38),(R Z5635 u106 106),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3198 u54 54),Z6426,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z721,Z4204,(R Z7346 u104 104),Z721⟩,⟨(R u32 Z1623 32),(R Z4965 u76 76),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2569 113),Z5828,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,Z6658,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,Z6847,(R u65 Z115 65)⟩,⟨Z978,(R Z4579 u100 100),Z7646,Z978⟩,⟨Z2001,Z5166,Z2001,Z2001⟩,⟨(R u127 Z2837 127),Z6062,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3826,Z7010,(R u79 Z346 79)⟩,⟨(R u32 Z1187 32),(R Z4753 u72 72),(R Z7781 u104 104),(R u32 Z1187 32)⟩,⟨Z2215,(R Z5433 u100 100),Z2215,Z2215⟩,⟨(R u127 Z3057 127),Z6242,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4045 u72 72),(R Z7177 u82 82),(R Z588 u44 44)⟩,⟨Z1404,(R (R Z4885 u72 72) u106 106),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5690 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u118 Z3220 118),Z6498,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z745 79),Z4320,Z7444,(R u79 Z745 79)⟩,⟨(R u38 Z1723 38),(R (R (R Z5014 u76 76) u100 100) u106 106),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2624 113),Z5854,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,Z6721,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z161,Z3672,Z6890,Z161⟩,⟨Z1016,(R Z4652 u106 106),Z7674,Z1016⟩,⟨Z2036,Z5218,Z2036,Z2036⟩,⟨(R Z2885 u54 54),(R Z6102 u82 82),(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨(R u1 Z408 1),Z3863,Z7058,(R u1 Z408 1)⟩,⟨(R u90 Z1262 90),(R (R Z4777 u72 72) u106 106),Z7841,(R u90 Z1262 90)⟩,⟨Z2313,(R Z5471 u100 100),Z2313,Z2313⟩,⟨Z3101,Z6310,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z659 79),(R Z4100 u76 76),(R Z7237 u82 82),(R u79 Z659 79)⟩,⟨Z1465,(R Z4901 u72 72),Z1465,Z1465⟩,⟨(R Z2504 u104 104),(R Z5767 u100 100),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3249 127),Z6547,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4362,(R (R Z7505 u88 88) u104 104),(R u15 Z765 15)⟩,⟨Z1810,(R Z5043 u76 76),Z1810,Z1810⟩,⟨Z2670,Z5895,Z2670,Z2670⟩,⟨Z3460,(R Z6755 u82 82),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39077 ok39077)
