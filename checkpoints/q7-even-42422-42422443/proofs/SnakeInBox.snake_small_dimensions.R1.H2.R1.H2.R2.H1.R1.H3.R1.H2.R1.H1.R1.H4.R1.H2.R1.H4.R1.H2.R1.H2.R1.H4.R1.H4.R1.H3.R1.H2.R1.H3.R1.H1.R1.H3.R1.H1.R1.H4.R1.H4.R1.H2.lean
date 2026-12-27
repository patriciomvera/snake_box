import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s36249 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112163273441296) (lf 990873288056635412) (lf 57349)) (node (lf 10773348927599102173218) (lf 98959536488472) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 121509793849541) (lf 8265006136212335362102) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577896633) (lf 1004423676336767044) (lf 16577896633) (lf 16577896633))) (node (node (lf 9731907719) (lf 13691543592) (lf 9002983975657512042532) (lf 9731907719)) (node (lf 32439150206995) (lf 1008926169741606936) (lf 32439150206995) (lf 32439150206995)) (node (lf 103367511432038939215151174) (lf 138552156323952) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105473) (lf 1098953083653816328) (lf 2105473) (lf 2105473))) (node (node (lf 29138736029715) (lf 981891934036115520) (lf 9002920932959310135346) (lf 29138736029715)) (node (lf 93696104730989123407855654) (lf 8265123215508996046876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103053652125) (lf 120952655151116) (lf 139103053652125) (lf 139103053652125)) (node (lf 3326247) (lf 7969939270536971042824) (lf 3326247) (lf 3326247))) (node (node (lf 85837127537679366701088780) (lf 864770297587630096) (lf 972886377069412422) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 810743597954924590) (lf 1564855) (lf 1564855)) (node (lf 9224444023324234301610) (lf 882796792805621798) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424599) (lf 990910671452045324) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597575) (lf 102265520603160) (lf 7231871364596804927524) (lf 1597575)) (node (lf 100066766635142) (lf 963865983540641816) (lf 100066766635142) (lf 100066766635142)) (node (lf 1071978770998051014) (lf 7600923351756606799930) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980599027) (lf 1004418179181199434) (lf 16980599027) (lf 16980599027))) (node (node (lf 1206980094170578948) (lf 864786796906020910) (lf 9002839861568947552294) (lf 1206980094170578948)) (node (lf 8929061901273753084066) (lf 6641611578635998052380) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510288921) (lf 118760074371160) (lf 6510288921) (lf 6510288921)) (node (lf 3219847) (lf 7748371176069194350600) (lf 3219847) (lf 3219847))) (node (node (lf 3691192343) (lf 138552156905596) (lf 7969876246530466807864) (lf 3691192343)) (node (lf 1515577) (lf 112162266054696) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 891794096455729172) (lf 1843297) (lf 1843297)) (node (lf 3277107) (lf 1062930883167813644) (lf 3277107) (lf 3277107))) (node (node (lf 86441664369572614215221262) (lf 8264952072126085890064) (lf 1062968266563715152) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 1008901981559586862) (lf 1630403) (lf 1630403)) (node (lf 7449731119) (lf 1098971775352168490) (lf 7449731119) (lf 7449731119)) (node (lf 3514795) (lf 7748380189865518874644) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 878297595318222876) (lf 8117369123332002562084) (lf 4630683653)) (node (lf 11745452171) (lf 927841584031383576) (lf 11745452171) (lf 11745452171)) (node (lf 120410953375891) (lf 9298167921729048674362) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389501021) (lf 129749620613200) (lf 8389501021) (lf 8389501021))) (node (node (lf 13892968591) (lf 1008913530995081268) (lf 9002983976757023670310) (lf 13892968591)) (node (lf 3825639445) (lf 6863008536317934354460) (lf 3825639445) (lf 3825639445)) (node (lf 138003542139083) (lf 1004418174752014344) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293453) (lf 6789203534629336137736) (lf 3293453) (lf 3293453))) (node (node (lf 48932092846101) (lf 123156241973344) (lf 1098979471933440056) (lf 48932092846101)) (node (lf 12953526453) (lf 112162668757032) (lf 12953526453) (lf 12953526453)) (node (lf 876647) (lf 1098983322371915796) (lf 876647) (lf 876647)) (node (lf 3547567) (lf 990883183660941324) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 8043645186436697161744) (lf 1318945) (lf 1318945)) (node (lf 963883583311200390) (lf 7600923348458071916596) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8255332403) (lf 882810542673657912) (lf 8255332403) (lf 8255332403)) (node (lf 3506545) (lf 801722102901522452) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13355786375) (lf 1008913529384468508) (lf 9002893903664964468772) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 1135012667535654936) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5570600981) (lf 8265123235300205346880) (lf 5570600981) (lf 5570600981)) (node (lf 115457138689183988937637950) (lf 1062972122102333528) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5570207763) (lf 878307492936286266) (lf 945849385739747370) (lf 5570207763)) (node (lf 134702591025317) (lf 864776897878818844) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241869853) (lf 122607492284428) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 882780299124572168) (lf 3490077) (lf 3490077))) (node (node (lf 10537361555) (lf 1008885487810838544) (lf 9002920942854914785348) (lf 10537361555)) (node (lf 8389091381) (lf 138552156323880) (lf 8389091381) (lf 8389091381)) (node (lf 6912794663) (lf 90166329475108) (lf 6912794663) (lf 6912794663)) (node (lf 3293515) (lf 107757508788236) (lf 3293515) (lf 3293515))) (node (node (lf 15101075617) (lf 8265123208911926280208) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519691862294538) (lf 963869283820683316) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980549875) (lf 1098983324787834936) (lf 16980549875) (lf 16980549875)) (node (lf 3506559) (lf 7453367392674450538516) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 90119) (lf 89619862257680) (lf 8117513229723985657876) (lf 90119)) (node (lf 12148056197) (lf 13690535960) (lf 12148056197) (lf 12148056197)) (node (lf 1062970472097464516) (lf 963882482657837110) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17248985273) (lf 1098986069003329604) (lf 17248985273) (lf 17248985273))) (node (node (lf 1812045835) (lf 119857706909736) (lf 7231889380094826070054) (lf 1812045835)) (node (lf 92487031301390908245950482) (lf 138546787516440) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748167) (lf 9298167932724164952142) (lf 119311441748167) (lf 119311441748167)) (node (lf 8657969249) (lf 6789068426640514777096) (lf 8657969249) (lf 8657969249))) (node (node (lf 3556974613) (lf 107215269527616) (lf 1062947375842721842) (lf 3556974613)) (node (lf 101717107957911) (lf 9298167905236374257692) (lf 101717107957911) (lf 101717107957911)) (node (lf 9298167940976811278492) (lf 134155384815628) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3506473) (lf 8117540244724680163336) (lf 3506473) (lf 3506473))) (node (node (lf 990879889489084564) (lf 79172353720336) (lf 9003074066341757288518) (lf 990879889489084564)) (node (lf 8657575993) (lf 918836590242381870) (lf 8657575993) (lf 8657575993)) (node (lf 1639378441600868458) (lf 1004423674323501094) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3391835) (lf 6125057704176870785044) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 113262784528408) (lf 7969741127546529169444) (lf 1335443)) (node (lf 31338833158153) (lf 837768490630152216) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092016033906830) (lf 9298023806540972556346) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315739) (lf 990902975072010314) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140973575) (lf 1008913530592428078) (lf 8117450189224807006246) (lf 1140973575)) (node (lf 1482805) (lf 918829991964557340) (lf 1482805) (lf 1482805)) (node (lf 1777879) (lf 1004384089891045384) (lf 1777879) (lf 1777879)) (node (lf 3318163) (lf 6272640657369000624136) (lf 3318163) (lf 3318163))) (node (node (lf 5838921751) (lf 113262784806990) (lf 891813886658396216) (lf 5838921751)) (node (lf 35737953558569) (lf 1008905279020367912) (lf 35737953558569) (lf 35737953558569)) (node (lf 106389051217826615441096736) (lf 81370236452884) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3506487) (lf 882795691481792524) (lf 3506487) (lf 3506487))) (node (node (lf 1564833) (lf 7084369458605781860368) (lf 1099008059235991632) (lf 1564833)) (node (lf 1459221259480481796) (lf 7896026217641687826484) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407344681134) (lf 882810542271004722) (lf 131407344681134) (lf 131407344681134)) (node (lf 3342691) (lf 6567806583544469602324) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13221568645) (lf 878300893853155356) (lf 7453313358275015016484) (lf 13221568645)) (node (lf 15771984011) (lf 864793387331960856) (lf 15771984011) (lf 15771984011)) (node (lf 981902380672499858) (lf 1008918479602712640) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141304224719069) (lf 972892974609006674) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 44531361898505) (lf 1135006070465912884) (lf 801734197529428010) (lf 44531361898505)) (node (lf 64325255864341) (lf 819740901605031964) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855771) (lf 1004423672310235144) (lf 138003407855771) (lf 138003407855771)) (node (lf 3457297) (lf 8117369107938839773192) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252200188107210772) (lf 138549404860528) (lf 9002956965054864048184) (lf 84628054252200188107210772)) (node (lf 3959775259) (lf 1135009369000722472) (lf 3959775259) (lf 3959775259)) (node (lf 1990891) (lf 1004393987374891044) (lf 1990891) (lf 1990891)) (node (lf 3260741) (lf 972870983906312204) (lf 3260741) (lf 3260741))) (node (node (lf 6509830173) (lf 927853683088670736) (lf 6509830173) (lf 6509830173)) (node (lf 14564253833) (lf 864790092018352180) (lf 14564253833) (lf 14564253833)) (node (lf 16443662547) (lf 909832140437930040) (lf 16443662547) (lf 16443662547)) (node (lf 3277173) (lf 8707664924895688933396) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13355901063) (lf 1135014318951071772) (lf 7969903257133114802212) (lf 13355901063)) (node (lf 11745419407) (lf 123158993305624) (lf 11745419407) (lf 11745419407)) (node (lf 6241853461) (lf 9298167925027583557696) (lf 6241853461) (lf 6241853461)) (node (lf 2105567) (lf 1062972122370768988) (lf 2105567) (lf 2105567))) (node (node (lf 5570453523) (lf 1008908582051905594) (lf 1098971775352045610) (lf 5570453523)) (node (lf 1098979476296319140) (lf 981896879422521372) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057693) (lf 107764957872140) (lf 68725987057693) (lf 68725987057693)) (node (lf 3440927) (lf 8707745983091911983112) (lf 3440927) (lf 3440927))) (node (node (lf 12550627475) (lf 6641530507245635469328) (lf 1062957271447371844) (lf 12550627475)) (node (lf 8389140509) (lf 1008923970718318632) (lf 8389140509) (lf 8389140509)) (node (lf 7449960491) (lf 1004421475165995044) (lf 7449960491) (lf 7449960491)) (node (lf 3490127) (lf 1098986069003108364) (lf 3490127) (lf 3490127))) (node (node (lf 319523) (lf 85764591550488) (lf 319523) (lf 319523)) (node (lf 129207314784459) (lf 9298140896832749518900) (lf 129207314784459) (lf 129207314784459)) (node (lf 138554908754100) (lf 891820484734795844) (lf 138554908754100) (lf 138554908754100)) (node (lf 878287698908119056) (lf 8117450179329202356244) (lf 878287698908119056) (lf 878287698908119056))))) (node (node (node (node (lf 1106053) (lf 107212852920344) (lf 8707836061681529323540) (lf 1106053)) (node (lf 30239724199943) (lf 7516520472) (lf 30239724199943) (lf 30239724199943)) (node (lf 1062970472097464516) (lf 9298086854736732602422) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2105561) (lf 945864779774967878) (lf 2105561) (lf 2105561))) (node (node (lf 11476787339) (lf 13087146024) (lf 7231925408891845099558) (lf 11476787339)) (node (lf 133602945179827) (lf 837755296490520604) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191327264458147414166) (lf 1008923971792142422) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249050849) (lf 7969660047360073564168) (lf 17249050849) (lf 17249050849))) (node (node (lf 99516339626117) (lf 113263389466702) (lf 8707836078174203740210) (lf 99516339626117)) (node (lf 100617327796375) (lf 864786790262095912) (lf 100617327796375) (lf 100617327796375)) (node (lf 794719) (lf 1004396185324437524) (lf 794719) (lf 794719)) (node (lf 3309867) (lf 9003074032256896827400) (lf 3309867) (lf 3309867))) (node (node (lf 120957017759892) (lf 918829991159250960) (lf 1098989367538090058) (lf 120957017759892)) (node (lf 17248559265) (lf 9298023799943902789678) (lf 17248559265) (lf 17248559265)) (node (lf 16980484331) (lf 1004400584847409194) (lf 16980484331) (lf 16980484331)) (node (lf 3539291) (lf 738671708118220820) (lf 3539291) (lf 3539291)))) (node (node (node (lf 872488965) (lf 123156241842200) (lf 7231889378995314442276) (lf 872488965)) (node (lf 1400875) (lf 963869282075574296) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 8265069188806141919290) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846119099) (lf 115455096930384) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956875) (lf 878301994975412276) (lf 945847186716491814) (lf 9731956875)) (node (lf 64325255864371) (lf 7084360458003596869660) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961290) (lf 1004403881100640264) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227913) (lf 8117315064743311228936) (lf 3227913) (lf 3227913))) (node (node (lf 14429642887) (lf 117660831318102) (lf 909828285167910968) (lf 14429642887)) (node (lf 35737953542169) (lf 864791188308672552) (lf 35737953542169) (lf 35737953542169)) (node (lf 1153045214564942040) (lf 1004418175557320724) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277117) (lf 1098968476816801804) (lf 3277117) (lf 3277117))) (node (node (lf 1564827) (lf 918836588229115920) (lf 9003002015344788996178) (lf 1564827)) (node (lf 56630687948871) (lf 9297978767246163886132) (lf 56630687948871) (lf 56630687948871)) (node (lf 1657386792662171728) (lf 97862910869554) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3309933) (lf 765693305882492948) (lf 3309933) (lf 3309933)))) (node (node (node (lf 882795696851320965) (lf 864780749122306076) (lf 8117396144929766834212) (lf 882795696851320965)) (node (lf 15906201765) (lf 102262098051096) (lf 15906201765) (lf 15906201765)) (node (lf 6241853523) (lf 8043708263219759530048) (lf 6241853523) (lf 6241853523)) (node (lf 1153060609606975724) (lf 1062972121699680338) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10035389081661512728588) (lf 112162401181750) (lf 7748461266753439596586) (lf 10035389081661512728588)) (node (lf 64324987297813) (lf 7600896313666168111132) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675162) (lf 105013292728332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293461) (lf 7453313342881852227592) (lf 3293461) (lf 3293461))) (node (node (lf 1269787) (lf 810727101253746704) (lf 8707854095871248138296) (lf 1269787)) (node (lf 1126004372998078634) (lf 981890277923356712) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990819) (lf 1004403882979688484) (lf 1990819) (lf 1990819)) (node (lf 3211591) (lf 972875381952888844) (lf 3211591) (lf 3211591))) (node (node (lf 4362346513) (lf 112159850627088) (lf 4362346513) (lf 4362346513)) (node (lf 1613961) (lf 981896881033134132) (lf 1613961) (lf 1613961)) (node (lf 16846315731) (lf 122607895183416) (lf 16846315731) (lf 16846315731)) (node (lf 3449251) (lf 7453313349478921994260) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13745036271623) (lf 107214463729704) (lf 990882084149657636) (lf 13745036271623)) (node (lf 8781505959233624260750) (lf 981897974504865816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852499013) (lf 113263388786766) (lf 7852499013) (lf 7852499013)) (node (lf 2056415) (lf 1099008066416705644) (lf 2056415) (lf 2056415))) (node (node (lf 14161191059) (lf 112163072270400) (lf 7969822200036403380274) (lf 14161191059)) (node (lf 1098979476296204436) (lf 7896134290838605381660) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 139103322218715) (lf 6375997452) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178789) (lf 7748542312855034740744) (lf 3178789) (lf 3178789))) (node (node (lf 14698373275) (lf 918820095554453520) (lf 8707809066472044118084) (lf 14698373275)) (node (lf 1423205655862738972) (lf 1135026961187029032) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 16846266603) (lf 1098983323445657636) (lf 16846266603) (lf 16846266603)) (node (lf 3244369) (lf 972888576092618764) (lf 3244369) (lf 3244369))) (node (node (lf 1368227) (lf 837755296490422296) (lf 1368227) (lf 1368227)) (node (lf 120410416439435) (lf 7084387493895012302902) (lf 120410416439435) (lf 120410416439435)) (node (lf 2023667) (lf 122608700489796) (lf 2023667) (lf 2023667)) (node (lf 810737552788455440) (lf 7969885233938512265236) (lf 810737552788455440) (lf 810737552788455440))))) (node (node (node (node (lf 1597573) (lf 95668450738200) (lf 9003074038853966594068) (lf 1597573)) (node (lf 100617059360903) (lf 837765192095219736) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 1008906379606097974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056315) (lf 1004423676470984774) (lf 2056315) (lf 2056315))) (node (node (lf 909820593553129611) (lf 819750800632234030) (lf 7231952430489609371686) (lf 909820593553129611)) (node (lf 133603213631667) (lf 981870486713860124) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777753) (lf 1135026961187209306) (lf 1777753) (lf 1777753)) (node (lf 17248821441) (lf 6567779555349635563528) (lf 17248821441) (lf 17248821441))) (node (node (lf 98966046916740) (lf 123158994116704) (lf 7305793459875714990136) (lf 98966046916740)) (node (lf 9076653869361651925158) (lf 1135002771930857512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843423) (lf 1004403881905946644) (lf 1843423) (lf 1843423)) (node (lf 3506479) (lf 828743699054886924) (lf 3506479) (lf 3506479))) (node (node (lf 778273) (lf 918833289694183440) (lf 972892974139195472) (lf 778273)) (node (lf 581699) (lf 1135019267961356334) (lf 581699) (lf 581699)) (node (lf 1957999) (lf 93464864358442) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 9002749779680795328532) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 138549404860440) (lf 6789203550022498926628) (lf 1409392645)) (node (lf 10994736881380318601250) (lf 1135006070465789976) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 63228026216531) (lf 963872582355566650) (lf 63228026216531) (lf 63228026216531)) (node (lf 8658067573) (lf 122610042732624) (lf 8658067573) (lf 8658067573))) (node (node (lf 11745222795) (lf 112163273736244) (lf 1098969576328790054) (lf 11745222795)) (node (lf 29140480991253) (lf 8043591149838238384156) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825607806998102042) (lf 1004413776705437704) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178765) (lf 765686708812726280) (lf 3178765) (lf 3178765))) (node (node (lf 31337759301641) (lf 119857707090010) (lf 945857082321141816) (lf 31337759301641)) (node (lf 11511056563710483300376) (lf 1008906378532012072) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1153045214564909216) (lf 1004421474092253204) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3440961) (lf 882796790993436684) (lf 3440961) (lf 3440961))) (node (node (lf 1826967) (lf 9297996761853464100880) (lf 1826967) (lf 1826967)) (node (lf 12027736550504384708614) (lf 8264979113515059462196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990771) (lf 1004423675128807474) (lf 1990771) (lf 1990771)) (node (lf 3408241) (lf 9002776801278559600660) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4765048839) (lf 963877533110681628) (lf 7748515306650433257508) (lf 4765048839)) (node (lf 25841409253391) (lf 963875879145439256) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241804357) (lf 8043744292016778559552) (lf 6241804357) (lf 6241804357)) (node (lf 1153060609204256988) (lf 990910678095855704) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10805715081) (lf 107214598438966) (lf 7969876238833885413418) (lf 10805715081)) (node (lf 99517816152213) (lf 918839887569354780) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321755) (lf 122606552645644) (lf 6510321755) (lf 6510321755)) (node (lf 3473689) (lf 8117396129536604045320) (lf 3473689) (lf 3473689))) (node (node (lf 6107127827) (lf 112159849906192) (lf 8707755023276515573828) (lf 6107127827)) (node (lf 4362559541) (lf 113263388508200) (lf 4362559541) (lf 4362559541)) (node (lf 7315693605) (lf 1004411579561197604) (lf 7315693605) (lf 7315693605)) (node (lf 3342663) (lf 945857082320945164) (lf 3342663) (lf 3342663))) (node (node (lf 12953329821) (lf 9298086833846011674640) (lf 12953329821) (lf 12953329821)) (node (lf 58829979639883) (lf 8265069185507607035956) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007157) (lf 972878680957845560) (lf 2007157) (lf 2007157)) (node (lf 3391869) (lf 8117396136133673811988) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9740061023700435124228) (lf 105557411561507) (lf 8117513238520078680100) (lf 9740061023700435124228)) (node (lf 1581201) (lf 981902372551442456) (lf 1581201) (lf 1581201)) (node (lf 12544308438262711205908) (lf 1135024767532761174) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2023615) (lf 74772159496200) (lf 2023615) (lf 2023615))) (node (node (lf 14161240211) (lf 927848738507571264) (lf 8707746006181656166450) (lf 14161240211)) (node (lf 65424767508519) (lf 9298086840443081441308) (lf 65424767508519) (lf 65424767508519)) (node (lf 139103053766813) (lf 118760074313740) (lf 139103053766813) (lf 139103053766813)) (node (lf 3309861) (lf 972852292208951304) (lf 3309861) (lf 3309861))) (node (node (lf 1946329101) (lf 9297861653864642740240) (lf 9002983993249698086980) (lf 1946329101)) (node (lf 516151) (lf 6715425586424339398702) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 860285396503117862) (lf 16040943787) (lf 16040943787)) (node (lf 3277139) (lf 129749620490252) (lf 3277139) (lf 3277139))) (node (node (lf 29139809902597) (lf 1008892084880637976) (lf 29139809902597) (lf 29139809902597)) (node (lf 8043708269824413548682) (lf 837769593765707830) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577880247) (lf 972885284470063172) (lf 16577880247) (lf 16577880247)) (node (lf 837759150552727568) (lf 8707773011286746021908) (lf 837759150552727568) (lf 837759150552727568)))))) (node (node (node (node (node (lf 90117) (lf 981891930814890000) (lf 1062930883168305172) (lf 90117)) (node (lf 10773348921001831055364) (lf 100059182333976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130305886871749) (lf 864791191529979958) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023641) (lf 1062957277017636932) (lf 2023641) (lf 2023641))) (node (node (lf 9731907717) (lf 13691805736) (lf 9003001990056021557284) (lf 9731907717)) (node (lf 32439284424723) (lf 1135026961187029016) (lf 32439284424723) (lf 32439284424723)) (node (lf 103366625961301253300994070) (lf 8265105228598277226574) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8658067569) (lf 6051198663690790535176) (lf 8658067569) (lf 8658067569))) (node (node (lf 1677893651) (lf 1008911880586788928) (lf 945853783786258482) (lf 1677893651)) (node (lf 93696104730989123407855638) (lf 981870488190664732) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232520908) (lf 122610311200780) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3375401) (lf 8117513223126915891208) (lf 3375401) (lf 3375401))) (node (node (lf 121506572230805) (lf 112159850037264) (lf 1062958370958999622) (lf 121506572230805)) (node (lf 1564847) (lf 9297969756748374245422) (lf 1564847) (lf 1564847)) (node (lf 1941613) (lf 1004410480183771174) (lf 1941613) (lf 1941613)) (node (lf 3277145) (lf 1062968266563715084) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1204363) (lf 105564055535640) (lf 7453232293481722200100) (lf 1204363)) (node (lf 31338833174565) (lf 1008901980485435416) (lf 31338833174565) (lf 31338833174565)) (node (lf 999912930287337614) (lf 7896071256936496496698) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980599019) (lf 972888583004946506) (lf 16980599019) (lf 16980599019))) (node (node (lf 1206980094371930116) (lf 878307492130979886) (lf 882796791798988838) (lf 1206980094371930116)) (node (lf 8929043885775664726162) (lf 6715398554930970476572) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549291054346977304) (lf 120959097626716) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3227907) (lf 7969732104954111623176) (lf 3227907) (lf 3227907))) (node (node (lf 5838675991) (lf 1008919577168183374) (lf 8117450199120411656248) (lf 5838675991)) (node (lf 35737953558581) (lf 927840484519739432) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555800657) (lf 1004411578487455764) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359031) (lf 1098959680723648524) (lf 3359031) (lf 3359031))) (node (node (lf 1319067) (lf 810727105280507920) (lf 1098997064119550032) (lf 1319067)) (node (lf 1663171) (lf 6863008549512073887796) (lf 1663171) (lf 1663171)) (node (lf 16040943823) (lf 1099000916034355242) (lf 16040943823) (lf 16040943823)) (node (lf 3539297) (lf 7969741118750436147220) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630814725) (lf 810733698323603484) (lf 9002812838871671652388) (lf 4630814725)) (node (lf 15772016811) (lf 1008906378532012056) (lf 15772016811) (lf 15772016811)) (node (lf 133605092909203) (lf 1135009369001164858) (lf 133605092909203) (lf 133605092909203)) (node (lf 114852675792889672658419804) (lf 134148203995216) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1187857) (lf 98966986162228) (lf 9003001991155533185062) (lf 1187857)) (node (lf 7852204085) (lf 7084369465202851627036) (lf 7852204085) (lf 7852204085)) (node (lf 121510733373595) (lf 972852292678778888) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326221) (lf 7231925392399170682888) (lf 3326221) (lf 3326221))) (node (node (lf 48932092846089) (lf 123158389456992) (lf 7969939296925250109496) (lf 48932092846089)) (node (lf 105565532897460) (lf 927843783054671912) (lf 105565532897460) (lf 105565532897460)) (node (lf 942183) (lf 1098959680724262932) (lf 942183) (lf 942183)) (node (lf 3178821) (lf 1098969576328445964) (lf 3178821) (lf 3178821))) (node (node (lf 2214830105) (lf 8265006115321614434320) (lf 2214830105) (lf 2214830105)) (node (lf 14564253893) (lf 7896071253637961613364) (lf 14564253893) (lf 14564253893)) (node (lf 7718199347) (lf 882806688410271800) (lf 7718199347) (lf 7718199347)) (node (lf 3539313) (lf 7748434233061047418900) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11208351879) (lf 89620667564060) (lf 891802891542118436) (lf 11208351879)) (node (lf 11745452199) (lf 113263388508184) (lf 11745452199) (lf 11745452199)) (node (lf 7852417045) (lf 981890279399964736) (lf 7852417045) (lf 7852417045)) (node (lf 2105595) (lf 1098997069152944216) (lf 2105595) (lf 2105595))) (node (node (lf 3422740499) (lf 112162669617210) (lf 972870983906623530) (lf 3422740499)) (node (lf 134702591025301) (lf 9298023790048298139676) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718605853) (lf 105015708942348) (lf 68725718605853) (lf 68725718605853)) (node (lf 3522845) (lf 7748515291257270468616) (lf 3522845) (lf 3522845))) (node (node (lf 10537361547) (lf 79172353589264) (lf 945863679390908484) (lf 10537361547)) (node (lf 8389091357) (lf 1008919572671741992) (lf 8389091357) (lf 8389091357)) (node (lf 1925227) (lf 122606553006116) (lf 1925227) (lf 1925227)) (node (lf 3342667) (lf 972885277557686284) (lf 3342667) (lf 3342667))) (node (node (lf 1008911880453062800) (lf 9298140877041540218896) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 120410416455883) (lf 9298122882434240004148) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443662517) (lf 1098979471933562936) (lf 16443662517) (lf 16443662517)) (node (lf 3539327) (lf 882786896194338836) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155655) (lf 107212048302096) (lf 8707809040083765051412) (lf 155655)) (node (lf 98967120789636) (lf 113254932480024) (lf 98967120789636) (lf 98967120789636)) (node (lf 120960038027460) (lf 1008918478931623990) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007257) (lf 1099000917779185732) (lf 2007257) (lf 2007257))) (node (node (lf 2885787659) (lf 119859854393384) (lf 7453250308979743342630) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 783712100156768284) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415315) (lf 1135020364117442638) (lf 135804250415315) (lf 135804250415315)) (node (lf 8657969217) (lf 7231790284410349322248) (lf 8657969217) (lf 8657969217))) (node (node (lf 3557007381) (lf 1135012670153392192) (lf 1098976173398556722) (lf 3557007381)) (node (lf 135802102669491) (lf 1134992876326748188) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135028616763637916) (lf 1004392886789505044) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3162411) (lf 8707836055084459556872) (lf 3162411) (lf 3162411))) (node (node (lf 990879889489084564) (lf 1134986279256391696) (lf 972888576092667978) (lf 990879889489084564)) (node (lf 11806492703664705568800) (lf 918839888777314350) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1639378441399517284) (lf 1062954526560845862) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3440987) (lf 6567779561946705330196) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 117658683621400) (lf 8117315080136474017828) (lf 1597587)) (node (lf 1333096278779019300) (lf 864790088797028376) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 62128917192783) (lf 1008918479200059450) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315707) (lf 1004423676739420234) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154255887) (lf 107214061568046) (lf 8707745999584586399782) (lf 3154255887)) (node (lf 3825639475) (lf 9297942725255005323292) (lf 3825639475) (lf 3825639475)) (node (lf 1843417) (lf 1004392885984198664) (lf 1843417) (lf 1843417)) (node (lf 3350935) (lf 6789149491433807593480) (lf 3350935) (lf 3350935))) (node (node (lf 12282159251) (lf 1135020366734786638) (lf 7969885253729721565240) (lf 12282159251)) (node (lf 35737953558553) (lf 98963563118632) (lf 35737953558553) (lf 35737953558553)) (node (lf 106390194929471084095537184) (lf 122605479264276) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3277113) (lf 90165322481676) (lf 3277113) (lf 3277113))) (node (node (lf 1826977) (lf 918834389205827600) (lf 8117540285406610391122) (lf 1826977)) (node (lf 13758931077) (lf 8043600170231632674868) (lf 13758931077) (lf 13758931077)) (node (lf 62129856946257) (lf 882803389875388466) (lf 62129856946257) (lf 62129856946257)) (node (lf 3178861) (lf 6789167512429386874900) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11074183301) (lf 819744752848519196) (lf 828752496758816804) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 112162668757016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089988771729391762) (lf 112163071852608) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141304224653533) (lf 1004421478253002834) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18143082815497) (lf 1135014320561684532) (lf 9002812842170206535722) (lf 18143082815497)) (node (lf 3557072917) (lf 9297978754052024352796) (lf 3557072917) (lf 3557072917)) (node (lf 138003407790235) (lf 1062972116733624328) (lf 138003407790235) (lf 138003407790235)) (node (lf 3490065) (lf 9002812823478508863496) (lf 3490065) (lf 3490065))) (node (node (lf 84628054252196339615170568) (lf 138551552344176) (lf 8117540271112959230008) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 112163071459368) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 860280998322323492) (lf 1925315) (lf 1925315)) (node (lf 3293509) (lf 1098971775351734284) (lf 3293509) (lf 3293509))) (node (node (lf 2214797329) (lf 963882480107700240) (lf 2214797329) (lf 2214797329)) (node (lf 1630345) (lf 9298023803242437673012) (lf 1630345) (lf 1630345)) (node (lf 16443662515) (lf 909828286174543928) (lf 16443662515) (lf 16443662515)) (node (lf 3309941) (lf 9002812830075578630164) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13356032135) (lf 95668450738216) (lf 9002920925262728740900) (lf 13356032135)) (node (lf 16040452263) (lf 13691125784) (lf 16040452263) (lf 16040452263)) (node (lf 7852466245) (lf 1135012667536048192) (lf 7852466245) (lf 7852466245)) (node (lf 2105535) (lf 1098999263142862940) (lf 2105535) (lf 2105535))) (node (node (lf 10134659219) (lf 102265521045562) (lf 8117540263416377835562) (lf 10134659219)) (node (lf 1098979476296319124) (lf 1008918477186793500) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8389369885) (lf 107758515421196) (lf 8389369885) (lf 8389369885)) (node (lf 3473695) (lf 9002893888271801679880) (lf 3473695) (lf 3473695))) (node (node (lf 14698111123) (lf 6715317483540607893520) (lf 1098986069003206724) (lf 14698111123)) (node (lf 8389042205) (lf 117655261069352) (lf 8389042205) (lf 8389042205)) (node (lf 8255266859) (lf 1004423674189283364) (lf 8255266859) (lf 8255266859)) (node (lf 3539279) (lf 108857020432396) (lf 3539279) (lf 3539279))) (node (node (lf 352291) (lf 783712100156669976) (lf 352291) (lf 352291)) (node (lf 120410282221707) (lf 1008905280094470196) (lf 120410282221707) (lf 120410282221707)) (node (lf 7986896951) (lf 1004411581708681284) (lf 7986896951) (lf 7986896951)) (node (lf 89619861667856) (lf 8707745989688981749780) (lf 89619861667856) (lf 89619861667856))))) (node (node (node (node (lf 1138821) (lf 2684641304) (lf 9002983966861419020308) (lf 1138821)) (node (lf 56628540203047) (lf 138546786926616) (lf 56628540203047) (lf 56628540203047)) (node (lf 129757137707204) (lf 8265105215404137693238) (lf 129757137707204) (lf 129757137707204)) (node (lf 2105529) (lf 972886377539240006) (lf 2105529) (lf 2105529))) (node (node (lf 11476885643) (lf 138549404860456) (lf 7453286337776762372134) (lf 11476885643)) (node (lf 102816485367955) (lf 864776894657396764) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798002144061571222) (lf 9298167937122211463254) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249050817) (lf 8117233999950018412552) (lf 17249050817) (lf 17249050817))) (node (node (lf 810733704834072708) (lf 117661435977814) (lf 9002983983354093436978) (lf 810733704834072708)) (node (lf 135801968418983) (lf 112161863352360) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 1004400583371014164) (lf 778331) (lf 778331)) (node (lf 3359023) (lf 747678904554258444) (lf 3359023) (lf 3359023))) (node (node (lf 270363) (lf 6715425569931664982032) (lf 7969939306820854759498) (lf 270363)) (node (lf 1153027620231119008) (lf 927853685101936686) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726093) (lf 860288695306485802) (lf 15906726093) (lf 15906726093)) (node (lf 3277149) (lf 7748371182666264117268) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1409359877) (lf 123158389325848) (lf 765702101975515172) (lf 1409359877)) (node (lf 32438747488267) (lf 981883680853491736) (lf 32438747488267) (lf 32438747488267)) (node (lf 1513262256791076880) (lf 927843785336537146) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 9298289549712696230074) (lf 122609640030288) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956871) (lf 878304193998700596) (lf 972868784883367974) (lf 9731956871)) (node (lf 3557187621) (lf 918833290499489820) (lf 3557187621) (lf 3557187621)) (node (lf 104575551798932480008470554) (lf 882810539452432392) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3260681) (lf 9002758780282980319240) (lf 3260681) (lf 3260681))) (node (node (lf 14429905047) (lf 1135024764781297750) (lf 7969903268128231079992) (lf 14429905047)) (node (lf 31339638497305) (lf 112162400288808) (lf 31339638497305) (lf 31339638497305)) (node (lf 1013431976714764448) (lf 972858889278578708) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3350935) (lf 765703198936973324) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 7600896307069098344464) (lf 8707854113463434182744) (lf 1826971)) (node (lf 12027736550504854511682) (lf 7084387492795500675124) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13577380161132323242064) (lf 1004418177570586674) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3342701) (lf 7969759133148945661972) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1105927) (lf 878307490923020316) (lf 9002839860469435924516) (lf 1105927)) (node (lf 1941669) (lf 1135009369000722456) (lf 1941669) (lf 1941669)) (node (lf 5973368901) (lf 8265069192104676802624) (lf 5973368901) (lf 5973368901)) (node (lf 1153060609606975708) (lf 1098993770618060882) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10035389081661512728584) (lf 963877534855512118) (lf 7969822195638356869162) (lf 10035389081661512728584)) (node (lf 101716973740197) (lf 8264979100320919928860) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029609626) (lf 81370235961356) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326229) (lf 828737103596027912) (lf 3326229) (lf 3326229))) (node (node (lf 3959660571) (lf 819734300642705424) (lf 9003002001051137835064) (lf 3959660571)) (node (lf 1126004372998078618) (lf 1008911876090232872) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 133056612024482) (lf 882810541331480612) (lf 133056612024482) (lf 133056612024482)) (node (lf 3227975) (lf 1098976173398310924) (lf 3227975) (lf 3227975))) (node (node (lf 6509830161) (lf 1135019265948090384) (lf 6509830161) (lf 6509830161)) (node (lf 1777801) (lf 1008918478797406260) (lf 1777801) (lf 1777801)) (node (lf 16846315699) (lf 945857083193573432) (lf 16846315699) (lf 16846315699)) (node (lf 3187075) (lf 828743700665794580) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541666230281) (lf 107214597963816) (lf 1062939679261327396) (lf 22541666230281)) (node (lf 1581231) (lf 1008919572671741976) (lf 1581231) (lf 1581231)) (node (lf 6241689621) (lf 1135020369486250062) (lf 6241689621) (lf 6241689621)) (node (lf 2056383) (lf 666607512983797768) (lf 2056383) (lf 2056383))) (node (node (lf 12013723795) (lf 112163071483968) (lf 9002839868166017318962) (lf 12013723795)) (node (lf 1499191) (lf 8043708243428550230044) (lf 1499191) (lf 1499191)) (node (lf 123709890977949) (lf 115461539381260) (lf 123709890977949) (lf 123709890977949)) (node (lf 3195173) (lf 8117477194329896861704) (lf 3195173) (lf 3195173))) (node (node (lf 8043618171440365453450) (lf 7600761199080276983824) (lf 9002956971651933814852) (lf 8043618171440365453450)) (node (lf 1564735) (lf 123152819290152) (lf 1564735) (lf 1564735)) (node (lf 15906726091) (lf 1098968476817285156) (lf 15906726091) (lf 15906726091)) (node (lf 3293521) (lf 115454224498700) (lf 3293521) (lf 3293521))) (node (node (lf 1400995) (lf 864776894657298456) (lf 1400995) (lf 1400995)) (node (lf 129206509461643) (lf 918836590779252790) (lf 129206509461643) (lf 129206509461643)) (node (lf 2023639) (lf 945863686705791044) (lf 2023639) (lf 2023639)) (node (lf 878300893047848976) (lf 8707754996888236507156) (lf 878300893047848976) (lf 878300893047848976))))) (node (node (node (node (lf 1138823) (lf 107214061027352) (lf 6272640672762163413028) (lf 1138823)) (node (lf 819750800901554310) (lf 864786790262095896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100949364644900102929432590) (lf 9298167919530025418806) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389615707) (lf 1098987168514957382) (lf 8389615707) (lf 8389615707))) (node (node (lf 9887580933094851559428) (lf 878301994572759086) (lf 828753596270444582) (lf 9887580933094851559428)) (node (lf 133602945163411) (lf 1008892084880736284) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510288983) (lf 1135030259722092640) (lf 6510288983) (lf 6510288983)) (node (lf 3162371) (lf 6789140484234552836104) (lf 3162371) (lf 3162371))) (node (node (lf 810733704834072708) (lf 13691543664) (lf 7453367412465659838520) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 819754091852234792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 882810540257738772) (lf 1827035) (lf 1827035)) (node (lf 3522863) (lf 882786895388639244) (lf 3522863) (lf 3522863))) (node (node (lf 221207) (lf 7600869285471334072336) (lf 990907372917112912) (lf 221207)) (node (lf 614467) (lf 8265069182209072152622) (lf 614467) (lf 614467)) (node (lf 7584211023) (lf 1004418177033715754) (lf 7584211023) (lf 7584211023)) (node (lf 3440993) (lf 6789149498030877360148) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 89620666974236) (lf 7231925407792333471780) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 837769590141796376) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63228026183699) (lf 8265123232001670463546) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727329366109) (lf 120952655151184) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892706443) (lf 963877534721294388) (lf 9002956955159259398182) (lf 13892706443)) (node (lf 64324987412517) (lf 8264952078723155656732) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733439179) (lf 74773166686216) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195149) (lf 7969759126551875895304) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346057) (lf 119859854573658) (lf 972878680488017976) (lf 48929945346057)) (node (lf 106115288719541) (lf 100063074762792) (lf 106115288719541) (lf 106115288719541)) (node (lf 843877) (lf 990873288258060308) (lf 843877) (lf 843877)) (node (lf 3473729) (lf 909818389160312844) (lf 3473729) (lf 3473729))) (node (node (lf 1564815) (lf 918839886764048400) (lf 1564815) (lf 1564815)) (node (lf 14430101703) (lf 837768494254080052) (lf 14430101703) (lf 14430101703)) (node (lf 7852679251) (lf 1098983324385181746) (lf 7852679251) (lf 7852679251)) (node (lf 3441009) (lf 6789203541226405904404) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9597689991) (lf 981874339434151964) (lf 7969876235535350530084) (lf 9597689991)) (node (lf 61026049810471) (lf 981890277923356696) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852499027) (lf 8265105220901695832128) (lf 7852499027) (lf 7852499027)) (node (lf 1056879) (lf 990910671653404760) (lf 1056879) (lf 1056879))) (node (node (lf 87970662170760) (lf 1135007172595253302) (lf 9002893906963499352106) (lf 87970662170760)) (node (lf 134702322573477) (lf 7600923335263932383260) (lf 134702322573477) (lf 134702322573477)) (node (lf 68725987057755) (lf 105014500835340) (lf 68725987057755) (lf 68725987057755)) (node (lf 3490073) (lf 8707691939896383438856) (lf 3490073) (lf 3490073))) (node (node (lf 3959644171) (lf 927820693310210064) (lf 9002902928456405270596) (lf 3959644171)) (node (lf 4362559517) (lf 117661435084840) (lf 4362559517) (lf 4362559517)) (node (lf 7852564549) (lf 909832139095752740) (lf 7852564549) (lf 7852564549)) (node (lf 3162443) (lf 972878680487821324) (lf 3162443) (lf 3162443))) (node (node (lf 15100813469) (lf 8265105194513416765456) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519692063694914) (lf 927840486801653812) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8389566565) (lf 1004421476508172344) (lf 8389566565) (lf 8389566565)) (node (lf 3416479) (lf 8707691946493453205524) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740061028098481635332) (lf 105564055535656) (lf 9002956954059747770404) (lf 9740061028098481635332)) (node (lf 12886327440) (lf 1008923970718318616) (lf 12886327440) (lf 12886327440)) (node (lf 1761367) (lf 1008926176989413466) (lf 1761367) (lf 1761367)) (node (lf 1958111) (lf 945830694041518088) (lf 1958111) (lf 1958111))) (node (node (lf 14161436819) (lf 963875884313002048) (lf 9002893911361545863218) (lf 14161436819)) (node (lf 30239992635415) (lf 8043744272225569259548) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103322218701) (lf 118753631862796) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326245) (lf 990866690986868744) (lf 3326245) (lf 3326245))) (node (node (lf 51129237020685) (lf 810727101253877776) (lf 9003002007648207601732) (lf 51129237020685)) (node (lf 516143) (lf 6862999539014284247086) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 801731999512805414) (lf 16846250187) (lf 16846250187)) (node (lf 3424597) (lf 134148203872268) (lf 3424597) (lf 3424597))) (node (node (lf 55528894308389) (lf 85769423388696) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634004080183119200394) (lf 9297996782744185028662) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577650871) (lf 972885278027612228) (lf 16577650871) (lf 16577650871)) (node (lf 864780748316999696) (lf 9002920916466635718676) (lf 864780748316999696) (lf 864780748316999696)))))) (node (node (node (node (node (lf 155653) (lf 1008895936393117712) (lf 1098959680724140052) (lf 155653)) (node (lf 88255274414891845003001860) (lf 102258474024984) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306960629963) (lf 9298023804341949300790) (lf 130306960629963) (lf 130306960629963)) (node (lf 2023609) (lf 1062972120760156228) (lf 2023609) (lf 2023609))) (node (node (lf 79174032212100) (lf 113262784528424) (lf 9003074047650059616292) (lf 79174032212100)) (node (lf 92484965266054652776169490) (lf 123152819290136) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103367511432038939215151126) (lf 8265123242996786741326) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8658067553) (lf 6272559592575707807752) (lf 8658067553) (lf 8658067553))) (node (node (lf 29139004497941) (lf 1008913531800387648) (lf 972875381953134642) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 9298140883638609985564) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008927827197264028) (lf 134153237331980) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3424553) (lf 8707809033486695284744) (lf 3424553) (lf 3424553))) (node (node (lf 121506840682645) (lf 927820693310341136) (lf 1098987168514834502) (lf 121506840682645)) (node (lf 1581121) (lf 6863008546213539004462) (lf 1581121) (lf 1581121)) (node (lf 68727060930661) (lf 945860936248999974) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293529) (lf 1098997064119549964) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1335435) (lf 107215269134360) (lf 747687703466000420) (lf 1335435)) (node (lf 22542605918217) (lf 95665028186136) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998050958) (lf 8265006138411358617658) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980599003) (lf 972888576562495562) (lf 16980599003) (lf 16980599003))) (node (node (lf 1171471) (lf 112161864310830) (lf 7748515307749944885286) (lf 1171471)) (node (lf 8929061900174174208146) (lf 6862972507520915324956) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101272279) (lf 122604673400840) (lf 15101272279) (lf 15101272279)) (node (lf 3285391) (lf 8117306057544056471560) (lf 3285391) (lf 3285391))) (node (node (lf 3691175955) (lf 1008919579315667022) (lf 8707746009480191049784) (lf 3691175955)) (node (lf 31339772813353) (lf 963869282075574312) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287299617) (lf 909808494965243924) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 747687700647411724) (lf 3424567) (lf 3424567))) (node (node (lf 1319063) (lf 9297969740255699828752) (lf 1062970465587003472) (lf 1319063)) (node (lf 1728707) (lf 7084369478396991160372) (lf 1728707) (lf 1728707)) (node (lf 16040943791) (lf 860288695843356722) (lf 16040943791) (lf 16040943791)) (node (lf 3162467) (lf 8117315071340380995604) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10000343173) (lf 810737553593761820) (lf 7231952429390097743908) (lf 10000343173)) (node (lf 12550758539) (lf 100063074762776) (lf 12550758539) (lf 12550758539)) (node (lf 133605361344659) (lf 927853686309896256) (lf 133605361344659) (lf 133605361344659)) (node (lf 139105067245789) (lf 134155384815696) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9346855575561) (lf 107214464221236) (lf 9003074048749571244070) (lf 9346855575561)) (node (lf 31339638464533) (lf 918834390011133980) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407855819) (lf 1004421473286946824) (lf 138003407855819) (lf 138003407855819)) (node (lf 3375377) (lf 801715505831755784) (lf 3375377) (lf 3375377))) (node (node (lf 84626873552489231146975240) (lf 1135030262339436640) (lf 8117513249515194957880) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 1008908577555300392) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 1099000914557960212) (lf 942187) (lf 942187)) (node (lf 3195205) (lf 882798990016725004) (lf 3195205) (lf 3195205))) (node (node (lf 2214830097) (lf 864770300809052176) (lf 2214830097) (lf 2214830097)) (node (lf 1630405) (lf 8043645206227906461748) (lf 1630405) (lf 1630405)) (node (lf 16577896691) (lf 1004410481391730744) (lf 16577896691) (lf 16577896691)) (node (lf 3178869) (lf 7969795161945964691476) (lf 3178869) (lf 3178869)))) (node (node (node (lf 13355835527) (lf 107212853608476) (lf 7969885242734605287460) (lf 13355835527)) (node (lf 11745452175) (lf 117661435084824) (lf 11745452175) (lf 11745452175)) (node (lf 6241853509) (lf 9298140903429819285568) (lf 6241853509) (lf 6241853509)) (node (lf 2105591) (lf 1098997064119607384) (lf 2105591) (lf 2105591))) (node (node (lf 3422773267) (lf 927843788759089210) (lf 990885382684540970) (lf 3422773267)) (node (lf 134702322458773) (lf 927853683893977116) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389402717) (lf 101161445556236) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 7969876220142187741192) (lf 3359007) (lf 3359007))) (node (node (lf 12550643867) (lf 1134986279256260624) (lf 972885277557784644) (lf 12550643867)) (node (lf 4362510365) (lf 113257214492712) (lf 4362510365) (lf 4362510365)) (node (lf 7315742795) (lf 1004418176631062564) (lf 7315742795) (lf 7315742795)) (node (lf 3359055) (lf 990899676335603724) (lf 3359055) (lf 3359055))) (node (node (lf 1335331) (lf 9298167898639304491024) (lf 1335331) (lf 1335331)) (node (lf 129206509478091) (lf 8265123228703135580212) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104664576181) (lf 1099000916973879352) (lf 139104664576181) (lf 139104664576181)) (node (lf 107212047581200) (lf 7748515297854340235284) (lf 107212047581200) (lf 107212047581200))))) (node (node (node (node (lf 155659) (lf 1134996725959720976) (lf 9002956945263654748180) (lf 155659)) (node (lf 1368103) (lf 117653515862040) (lf 1368103) (lf 1368103)) (node (lf 129756131049668) (lf 112162400763958) (lf 129756131049668) (lf 129756131049668)) (node (lf 2007225) (lf 108858027147334) (lf 2007225) (lf 2007225))) (node (node (lf 5033271307) (lf 123158389325864) (lf 765703201487142950) (lf 5033271307)) (node (lf 102816619602099) (lf 810733698323644444) (lf 102816619602099) (lf 102816619602099)) (node (lf 118211661586583) (lf 8265123247394833252438) (lf 118211661586583) (lf 118211661586583)) (node (lf 8657838145) (lf 666607517010395144) (lf 8657838145) (lf 8657838145))) (node (node (lf 83417800140907063963435012) (lf 1135014321366990912) (lf 9002956961756329164850) (lf 83417800140907063963435012)) (node (lf 101717107859607) (lf 810743593928343592) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232406172) (lf 860278798225293332) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3244331) (lf 9002983960264349253640) (lf 3244331) (lf 3244331))) (node (node (lf 120957017759898) (lf 6641611572038928285712) (lf 990902974870585418) (lf 120957017759898)) (node (lf 12953526433) (lf 8265006131814288850990) (lf 12953526433) (lf 12953526433)) (node (lf 1639378441600868452) (lf 1098983323579875366) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3473755) (lf 6789140490831622602772) (lf 3473755) (lf 3473755)))) (node (node (node (lf 7158066364012550996100) (lf 117660831105048) (lf 9002758795676143108132) (lf 7158066364012550996100)) (node (lf 1333096278779019272) (lf 112162266054680) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 53331750412305) (lf 112162669199418) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846250203) (lf 1098989367538212938) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301739535) (lf 1135002774548742190) (lf 9002893904764476096550) (lf 5301739535)) (node (lf 31339638579237) (lf 6715425576528734748700) (lf 31339638579237) (lf 31339638579237)) (node (lf 1794139) (lf 747672311309844488) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 747672310303211528) (lf 3178761) (lf 3178761))) (node (node (lf 14429642899) (lf 1008923975214694486) (lf 8117459206319666413624) (lf 14429642899)) (node (lf 31339772715033) (lf 1135006070465789992) (lf 31339772715033) (lf 31339772715033)) (node (lf 106390194929471084095471648) (lf 945860935041040404) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326265) (lf 972867685371379724) (lf 3326265) (lf 3326265))) (node (node (lf 1269911) (lf 8264961079325340647440) (lf 8707836095766389784658) (lf 1269911)) (node (lf 112163408068740) (lf 8264961099116549947444) (lf 112163408068740) (lf 112163408068740)) (node (lf 70926084186193) (lf 1004410480989077554) (lf 70926084186193) (lf 70926084186193)) (node (lf 3244397) (lf 7231889370199221420052) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221666949) (lf 878301993364799516) (lf 7748461263454904713252) (lf 13221666949)) (node (lf 1400997) (lf 963872580610506776) (lf 1400997) (lf 1400997)) (node (lf 1089990970752647314) (lf 1135019269169315904) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 139104664527069) (lf 990907373118521426) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 44531361882121) (lf 878304194132918326) (lf 7231952432688632627242) (lf 44531361882121)) (node (lf 7852171301) (lf 7084387479601361141788) (lf 7852171301) (lf 7852171301)) (node (lf 9224371956933029675210) (lf 1098953083654496264) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522833) (lf 7231952413996934955016) (lf 3522833) (lf 3522833))) (node (node (lf 84628054252200188107210760) (lf 702640708586242064) (lf 8707836081472738623544) (lf 84628054252200188107210760)) (node (lf 138001260109995) (lf 927847081589604392) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 1004400584444756004) (lf 1925283) (lf 1925283)) (node (lf 3342661) (lf 882803388063301644) (lf 3342661) (lf 3342661))) (node (node (lf 4362346521) (lf 981896878617214992) (lf 4362346521) (lf 4362346521)) (node (lf 1777861) (lf 927853685504589876) (lf 1777861) (lf 1777861)) (node (lf 16577880275) (lf 1004413779926663224) (lf 16577880275) (lf 16577880275)) (node (lf 3342709) (lf 7231952420594004721684) (lf 3342709) (lf 3342709)))) (node (node (node (lf 7305658333200028598407) (lf 107214061027368) (lf 945846087204864036) (lf 7305658333200028598407)) (node (lf 16040452239) (lf 138552156323864) (lf 16040452239) (lf 16040452239)) (node (lf 5973254165) (lf 981897982155374670) (lf 5973254165) (lf 5973254165)) (node (lf 2056439) (lf 1099000919389798492) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 1135009371618508858) (lf 9002983978956046925866) (lf 10403094675)) (node (lf 9002839869819446395028) (lf 112160655933468) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12839492374438441861148) (lf 122608700391436) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3490079) (lf 9002902895471056437256) (lf 3490079) (lf 3490079))) (node (node (lf 12550627467) (lf 6862891436130552741904) (lf 7969939303522319876164) (lf 12550627467)) (node (lf 1423172670513905692) (lf 1008926169741606952) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 7181262891) (lf 1062954526426628132) (lf 7181262891) (lf 7181262891)) (node (lf 3178833) (lf 1098987168514752524) (lf 3178833) (lf 3178833))) (node (node (lf 417827) (lf 810733698323546136) (lf 417827) (lf 417827)) (node (lf 129206375243915) (lf 9298167918430513791028) (lf 129206375243915) (lf 129206375243915)) (node (lf 7986798647) (lf 909834889686761540) (lf 7986798647) (lf 7986798647)) (node (lf 107212047712272) (lf 9002893894868871446548) (lf 107212047712272) (lf 107212047712272))))) (node (node (node (node (lf 1204357) (lf 10939072536) (lf 8707854076080038838292) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 810743593928343576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 963870383332311094) (lf 1695823) (lf 1695823)) (node (lf 1777849) (lf 1004421477447696454) (lf 1777849) (lf 1777849))) (node (node (lf 13624369291) (lf 138551552344104) (lf 801731998506172454) (lf 13624369291)) (node (lf 133603213615283) (lf 112160655343644) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002144061472918) (lf 1008926170815397978) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105569) (lf 8707529810309797806088) (lf 2105569) (lf 2105569))) (node (node (lf 85771907383428) (lf 119860459233370) (lf 9003001997752602951730) (lf 85771907383428)) (node (lf 135801968320663) (lf 927837185984806952) (lf 135801968320663) (lf 135801968320663)) (node (lf 778327) (lf 860288693830090772) (lf 778327) (lf 778327)) (node (lf 3440943) (lf 765693303332175884) (lf 3440943) (lf 3440943))) (node (node (lf 270359) (lf 6862999522521609830416) (lf 8117540281008563880010) (lf 270359)) (node (lf 1597507) (lf 1008918478394753070) (lf 1597507) (lf 1597507)) (node (lf 16980484301) (lf 882810541734133802) (lf 16980484301) (lf 16980484301)) (node (lf 3318163) (lf 7969732111551181389844) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 10939662360) (lf 7969759141945038684196) (lf 2483101701)) (node (lf 58827831894059) (lf 1008905279020367896) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 9298086856935755857978) (lf 1728595) (lf 1728595)) (node (lf 2072701) (lf 118760074313808) (lf 2072701) (lf 2072701))) (node (node (lf 11745239183) (lf 864790095440904244) (lf 990883183661285414) (lf 11745239183)) (node (lf 3557187605) (lf 7600869292068403839004) (lf 3557187605) (lf 3557187605)) (node (lf 104576584825608357357961242) (lf 882780300131205128) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293449) (lf 6789167505832317108232) (lf 3293449) (lf 3293449))) (node (node (lf 963870385950048390) (lf 1008926174237950042) (lf 8117477220718175928376) (lf 963870385950048390)) (node (lf 35737953443865) (lf 927841584031383592) (lf 35737953443865) (lf 35737953443865)) (node (lf 9445746397716005191840) (lf 972882532805312532) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375425) (lf 801731996492808204) (lf 3375425) (lf 3375425))) (node (node (lf 1237135) (lf 8264979093723850162192) (lf 9003002018643323879512) (lf 1237135)) (node (lf 12027664488512300269574) (lf 918836590645035060) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1657395039200723024) (lf 972882534818578482) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3285391) (lf 8117333085738890510356) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 112161126055964) (lf 7453367401470543560740) (lf 2617319431)) (node (lf 15839084708) (lf 112163071459352) (lf 15839084708) (lf 15839084708)) (node (lf 7852466259) (lf 927847083871420480) (lf 7852466259) (lf 7852466259)) (node (lf 1153060609606910172) (lf 1098993765584724050) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10035389081661512712200) (lf 1008913531129298998) (lf 8117396148228301717546) (lf 10035389081661512712200)) (node (lf 101716973740181) (lf 837755300114546716) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956382669815962) (lf 122605478772748) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375385) (lf 7748461248061741924360) (lf 3375385) (lf 3375385))) (node (node (lf 6107144219) (lf 837748699420622864) (lf 9003074058645175894072) (lf 6107144219)) (node (lf 1126004372998013082) (lf 105560632983592) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852630117) (lf 1004410480049553444) (lf 7852630117) (lf 7852630117)) (node (lf 3260743) (lf 882806686598234124) (lf 3260743) (lf 3260743))) (node (node (lf 6510092321) (lf 7896134284241535614992) (lf 6510092321) (lf 6510092321)) (node (lf 118760544960648) (lf 112162266546228) (lf 118760544960648) (lf 118760544960648)) (node (lf 16309182643) (lf 1004418177973239864) (lf 16309182643) (lf 16309182643)) (node (lf 3219847) (lf 7748461254658811691028) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79790579942186610048679940) (lf 102265520603176) (lf 1098968476817162276) (lf 79790579942186610048679940)) (node (lf 1433745) (lf 113257214492696) (lf 1433745) (lf 1433745)) (node (lf 7852498965) (lf 981902380201885782) (lf 7852498965) (lf 7852498965)) (node (lf 2023663) (lf 828737101985054728) (lf 2023663) (lf 2023663))) (node (node (lf 14161207443) (lf 112163273834560) (lf 882803388868755506) (lf 14161207443)) (node (lf 31339772796967) (lf 8265069172313467502620) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103053766861) (lf 115455096930316) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227941) (lf 9002920909869565952008) (lf 3227941) (lf 3227941))) (node (node (lf 1286173) (lf 8264843985735028801552) (lf 8117540277710028996676) (lf 1286173)) (node (lf 532543) (lf 1135030259721961512) (lf 532543) (lf 532543)) (node (lf 15906726059) (lf 1099000915631702052) (lf 15906726059) (lf 15906726059)) (node (lf 3342673) (lf 118753162035212) (lf 3342673) (lf 3342673))) (node (node (lf 1466531) (lf 112160655245336) (lf 1466531) (lf 1466531)) (node (lf 129207314768011) (lf 7600896327959819272246) (lf 129207314768011) (lf 129207314768011)) (node (lf 2023607) (lf 945863680263340100) (lf 2023607) (lf 2023607)) (node (lf 819744752043212816) (lf 9002902902068126203924) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 1204359) (lf 98966985670680) (lf 6567788577942053109796) (lf 1204359)) (node (lf 100067236438178) (lf 112161863352344) (lf 100067236438178) (lf 100067236438178)) (node (lf 131405532717255) (lf 1135007169977909302) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389615675) (lf 1099000917913403462) (lf 8389615675) (lf 8389615675))) (node (node (lf 1206973497100812292) (lf 837765199141748782) (lf 7969822193439333613606) (lf 1206973497100812292)) (node (lf 133603213598867) (lf 85769423487004) (lf 133603213598867) (lf 133603213598867)) (node (lf 5973401625) (lf 105013293342740) (lf 5973401625) (lf 5973401625)) (node (lf 3187075) (lf 7231862342004387381256) (lf 3187075) (lf 3187075))) (node (node (lf 98966516703364) (lf 13691805808) (lf 882806687403638840) (lf 98966516703364)) (node (lf 9076653869361651826838) (lf 837768490630152232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 882786897200971796) (lf 1827031) (lf 1827031)) (node (lf 3162419) (lf 81369229328396) (lf 3162419) (lf 3162419))) (node (node (lf 221199) (lf 7896017190651223769104) (lf 1098993765584617552) (lf 221199)) (node (lf 680003) (lf 8265105211006091182126) (lf 680003) (lf 680003)) (node (lf 7584210991) (lf 972882534281707562) (lf 7584210991) (lf 7584210991)) (node (lf 3473761) (lf 7231871355800711905300) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630618117) (lf 107212853018652) (lf 801730898994544676) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 864791188308672536) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020456222074355730) (lf 9298140900131284402234) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389566573) (lf 122610311200848) (lf 8389566573) (lf 8389566573))) (node (node (lf 11745222791) (lf 981891933230809140) (lf 8117540261217354580006) (lf 11745222791)) (node (lf 64324987412501) (lf 810733702350274588) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139091) (lf 122604673957896) (lf 138003542139091) (lf 138003542139091)) (node (lf 3244301) (lf 8117333079141820743688) (lf 3244301) (lf 3244301))) (node (node (lf 31337759285257) (lf 1135026963804553306) (lf 990893079265935416) (lf 31337759285257)) (node (lf 12416639157) (lf 1135007169977434152) (lf 12416639157) (lf 12416639157)) (node (lf 876645) (lf 1004423673115541524) (lf 876645) (lf 876645)) (node (lf 3506497) (lf 91264834125836) (lf 3506497) (lf 3506497))) (node (node (lf 1826959) (lf 7600923328666862616592) (lf 1826959) (lf 1826959)) (node (lf 13893165191) (lf 9297996781644673400884) (lf 13893165191) (lf 13893165191)) (node (lf 7852679219) (lf 1098976173398679602) (lf 7852679219) (lf 7852679219)) (node (lf 3457393) (lf 7231925398996240449556) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10134560903) (lf 981891931620196380) (lf 8117450188125295378468) (lf 10134560903)) (node (lf 11142328850567594852390) (lf 1008911876090232856) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6241804309) (lf 963875880890449984) (lf 6241804309) (lf 6241804309)) (node (lf 1007735) (lf 1004423677678944344) (lf 1007735) (lf 1007735))) (node (node (lf 1204243) (lf 1135014320695902262) (lf 891806190077001770) (lf 1204243)) (node (lf 134702322573461) (lf 8043645193033766928412) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332555816989) (lf 105014769303564) (lf 53332555816989) (lf 53332555816989)) (node (lf 3522841) (lf 9002839845076273135624) (lf 3522841) (lf 3522841))) (node (node (lf 6107127819) (lf 963849490866044944) (lf 909834882237677636) (lf 6107127819)) (node (lf 8389140539) (lf 123158993305640) (lf 8389140539) (lf 8389140539)) (node (lf 7852564517) (lf 1004413778584485924) (lf 7852564517) (lf 7852564517)) (node (lf 3195211) (lf 990893079265738764) (lf 3195211) (lf 3195211))) (node (node (lf 12953329809) (lf 963849492611383312) (lf 12953329809) (lf 12953329809)) (node (lf 12175256455500754599946) (lf 9298086853637220974644) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8389566517) (lf 1062954527768805432) (lf 8389566517) (lf 8389566517)) (node (lf 3383707) (lf 9002839851673342902292) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740061028098951421958) (lf 105557613084712) (lf 8117540260117842952228) (lf 9740061028098951421958)) (node (lf 1466419) (lf 117655261069336) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 123158993436768) (lf 48934106587207) (lf 48934106587207)) (node (lf 1958079) (lf 972852292208394248) (lf 1958079) (lf 1958079))) (node (node (lf 7748434236364146507923) (lf 963877535526600768) (lf 891810588123512882) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 8265105201110486532124) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709890863261) (lf 122610042732556) (lf 123709890863261) (lf 123709890863261)) (node (lf 3162407) (lf 1062924286098538504) (lf 3162407) (lf 3162407))) (node (node (lf 6241361941) (lf 819734300642836496) (lf 9003074065242245660740) (lf 6241361941)) (node (lf 1581247) (lf 918833291707449390) (lf 1581247) (lf 1581247)) (node (lf 16846250155) (lf 860288695038050342) (lf 16846250155) (lf 16846250155)) (node (lf 3359063) (lf 972892974139195404) (lf 3359063) (lf 3359063))) (node (node (lf 55528088969221) (lf 1134992876326060056) (lf 55528088969221) (lf 55528088969221)) (node (lf 8634058123378647646346) (lf 918839889314185270) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023669) (lf 1004421477313478724) (lf 2023669) (lf 2023669)) (node (lf 878307490117713936) (lf 945837291111841812) (lf 878307490117713936) (lf 878307490117713936)))))) (node (node (node (node (node (lf 286725) (lf 1008913528579162128) (lf 7969939277134040809492) (lf 286725)) (node (lf 10773348927598900822020) (lf 105557411561496) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306960629957) (lf 927853685638807606) (lf 130306960629957) (lf 130306960629957)) (node (lf 2105589) (lf 1098986074036666436) (lf 2105589) (lf 2105589))) (node (node (lf 1138699) (lf 117660831105064) (lf 6567806593440074252326) (lf 1138699)) (node (lf 92487031319406406334308386) (lf 1135030259721961496) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 103367511432038939215052822) (lf 9298140911126400680014) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8658067521) (lf 6567707497755597504520) (lf 8658067521) (lf 8658067521))) (node (node (lf 1946361877) (lf 105564055928896) (lf 990889780731052082) (lf 1946361877)) (node (lf 101717107957927) (lf 1008892085954936860) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520860) (lf 134148203995148) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3457321) (lf 9002956938666584981512) (lf 3457321) (lf 3457321))) (node (node (lf 87971467575444) (lf 1008885487810969616) (lf 8117540278809540624454) (lf 87971467575444)) (node (lf 4362543137) (lf 7084387489496965791790) (lf 4362543137) (lf 4362543137)) (node (lf 1639371844329750628) (lf 1004421475300212774) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359067) (lf 1099008059235991564) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597579) (lf 13691543576) (lf 7748380198661611896868) (lf 1597579)) (node (lf 31338833174537) (lf 819754091852234776) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998018190) (lf 864793390553235514) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980598971) (lf 1004421477716131914) (lf 16980598971) (lf 16980598971))) (node (node (lf 1140973579) (lf 112163273687086) (lf 7969876236634862157862) (lf 1140973579)) (node (lf 8929061901273685835922) (lf 7084333436405832597532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101272279) (lf 666607518017028104) (lf 15101272279) (lf 15101272279)) (node (lf 3293443) (lf 9002749773083725561864) (lf 3293443) (lf 3293443))) (node (node (lf 3691175943) (lf 113260637323342) (lf 9002893914660080746552) (lf 3691175943)) (node (lf 31339772813337) (lf 981883680853491752) (lf 31339772813337) (lf 31339772813337)) (node (lf 106390194929471084095537232) (lf 1004413777510744084) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3473719) (lf 828752495148040204) (lf 3473719) (lf 3473719))) (node (node (lf 1319055) (lf 6863008529720864587792) (lf 1098999263142838352) (lf 1319055)) (node (lf 1613893) (lf 918834391621746740) (lf 1613893) (lf 1613893)) (node (lf 16040714415) (lf 1004403883919212594) (lf 16040714415) (lf 16040714415)) (node (lf 3309923) (lf 9002758786880050085908) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11074084997) (lf 810733699330375708) (lf 7305739405685070168100) (lf 11074084997)) (node (lf 15772115115) (lf 1135007169977434136) (lf 15772115115) (lf 15772115115)) (node (lf 1089990970954113218) (lf 963882483328925760) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139105067180253) (lf 972892981051457618) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 44531361898509) (lf 1135006073083625524) (lf 7231925411090868355114) (lf 44531361898509)) (node (lf 64325255864357) (lf 8264961085922410414108) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410684874907) (lf 990866691188293640) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440913) (lf 7969795155348894924808) (lf 3440913) (lf 3440913))) (node (node (lf 84628054144109948558278664) (lf 1135030264486920288) (lf 8707809059874974351416) (lf 84628054144109948558278664)) (node (lf 3959840811) (lf 102262098051112) (lf 3959840811) (lf 3959840811)) (node (lf 106994141370981130044981282) (lf 860278799299035172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227973) (lf 93463857414156) (lf 3227973) (lf 3227973))) (node (node (lf 4362346525) (lf 9298023783451228373008) (lf 4362346525) (lf 4362346525)) (node (lf 1777863) (lf 8265006135112823734324) (lf 1777863) (lf 1777863)) (node (lf 16846332147) (lf 891817741928415288) (lf 16846332147) (lf 16846332147)) (node (lf 3228021) (lf 8117369114535909539860) (lf 3228021) (lf 3228021)))) (node (node (node (lf 11208417415) (lf 1134996726765027356) (lf 909817290051633188) (lf 11208417415)) (node (lf 16040452267) (lf 119860458373144) (lf 16040452267) (lf 16040452267)) (node (lf 7852499033) (lf 1008911877164236864) (lf 7852499033) (lf 7852499033)) (node (lf 2105583) (lf 1099000919121363032) (lf 2105583) (lf 2105583))) (node (node (lf 5570256915) (lf 981886984287633466) (lf 1062942977796210730) (lf 5570256915)) (node (lf 828761849185206420) (lf 963882480913006620) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510321693) (lf 122607894986764) (lf 6510321693) (lf 6510321693)) (node (lf 3408159) (lf 8117450172732132589576) (lf 3408159) (lf 3408159))) (node (node (lf 14698127515) (lf 702640709391581200) (lf 990899676335702084) (lf 14698127515)) (node (lf 8389140533) (lf 1135020364117164072) (lf 8389140533) (lf 8389140533)) (node (lf 7315742763) (lf 972882533879054372) (lf 7315742763) (lf 7315742763)) (node (lf 3457359) (lf 1062957271447273484) (lf 3457359) (lf 3457359))) (node (node (lf 303139) (lf 1134986279256981520) (lf 303139) (lf 303139)) (node (lf 113813212455051) (lf 981883682330198068) (lf 113813212455051) (lf 113813212455051)) (node (lf 16980549813) (lf 891820491177246788) (lf 16980549813) (lf 16980549813)) (node (lf 734172510832263184) (lf 7969876226739257507860) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620666875928) (lf 8117540251321749930004) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 123151745089560) (lf 30239724216359) (lf 30239724216359)) (node (lf 129757137707210) (lf 8265069186607118663734) (lf 129757137707210) (lf 129757137707210)) (node (lf 16443449529) (lf 122608834707526) (lf 16443449529) (lf 16443449529))) (node (node (lf 5033517067) (lf 10939662376) (lf 8117333095634495160358) (lf 5033517067)) (node (lf 100617462112403) (lf 819740897712603164) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061571270) (lf 9298140915524447191126) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105597) (lf 7748299118475156291592) (lf 2105597) (lf 2105597))) (node (node (lf 99516339626131) (lf 113263389204558) (lf 8117540267814424346674) (lf 99516339626131)) (node (lf 135802102669479) (lf 837765192095219752) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 1004393986301149204) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 9003001974662858768392) (lf 3260715) (lf 3260715))) (node (node (lf 120956816408724) (lf 7084333429808762830864) (lf 1062960569982255178) (lf 120956816408724)) (node (lf 17248559289) (lf 864786793483468846) (lf 17248559289) (lf 17248559289)) (node (lf 139104127639757) (lf 1099000915765919782) (lf 139104127639757) (lf 139104127639757)) (node (lf 3490139) (lf 7231862348601457147924) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1089541) (lf 119857706909720) (lf 6789167521225479897124) (lf 1089541)) (node (lf 1333096278779002888) (lf 927840484519739416) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 62127843434513) (lf 1135019268766662714) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846250171) (lf 1099000918181838922) (lf 16846250171) (lf 16846250171))) (node (node (lf 5301985295) (lf 819754099167117364) (lf 891803991053746214) (lf 5301985295)) (node (lf 31339638579221) (lf 6862999529118679597084) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398278219) (lf 1004400582565707784) (lf 51133398278219) (lf 51133398278219)) (node (lf 3211529) (lf 7969741112153366380552) (lf 3211529) (lf 3211529))) (node (node (lf 12282159239) (lf 1008923977362178134) (lf 9002902921859335503928) (lf 12282159239)) (node (lf 35737953542185) (lf 837769590141796392) (lf 35737953542185) (lf 35737953542185)) (node (lf 106390194929471083827036192) (lf 945837291984273428) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3178813) (lf 990882084149297164) (lf 3178813) (lf 3178813))) (node (node (lf 1269903) (lf 7084387473004291375120) (lf 9002984000946279481426) (lf 1269903)) (node (lf 1630279) (lf 819754095744565300) (lf 1630279) (lf 1630279)) (node (lf 1657395039200723052) (lf 1004411580500721714) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3260781) (lf 7453250299084138692628) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13221798021) (lf 837759151358033948) (lf 7969822192339821985828) (lf 13221798021)) (node (lf 1941675) (lf 1008908577555300376) (lf 1941675) (lf 1941675)) (node (lf 8929206034056095482002) (lf 7896134310629814681664) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445872513900345131228) (lf 1004423677276291154) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10035389073414974177288) (lf 864791194952532022) (lf 828755795293700138) (lf 10035389073414974177288)) (node (lf 7852171285) (lf 918836589034422300) (lf 7852171285) (lf 7852171285)) (node (lf 8191345281055680184474) (lf 1099000913752653832) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3277077) (lf 7305739390291907379208) (lf 3277077) (lf 3277077))) (node (node (lf 84628054252200188107194376) (lf 79167521751056) (lf 9002983986652628320312) (lf 84628054252200188107194376)) (node (lf 855786745484361882) (lf 963875879145439272) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990851) (lf 860288694903832612) (lf 1990851) (lf 1990851)) (node (lf 3162439) (lf 97861903990796) (lf 3162439) (lf 3162439))) (node (node (lf 6509830169) (lf 1008918476381487120) (lf 6509830169) (lf 6509830169)) (node (lf 14564237449) (lf 963882482523619380) (lf 14564237449) (lf 14564237449)) (node (lf 16577880243) (lf 105015709139000) (lf 16577880243) (lf 16577880243)) (node (lf 3252619) (lf 7305739396888977145876) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 98966985670696) (lf 972867685371740196) (lf 1122313)) (node (lf 131403384971431) (lf 963883575726948376) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852466197) (lf 1008919579919646798) (lf 7852466197) (lf 7852466197)) (node (lf 2056431) (lf 1099008059235991647) (lf 2056431) (lf 2056431))) (node (node (lf 12013707411) (lf 112163071459363) (lf 828760193340211250) (lf 12013707411)) (node (lf 1098977826827436180) (lf 1135019266753396764) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709890977997) (lf 111063492804620) (lf 123709890977997) (lf 123709890977997)) (node (lf 3522847) (lf 909801896888844296) (lf 3522847) (lf 3522847))) (node (node (lf 14698111115) (lf 7084252365015470014480) (lf 8117513256112264724548) (lf 14698111115)) (node (lf 1423205656265441332) (lf 119854284357672) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 16040960235) (lf 1062972118612672548) (lf 16040960235) (lf 16040960235)) (node (lf 3211601) (lf 111056043720716) (lf 3211601) (lf 3211601))) (node (node (lf 1351843) (lf 819740897712504856) (lf 1351843) (lf 1351843)) (node (lf 129207314800843) (lf 1135006070466281524) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986667575) (lf 107758515519556) (lf 7986667575) (lf 7986667575)) (node (lf 783715955024183312) (lf 891794095449096212) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 1335429) (lf 13086556184) (lf 9003001981259928535060) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 819750793317302296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523139655) (lf 8265123229802647207990) (lf 44535523139655) (lf 44535523139655)) (node (lf 1153056760913395896) (lf 990900776048754758) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 13624500363) (lf 810743601377476654) (lf 9002812839971183280166) (lf 13624500363)) (node (lf 133602810945683) (lf 927827290380107804) (lf 133602810945683) (lf 133602810945683)) (node (lf 9076798001593970114710) (lf 9298167939321234718810) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105537) (lf 9002677715489687502856) (lf 2105537) (lf 2105537))) (node (node (lf 98966516703378) (lf 123158993854560) (lf 9003074055346641010738) (lf 98966516703378)) (node (lf 7010591510958326464662) (lf 95665028186152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 828743701672427540) (lf 778319) (lf 778319)) (node (lf 3457327) (lf 801722100888010764) (lf 3457327) (lf 3457327))) (node (node (lf 270351) (lf 7084360451406527102992) (lf 9002983996548232970314) (lf 270351)) (node (lf 565315) (lf 112161863893038) (lf 565315) (lf 565315)) (node (lf 138554371817676) (lf 1004410480452206634) (lf 138554371817676) (lf 138554371817676)) (node (lf 3375457) (lf 8117306064141126238228) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630585349) (lf 13087146008) (lf 9002776810074652622884) (lf 4630585349)) (node (lf 10994520702000933650442) (lf 98963563118616) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6107619411) (lf 8265105217603160948794) (lf 6107619411) (lf 6107619411)) (node (lf 68727732084845) (lf 118753631862864) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13892722831) (lf 112162266964020) (lf 1062940778772955174) (lf 13892722831)) (node (lf 7852171315) (lf 7896017197248293535772) (lf 7852171315) (lf 7852171315)) (node (lf 104576584825608357357895706) (lf 1004410478170505224) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326217) (lf 7231889363602151653384) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 1008926176385433690) (lf 9002920936257845018680) (lf 13745439023113)) (node (lf 11511056563710617616424) (lf 963870381587218472) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1153045214564941984) (lf 972858889748545556) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408193) (lf 828753594659684364) (lf 3408193) (lf 3408193))) (node (node (lf 1564823) (lf 837748703044780048) (lf 9003074076237361938520) (lf 1564823)) (node (lf 12027736546106338197510) (lf 7896044232040197341236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1657395039200706640) (lf 1004421476105519154) (lf 1657395039200706640) (lf 1657395039200706640)) (node (lf 3375473) (lf 8707628896098669903892) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4764803079) (lf 112163273539612) (lf 882795692287361060) (lf 4764803079)) (node (lf 1433647) (lf 927847081589604376) (lf 1433647) (lf 1433647)) (node (lf 5973368853) (lf 9298086860234290741312) (lf 5973368853) (lf 5973368853)) (node (lf 1139548161054703836) (lf 1099000918718709842) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 9731956873) (lf 100066497790006) (lf 882798990822244394) (lf 9731956873)) (node (lf 134702591025331) (lf 9297996768450533867548) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810525) (lf 105014366601228) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 7969822176946659196936) (lf 3424537) (lf 3424537))) (node (node (lf 3959644179) (lf 864770297587499024) (lf 7969885260326791331908) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 1135012667535654952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 891817740586237988) (lf 7315693637) (lf 7315693637)) (node (lf 3293511) (lf 101160438923276) (lf 3293511) (lf 3293511))) (node (node (lf 10805813393) (lf 8265069165716397735952) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 1135019268364009524) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 972882535221231672) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3375485) (lf 7969822183543728963604) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9739988966106397196292) (lf 107214866432040) (lf 7969939285930133831716) (lf 9739988966106397196292)) (node (lf 12953444497) (lf 1135020364117164056) (lf 12953444497) (lf 12953444497)) (node (lf 7852302357) (lf 1008923977966157910) (lf 7852302357) (lf 7852302357)) (node (lf 2023647) (lf 882780298318807048) (lf 2023647) (lf 2023647))) (node (node (lf 12013756563) (lf 927847087293972544) (lf 7969876243231931924530) (lf 12013756563)) (node (lf 31339772698647) (lf 927827292662120476) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733389981) (lf 122609640030220) (lf 121510733389981) (lf 121510733389981)) (node (lf 3260709) (lf 945830694042075144) (lf 3260709) (lf 3260709))) (node (node (lf 2214830093) (lf 702640714223419408) (lf 8707836088069808390212) (lf 2214830093)) (node (lf 516155) (lf 138546787516456) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 860280998456541222) (lf 16040943819) (lf 16040943819)) (node (lf 3162451) (lf 120952453726220) (lf 3162451) (lf 3162451))) (node (node (lf 1351717) (lf 981870486713761816) (lf 1351717) (lf 1351717)) (node (lf 8634058124478226456770) (lf 8264979114614571089974) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880279) (lf 1004418178778546244) (lf 16577880279) (lf 16577880279)) (node (lf 878301992559493136) (lf 7969903248337021779988) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 1335431) (lf 107214463729688) (lf 6789149506826970382372) (lf 1335431)) (node (lf 95668720124038) (lf 927837185984806936) (lf 95668720124038) (lf 95668720124038)) (node (lf 131405532684431) (lf 918839889582620730) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255135803) (lf 111057050402890) (lf 8255135803) (lf 8255135803))) (node (node (lf 1206980094371930122) (lf 878304193596047406) (lf 8117396146029278461990) (lf 1206980094371930122)) (node (lf 6863008549520194945170) (lf 1134992876326158364) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348761) (lf 107764958093380) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195139) (lf 738665111048454152) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 138552156643452) (lf 7748515317645549535288) (lf 1237015)) (node (lf 9076653868811560468630) (lf 864790088797028392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 1004410478975811604) (lf 1827023) (lf 1827023)) (node (lf 3227955) (lf 972858889278226444) (lf 3227955) (lf 3227955))) (node (node (lf 188431) (lf 8043591143241168617488) (lf 990910671452045392) (lf 188431)) (node (lf 1614019) (lf 8265123225404600696878) (lf 1614019) (lf 1614019)) (node (lf 7449960495) (lf 1004423674591936554) (lf 7449960495) (lf 7449960495)) (node (lf 3490145) (lf 747678907372978196) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483200005) (lf 783715955829489692) (lf 7969795170742057713700) (lf 2483200005)) (node (lf 12550791339) (lf 112162400288792) (lf 12550791339) (lf 12550791339)) (node (lf 133605361377491) (lf 1008908578629353530) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566557) (lf 129749620490303) (lf 8389566557) (lf 8389566557))) (node (node (lf 13892706439) (lf 1008905283517022260) (lf 8707836071577133973542) (lf 13892706439)) (node (lf 3825639461) (lf 9297969746852769595420) (lf 3825639461) (lf 3825639461)) (node (lf 121510733439131) (lf 945830694914506760) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260685) (lf 9002776794681489833992) (lf 3260685) (lf 3260685))) (node (node (lf 48929945329673) (lf 1135026965952036954) (lf 1062950674377605176) (lf 48929945329673)) (node (lf 12953526455) (lf 864793387331960872) (lf 12953526455) (lf 12953526455)) (node (lf 942181) (lf 1062972117538930708) (lf 942181) (lf 942181)) (node (lf 3522881) (lf 972868784883023884) (lf 3522881) (lf 3522881))) (node (node (lf 8191210140627507527822) (lf 7896071233846752313360) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14430036103) (lf 918839889179967540) (lf 14430036103) (lf 14430036103)) (node (lf 7986896947) (lf 1099000916571226162) (lf 7986896947) (lf 7986896947)) (node (lf 3482023) (lf 7453286327881157722132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 1008895937198424092) (lf 8707745998485074772004) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 105560632983576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7852417093) (lf 9298122889031309770816) (lf 7852417093) (lf 7852417093)) (node (lf 974959) (lf 1062968272133914712) (lf 974959) (lf 974959))) (node (node (lf 3422724115) (lf 864793393975787578) (lf 909820588586516522) (lf 3422724115)) (node (lf 101716973625493) (lf 8265006121918684200988) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389369947) (lf 105015306240012) (lf 8389369947) (lf 8389369947)) (node (lf 3375389) (lf 7453367386077380771848) (lf 3375389) (lf 3375389))) (node (node (lf 6107389979) (lf 981863889643962384) (lf 7969903274725300846660) (lf 6107389979)) (node (lf 3959857181) (lf 13691125800) (lf 3959857181) (lf 3959857181)) (node (lf 6778560549) (lf 105014366961700) (lf 6778560549) (lf 6778560549)) (node (lf 3244363) (lf 1098979471933243404) (lf 3244363) (lf 3244363))) (node (node (lf 15100813457) (lf 9298122862643030704144) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 8265105214304626065460) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13724936101522781798452) (lf 1062972119954849848) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3408255) (lf 7305793440084505690132) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9740061028098951421956) (lf 107215269134376) (lf 8707836070477622345764) (lf 9740061028098951421956)) (node (lf 32439284441139) (lf 1135024762163740696) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426780905495) (lf 1135030265090900064) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445859000902036996286) (lf 990866690986311688) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1220629) (lf 981890282822516800) (lf 9002902918560800620594) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 963856089681149980) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103322218653) (lf 120959097602060) (lf 139103322218653) (lf 139103322218653)) (node (lf 3309863) (lf 1098953083654373384) (lf 3309863) (lf 3309863))) (node (node (lf 6241361933) (lf 837748699420753936) (lf 7748542346939895201862) (lf 6241361933)) (node (lf 1564859) (lf 8264952088618760306734) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 882810541465698342) (lf 15772246187) (lf 15772246187)) (node (lf 3408215) (lf 1098993765584617484) (lf 3408215) (lf 3408215))) (node (node (lf 10773132748219717271556) (lf 95660598951960) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8634058124478159274122) (lf 7600923349557583544374) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896665) (lf 990899676537126980) (lf 16577896665) (lf 16577896665)) (node (lf 112161125957648) (lf 972858889278717972) (lf 112161125957648) (lf 112161125957648)))))))
set_option maxRecDepth 524288 in
private def p36249 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bca962c3a525894a760f7929ca4071474901419183ea0642906c38124190c360f8830ca5fb01348f652fb82924be63cd86d78fa21b5a822d04508ee414a373c6e7034143067ce8fa7218211b485647058fa21c12392c7d10e49413622f904ca5ef08fc1a752d982ca061a7d0cfa125b14bd69288702a5e701ac1e0462183ea189c31082a6a5e302f405c802ca5df008492252ed8a221a3429552eba5d61154237846b1fc94bae975846308be3f9a975d00708ee45b2852c335065227ba225c3a508953e767ce90a708ee3e8a7cec46f08d63e727d0d2eb1f4211dc85252eb88c6117c7ce52e988c645ba371c7410dc54b9e0af861f086e12d2972c62706a14af695e90591f1e117482e452f8a2214ba79fcfa302f23cfa73ece7d02f23a42971c5110392139c2954e7f98ba10dc6314e739cfe05f40bf8e729cff3a4c0bc8e7ea5c3011404252df9fda45e422b9172a5bb405c8bd84612361112e2ea844aa5b7058c0c352d99f4e42ec23090ac889703ec22552d7874615fc2a9435386fe0d4a96ac04700be02121d6c40107594b4e02783aca5a303c422652cf8032008404252cd808a0454965c01d01094b26964845908a2416a964d07708ca4162963c05f04414b1628d851d088d4b0e11f8350851307b414452c1874a03c422552bf8c4e0d4a95ed2bd1f2611647cb52bd88e6118483c52bb8ace07ac90b43938d260e4a95cc3a508951ad63ca86b4910b2214414833511f14ade347924924ee154c2b78650a2c3456c8b0841722d508760f8821ca3df02ac1bc859d0d1210c491c85b50e2747bc38952b5815609821aac37f06a94ace1bf862706a94ac60b2818ca55f4a9495452ad83d6022c11b52ab8b4a154a954c1eb011608f2953c56703d6022c93f823d254b47ac35c52a38096044a8f3c39b0ada479c94f52a186fe171c2e58350a53f07ac047823c8e971e543a5529d809e082a368c7950da11b4e39986d2a5373c0c787845f1dcd4a6694c847508ba3c1a94ccf0308c63c3a94bc37d0d3207841c952958d3214da949c6930ca94a462188689251f1674946c79d25171efc3de85b4a51316741bd80ab04bd4a1e3ec87db0f714a162888689086214b2936c1ef05ca49b2941c3970aae0ea2940c0cd139d49fe045921aa4fb155431e858aa4f715642b381eb0116081c11d9279a3d61bc293bd2490d1e19fa93ac3a10a3e14741e045398d3214e2938c6050c2619fa3b0c56d011e157401d8761242a1e5437c476187361b043b09270a4e7023c11d527187be10bc04e471d8fa61c72937c1ef05be49b6025820a8a7314640f08538a4d702dc06d5269a4d208a41139020a4d342641129044a0bf417c2ae855922f9417e82f855520c1499e93391690ab646a2933c5550aae45aa932c5530bc2165a931c0fb089d0c0e1bc8302a4c31abc3a2523186ea48c292fc037075149761d0806501820f0292dc1eb03da432210fc1f100d609ac10f5259860e474a92bc02d23ae0a6c18d525582ce058c1fc49c9886210ac4e452538e6a49463ee8712a49f06a40dd80daa49b16d4925d1ef0ec9492631186210aa5491e2bb85a8a48b07c410f51d383e2474a921c57b07f60fdc01286290aa549061129072a47f0df41c9523d82aa12da91dc59d0b6948e62ce820f04c1109628f80c1084948de28881d5246214b491ac73d0f3f1e843cf523386f20ca4918c1d5071548be28d837f0c6219fa0c8c5d501f60a8a0c7c18f0346064290bc547242e162a916c335065a2ff2915c56100b20ee2914c225244f080c912c07924471bcc357c7d50d5d488682782cd229d487e3d686f4a43b1df43ee86d4a43700c4066809ca4331a743a152178f561f4c3d2420183ce0802103c1e70076081a90ac1e724270b3410352118ace161a907c3a90b161d1c3d6c7cf0f5948260ba81148e174824385520d8bf604cc18d520b83ce081a3adc75b24131f4c3a152078ba618c415252058aba0b4410352038bf604cc24946cf8f6a1b3a900c75b0fa61ae28ffc5fd0c0e19fa08ec17b0145045e08e8015022d47f628c8538a3ef180c308867e8b1b0e8c8fb430d861a019c11045898b1a14f42c451fba3e2044a8fcc5650b1547de2bf809707f547d63178350a3e7154c2d485c70cfd47c607680eb037d10962d384248cb3147c2d384288caf195c3318658a39b07d416e91cc8e03147c21246ab8d561c0237fc6ff0eaf1e543ab51e3a3c61c2a8f7c7dd0f6d1d3e3e9875a8d3b1a743a7475181de0462003c007000a0adc3a851ed873e0eb28f5c7d30e151de6011811a8ebb1a843ae472d8d561cb2352c6a50ef147a620383ac8ea30d1c2de828a8e431a9439046a18d421d428f3c3df0d531aa438851e58b161d6c8f1c7d30f55478634185b4a3bf03bc08d46a98d521d8237ec7d30df91c7e38f870d8f9e1c328eec0f10235476e3ce86c98f7e1b228ecc12d026200b28ebc12f025600b28eac62502ce13428e9c06b0441474604882650495473e16a80ef0545473607785cb0545472e0d281ad031947260b28299069d471e0b1816707f946fe0b28163237d47160d381af0319470e8a982cd20a1470623884592291080e0f38202a37746ec15582bf207946f68de82c305560afc82151bf81de00b42a782a4a37b46f415b82cd207146f682982b321e546ee87782b3209546e622984652011) (ReplayFast.packedGroup 6 0x133a181c5ef06054f061f5816f09a54efe1f193be8ecb1d9406953bf8cc6199c26993bd835e1c029ddc6d70dc94ee60d784d2a76f1c1411646a18d421aea9dac09d27671b0c3a653af831e47140c693af01b54ec625092eca75f01140409388a75b011408c53ab8c5e4ea61238354a6df0dfc9b753a7808a4a5401653a5808a4e8e94a8084a7431b5c39c838aa73f0ef4211537d83921284083937d25c54e76022939ba3e204629ccc16709e606329cbc17106a54e5621b8482a72713ec29b5391820e06023ccc7890f314e3e0e5938d80e6034a989c69126254e2e11f92b28e27167491c87130b654e260b0816300594e1e0b3818ca70b12d422a8642a70717249605381837e0c44138537f82ca4aca9bed2f9029d4dee332866d0ca94de62c593778d861eca9bac595031e4ac40c686550cae058c311926d049609529b9d28f25094dc62fb867ea6df18ac1a985cf8b9e19fa9b6c03d01414dae2be824aa6d318bc1aa53678c4a13c432a53658d364d8e378920aa4af02ac2ce9256a6c313a4342852ca6bf03fc0a2533582ce4cd298ad3150b654d7629792f902994d6e1eb8418a6b31a4427d9318a6af1b5c36353558df61d329a9d1db0a5d4d4692886c4a69f090c2c0534da62205329a5d1d706394d2631884d4a68f143426944878bde04a424353238b364c8a9a2c15f096d4d0e02f9244a683048c0a6533f82ce134a99ec59b08314cee0d780daa673055427193378c3612da99ac3e309a54cce2ac921fa5fe487c2c5533187ce0262997c3e308494cb60ed84fd0a6d4cae1f1932982e218c426953278776108a32dc1470b6f1b743c845b18b6e196c2d853258d961cf2989c4ff26254c8e0568418a6431a2498fc59b262a16d298ec59508254c6e39f87c2a633077c29b5317808e082a98ad30b0a5d4c4e0ed8536a6231b6c39e530f82aa186c986c43709694c2e3cf87c08ecb1d9436242618b420982984c0d3248616d2983c61b09694c169429303a3b6034a97bc1db23f94b9e025820aa5bf104c20683e30a0d4b0e0918148a56b1a9c3cb529580b601740df5273801e1bb292fc1a10f49495e06885b324871b343e1523d877612523e4c61b0f9148de05680d2a4671a14274852aa45303ec2ea82a4a42b004400e811aa41f0e0492b5205872e483a8f3c0352451472697592de823b00e408e51bf86ea48da3f1c1f5237d1f861bf92f68fbf144c97347dd811e479a1d6c3a307591f6e1bd92b48fb30e0c96147d58a324a523e9c1f124911f461cb925e8f9f15b493947c98a2648f23dfc03f24091e862ae92148f2b1a34919478f8746490a142c1ed050907fe0f381fe87170dd41c5425f86f6097a11cc1eb047108f60f5823c847707ac11d452d8a2214b23a0c38123910ece1cc83b287730e641dc430586f20c1210bc1e9042d08560f4821484c30dec13043df87360f7a180c37906010bfe1bc82fe84bb0dec12e420583ce081211bc1eb046d0a2e0f6828a850f07b414343a9872e0ea21dac39907690ede1cc83b6887b0e7421e44b38a2612ca25bc513096d106628b84188963144c25846e98e821ba239fc7410e7d1c6e3a0871a8dbb1d0436e46cd8e821b320d0c7a103411b863d086e08ed31e843b447338f421e3a365c7a10d951b6e3d086da8df71ccc37d46c38e661b0a35bc7330d6d003e3ca800e8f0b1e543c247738f2a1dca360c7950d811ef63df87bc8ecf1efc3b347178f7e1c5a383c7bf0e0d1dee3e8877a8f031f443c047b58fb61f623c4c7db0f111a9e3ee86a68f0f1f743c3477d8fba1df23b2c7dd0ec91c8e3ee87228f531ed43e447938f6a1e4a3c1c7b50f051cc63da87308e571ed439547718f9e1dc23afc7cf0ebd1af63e786bc8edf1f543b745478fa6151a34dc7d30d351dde3e987768cc31f8c33047a78fbe19823d2c7e10cc1151e3d285468ddf1ea42a346ed8f4e151a0d0c6ed03411bae37581a08dd31bbc0d046e58dd20682353c6e50341003e353800e8d471a8c007469f8d3e003a34dc69b001d484e0f38555242512e628984b8896b144c25a44818a2a1202242c5150909120e28a8482890f1454243441b8a2e106a1eec39b07b90f861cd83e087b70e6c1ed452b8a2214aa293c5110a4d14a62888528a37311b48dc51e9873e47a2976c1d525d94b961bf92e487270df41c952c783e24b1a969c39f25a54b5e0f992d6a57f0dfc95f52d1874a4b42942c1d325094c063469230a53f15b494f525587464952931c5d524c54bfe2ac8206a40f07d4903522b873248aa8fac37f23e9475627c91d484e30e0c138420b83de082a214c51f0851133628d84cc87ff0e8c1ff43f987460fe21fbc3a307ed473e0fa91ce8847147c21144218a3e1082213c51f084d0c661c08318863b0e0418e431f87020c7a223c3a5088d0d5e1bf835686a30dfc1a8434f86fe0d3a110c1f1044147460f991d0853f07d414f42a383ea0a8a227c3a5089d11261d28448843707c410d44978a3a125a24ac51d0929124e28e8492862f0e0418b431b87020c6a153c1f5054d0a860fa82a0854b07d4152424b83e6092a1e0c3a107810fee1d183fa87fb0e8c1fe444d874a1132247c51d091d124628e84908a6b146429a44d58a361352268c51b09a1133e28d84ce89a7146c26951c78746471a299c5190a6514c628c85308a6f146429b52f38742)) (q (ReplayFast.packedGroup 6 0x39e1ce80e701121a6aa59c50302ce1432a58c16709a952be31e85dea95b0aec7e054a5811a5292a55c1750a1552962b283dea93f0c1c11053e78c4e19428f2c5fb27cd35de046856523ca0f7a67fc03b006a39da679c24502da0d3a677c0e905660a2ca4f920a8a7f33bc29f82010de247ac38e94a499df0a1c6bb87210dee07fa66fc03f068e037c11e870f23d61c84378828b0a7e482a66eccdf19ba0aa4156941519c5337630680430abe482c37891eb0e3a33bc66e874f0dfa336c67182f5044652ac14485450a8616e42e1821719e6002467f54ab99b6003400580e9042e33cc2a085c919ff4b4425683e099df336c1a3929f19de529417a8ce30c1e33e4232845319fe33cca54c5c9294f12ec96854a5850e0a142a2800d0479528e346852ca943157c021920aa93f1c74378549d8912109a682c5c90bd1334666b8d2d035206c46748cdf19a2061c1598d0505ce183417746ef99b607a41bf83830ddd341666d8ba305ea341467146ef84260844377869b0ac6021c1254d0588ee11b4682860f19f1526e09f807aa933003414554978ace162aa4ac28b0e5f1c743974ac19582083c54854938bce0ba25fdc37f07020df45f88bfb06d22b025d1c37f07020df45d18ba506b62ab2a48cac517fa0d6c5f946ab8d561d32a47c7c7291b1eb493e548b8f8a177aa42c37f0702172c16d82a0a83b0b4ca0e4e5386fe0e0416c93c69a5b52146748d2d08ee50bc23684611c8e182c7294d2da85e34b4a45942f1a5a114c3058d34a917117c6a0548986fe0e042e582d705415216a428ce8a90f0d742ef548587024734a178cf308be3412a41c38306fa09eaa40c4af07c151fe1a38d7699bb3374a298ceea8fb1d741ef547ba84e51e638886c1285151de1c1947586fa493c13d547385723692a38c5c9257151be1a38d94a8db17242a9546b8a92092aa34c08b011a3654a298deca8cf1d5c37654658e160ea2a31c0ef054d505ea0b8b1aa8c3004408c545f80ae01eaa21c04328855176008801d0231510ea218204a8b7015c09e807aa8b30a7c00e821aa85b0dfc1c08e07285a36a2a2bc08b0139515634e87430fa14d569aa83a8a8a70dfc1c194518afe025c125544f8ace151a66dcd4719b551362b683dea8970aa41a15449802247b2911d2230405361628b80af034135fe00786f89a8f0e041c1821c99b7336c6bf838306fa09ec1e8924e8b0f1bc437c86f50e9e1b043d683df013a10bc2c34cdb99b6351c6c282a9288f157c0219445a416510e37c94418e960ea2a1fc08d287b1be4a1dc6c1014150e6047856d07c150de046921aa86b0234050543386fe0e0c2ba91e90026092aa18c7290db60522a17c37f0702363607d85d5054d362e2b985969afb1bdc6bcc7a90bbd35de0018005047a1c7c1454d0d8df21b0404e46eb8e2e1baa66dd42f1a1a336c6c2867306fe19ac0d481b104a609346c581871aee05e4a1994311afa0b841698d8d0ca235e431e834715ad50ce6c58d850ce60dfc335837d159a0d1c6bc82db1b1a194431e8ae2a8633614339837f0cd650cc1948a91068e0d746bc9431153d50ce6c2867306fe19ac1c08ac1068e0d746bc8acb28630b6c328542f9b0a19cc1bf866b07020df417282df05b236346be8d7904a609346c586511aee18f41a38bfb16920ca4614542d8b960a82a15c35b177950a604580a0a84f0d1ca12c5672551508e35e86f4a843172432685e8a83f061c0bc941395622abc1ae8abea8231224960540f81e204626c2c37f0702503c6bc82a103224f1c2e58d851a1a118c6c6540fa826351c1c0837d2822503c1c0837d174a0dfc5d186730cd60d1c1ae835b1aee2ec4556824f0caa14045d35413a81e0dfc1c0941d1af2507ca098ba3049a0d1c6bb541fa53a35fc6c692e708ee3432a0ec37f07020a7ca0dc0150415503e1c0837d0686503c1be94171af950662e492d0a82f505c194832d1455505e500832b163d50561c0837d0685503ea078d7907020df4a0a8d4728230ab4a085415a81e35e41c0837d282636341589410a827503c6bc838106fa49b468682af28230d0c6be540f86fe0e04150829f278e172c00a8d0d041636341688d46a81b017c10d540b834e06bc0c35355a6aa080aa04c443092d173e2e985cea80f3f4c8a082d12095501601f81fea80701cc59f5401a7ba0ffa9ffc1ad09a910660e980ad083214ba9fec1d703194fee01a82290aba0b1c03d922304094fe60b8863109a14fde34a8616a7eb02c4059802ca7df1a549f753938d224e4a992d32507151f560f087d4a7e7165432a53f18d0a136c29653ef83b614d29f6c1df23f94fae2f7812906090a3e8eb802d051e0c6a9f4c17d02fe3c7a9f3c133092d4d760e7935ca7cb136c4fe40f9839e053207ac0f901ea06fa604c121024630229f1c37f02ca06fa9f0c16506a94f7e0b383e909a54f762d380c1084d4cc605d9330860704a418153db826a06fa9ecc2a9278e46f29ebc04d0231494e929825ea7ab059495f53d383a24a2434592510e6a0e2a9b9c683086213949b953d188621a242739372a71705949c553cf847e0d5295ac511093e048c95a852e8dcb1b9436b8144a7974f2c0b5829ea79706449e582a0a79b1b6c3945207854a481c2ea84d0a797174c268441988324f263b3879ca78f03bc14f53c5826612529e1c3a50746) (q (ReplayFast.packedGroup 6 0x41c29492f9028d402e80584531fd54c6627e9318ac0319f433d91f1022957fe1d283a1091d57f60fa83a50baa154aafdc3a7081957e6148831aabdb17bc094866f0cea1e0439295ecabef0b3c84055f5857a40fa97dc4a1039e041c97d92e2abe7199c33a85e3067a185aaf8c61f02be12d2af7d1d9092957b62428303086a09f42eb55d1892a574424755eb8212041c55055e9839e0484af4533f89f24cfaa6fd4df014157a697d8528abcf0a3490655e582660c7a0f0c1e12725578e0948484abc3041c0848abc966f04840918b36ab3f073c0e58986a95b52b483a8f91057a40f2a63d4c72b3d577e0308422abbb1a14272852aabb7068c26855d9886e1212aebc1d72ad1575621581cf2629574e25293c4aba304b422655cf82424d72ae6c1ad063d1a7e357869ea86350c49f555cba622559aae4c6890a5d571e3448526ab8b47c409a55c38cfa19ec33a831f069606fa98ac6892629488e01a9222ab830eec2d455bf81ee06faadec6410c7a454aaddc17102d21132adcc1330639438622f90e0a6ab010c9aa42158ac20852adbc1a509291cde3c48736ab6700ecad99456ab6b00ec04f95b3a846080aa63c1f7298e3a5c15c8eca829f053c0ca814aab6313542834bdb97b6268c2168beaab5f26244c295ad8856261aad5c067044156a65088b5506562ceaad3d229063d569650884a116e5193e27a864eab4701ac92255a180aa5652acfd4c71d4d567662a842d18cd305609181211829566e3568078aac30414ab0559981de0a8a051c0f5089d027e0518003013d565e16a8186ab2b00dc03c9261a4c21f42ac9c16506a556460eb8186ab1f16f406f828a8d571aac1d44cef8b8633ba66fc2b519bd4ad60e792b4a41f153c90752058aae4812abfc5f72afd33766968cdcaaa71364aa9558d811654baac5c03d075152de01894b6883310b420c482d839220b2ac4c03b0405561e2ab91f89b0b0dec6c2530f89c24c3a91cc37b247156162af958499ff010c67f54098bee50229efc4f727bd4e660ed9398a6c307249b0533589ee4cd23e7c1eb0f9d475628d91d4ab0b010c1d4484fab0a213c476835b10cd213e1ae8369109d561646f890b06c62142ac1c08b0ace08eaac0c4bb07f952e61cd808d29721a6aabfc5510a9e476401683bf09294ec626c93b0a75f075c9d7557d87ce02ec21153c58bf64f12abdc23f299555e60b384d0aaef06b40d28188aaeb15dc1ff55738ade154a032c065037d55c6ab88fc505663e52ab8c2cb056a40fa059c1d7016606faab7c33d043955b675c8e791dfa49ec74f54ada95a0ae4168910aa95b52b48024cdd99ba33a2ab5c5cf054955a628f80b7037d559e0e68148905b1374295482b905620b42a95565838e07440e6894caac7558c08581071455558e4f981091561558621b84e12011557e1ac835b157555762158adaaab7168c2a953bf89de0f8c9df85370346069c269866f0e0146fe34691be883702b4217859b08351a660f086990a6955660eb926aaaaf076491f55558b36538293cc45708de11b493c8e0aa9ab335422b846f29a927764ea842b13b9554e24d87df0f3214a2aa8c6b90139535ea6b8cecaa9f1e8c39f9300aa9b38bca7c8da2aa9716f4144554985a20af46a65279a58a37da3dfc1e70f7e49e43e7554784c60d52aa2c01d044153b620194ec8eaf1d5c37c5543830e141aa2dc03328b555063288506aa3b147428f951c9b07147428f8d82aa7f283c24d8a0caa7b159493e553b85c24c5aa9cc2e1253954de16a8750aa6b0afc1598da6aa67349ca7c8d10aa630b641055527aa4e2c2aa97c17f014154b61aa950aa3cf01548f3552b8e9a1b0ca2b552982ea044aa93cc9909ba326aa92c4172a094ece9d980a0aa471c741435521808a4b2c08c54f182ea53c295dc63d2575547e18e82a2aa3b35249798d58a5db0754346838b246a4bb2a69c519035606cc28d94d288771a6c21d8546a7774eec0a3551b885a02b40e9935301a5360e6c192f31bd55466a6c8df6aa2f147428f8d8725e63852a8ac0ef0549544e6c492f31c31544628c851b09c2139c63d550fa61616caa86c347253d542e2e580ef05ba0a92a84c405299d541e28c81ab0366146c97e94d2aa0b01642b083b6aa07147428d8449003a49d2a80c123039e127c34294ffa5f614aaa7ec40725f953ee2a4844ea9f3146c28f94f7812e15fc1ff54f58b960a92a79c40129d953c631a8506a9df033420b895aa9db146c28f83f9002647b2a75c42b14d553a628e851b24c52a0e2f3865293ef27dca748a8109d22a0aa74c4dd09c62a1aa73c5190a3a147c5378a7b085629f2929c1c924634a3429645a18d1a48c405785a124a5539635e86b0a9c71a2c2cd81d1085e5376a6e838aa9c31a24218928d2509537e35e86a2a9bb4a2c39d5223a44601faa6dc45319ee536628e851b29a14a8e07792a2a9af117c67b54d59a1233dc962c5c92589534e0c38504a9a303c42245263874a498aa67c51b0a3e53362b983f6a99718c40b88354a7cb0da41b18a4893ef27dc9f289f8a677068c99d421580b20852a40c08d29015326145871f2849531ea6382bb057a3a0aa63ce8705a23a622c3c08d0aca161aa62c6250999530e2b983faa98317cc24754bf83ce1efaa5ec57f07f952ee1319244a97301c404d54b7819a028aa5ac08d0139) (ReplayFast.packedGroup 6 0x2d6e5ad96f8accf02bc91c560586b62942852c2750b512d6e33a8b5b09325afc190866f0b2a15bc2c182790b325a5c99d82752c0a093c1aa85a92c6a48f4852966714ba5a5624e8c5aaccf5aa4af6d6eb2d5542968528a55093e311a852c59926021cec3de969d09422e3e24d8a7c96b719bc2f3859516b609e4127825304ea593c5c7832105d24cecb0281f506aa55ccb3390a4a79b30041968a5ca14b42949e6543198060cb452f53cda45a2952852c335065242941ad8a3a971f09d4b278253049e19bc33385e70ca6135c2ca856f16b609e433a93cd2d7e0cf42d4926b2d2e4cecb0281c1247a0d545c78c492d4250c4ab94b8fad7e0cf433786670bce194c26b8b8ea79b09d4b278253049e19bc33385e70ca6135c2ca8b5b04f212a430a82f105d24cecb0280ff03ea09f4ab983552c6a599c5c794311802297462d812102924f341815431ad2a5aa4b55868b0e721cf436b8725286203fc177827d2bda2e7453d820f2ca95a56563835b17ed50c6b4a81490242048c6094b8fa5da5bc45c78c0314be5ab462e8c1528615bc63448a55188e2ff456c812925f52d6e33786672de6094c5ad56a7965e0d6c5474b5b96b65be295bd6a72d552d6e2ca8b5b04f219f4337867b0cce19d413a964f049e179cb5f82e90ca612a40fa84d72de24adcb338b32adf3199c33796f2ad870a349724b5b864209e433786670cea183432886530ade165426b8615049e09d42d496972676581491e83552d862d6cb7656f184f25814337933b06aa5bc45ad96c2adef12745b456f58d12543c29656f38bce1942b78c2790cde4cecb0283552d865bb69768b4aa4835bb45af4b3394122d2c1958b32a17f42dc9208efca0ff3c2c85f822520fd5bbe5a591bf16b95bb65ae842b16b1597e93f92a52b05583e0918482ac0b075cb4b933b01b649acac8818d016a583cb2f9604add74c6cb4e56a7a6365a9aa26c08f28995ba622b846923615b9e237846708aa4022b72c46f1d155b8e23884591e0d2a6626c8a98adc308a411290a0adbf089c81656dd88a641ea5adcb5b093e2822b6dcfcd1fba117c7ea56d985e25a8c17456d785e20c1c17756d584d64912b69c48d09a95b46b68847708c24522b68d12708c6447ab67d6cf1d163a3c22f8e96ad9f5b3c23b84611e0d5b3e77584631dc55b36230907aad830894b6056cb801601dab64d0591f1e118c83056c7805207d408a82eead8b3b5c827822521395b0e5a98a9b06b62d12918c68924613be677c906f044a42ca84dd09b1d5b5b0c7568e9ead87089c1149024a137426c82582251da53ab61118eacad83015410256bf8cce19d4b4d52259f2a04f48274205806a48941025247883a491ab5ec45308d63c1ab3bc1f52ced5aee2b2921eaceb1754b3a53798ace022c9bc809cad73155c82f50af80ae015485756b78cea57fc247843f25555a462bc85a8ac6b5a44b1a56b58cde199c32a56478d124a32b02c10f2c0958d6b239634ad6712844fa56b181ea1122418c1d5039a20c2b57d00908be3fa2b56ca5f020e2b82b55c68b07155aa6583835b187d4d562af9354ad4f1a2c2d956a5ab8e4c2e98585b0ad4703bc08a56a190be0d6c474539183864e42b4fc78109055a7634585aead37179c30b569987c6108ab4bc1a5036a036ab4ac79f0a56293c1ad89f8ad270e841cf83d4ad23591c0e681c713f15a3eb47835d06d22b4ab47cc4106b62c22b46c23f27c15a2e30d815509c612d2b44c2a705dd17963378675005a55cc2f2829705de03c42eb534782d64d1ab43c96d138d591633e867b0af2092cb228091037d085e02c8216acf30d9cb3c49af8cde199c28093f292db25b44b78363135d5a161af836115c51c9e38b872692db0d741b4896cad070b2c8025681839a070c4b7567f8ade165ab3ec4db15b959ee0ea852eacf30d846135677acca00b223cc1090bba11e2b3ac0fb089959ce33786752c4f0a34b138352ab6f56dc8fe56718862312ab37d66f06ce0da44b4566f92f20d944d2566d834614dab21cef92c8644eab35c10f030d59a68a082cf1fa51b7636e87c2ab2f0594acb8352accf179414882e8accb19f433d80f32b7d598e1228098ac8b024cb225661808600fc7f3565f8a9a16a2b27c3a12c9d597656f8c2506c631a2b2dc35d159d30d61ad8c34acb3442c1599074acaf03c408a565582420bfab29cbc317661f7c5e256518b960a8ab27c3a32c1e593605b8422ac970d1c3ee5227806a489ab24c035244a07fab23c1d50392073c4f956458af2092ab21c13d1ffd590663381cf14bd58fe15a90f2ac7b31acb1dcae106c6309ab1ccae309ba3192af7d5ff2bdd58de1ac836506ce2b5ab1aca5d03862b7ab19cc4b189210ac622563197de0da455e562f95420da45c1562d8aee0feab15c9f9021628d2b14c28d257e589e0d6831aac4b04ccafe831eac47008c08a5621abfa0bbab0fc05d0269564e14a9592a863083ca1854ff8d0a53fab0ec43f0bad586ea658504ac3315242d45617834a124a397c72f06e14e5e14a9396ac2b0c6c18c812f2489582e33786750532582c18f561387c6491ab08c12125f5583e2a585a8ac1b12ac9f654ff839e128408484e529fd582e0d68356ac130a341a9560783e207d418c47a78a2a4c3c30d87890f4d581633e867b030604449fa81beac070a541a952f989ce)))) (q (q (ReplayFast.packedGroup 6 0x36f43c187549b7b1dc466683b31c12145c28a94548f071e0c28a85110c2a399409f84a28ee30ecc1e88e08876709446a183b308da39921d9c2511a86010428b85150a2236f41d4853b078e0f4c70d8ccd0766341c3a980cd0ee210ca6dec5170a2a1d0c34e83c707a65d023b6c08d07b9094672a8e2d1cd61db428b85110866094470483d11b7a3332a2ac3c528a939ae28b85130e9e0f740468d069cab09447048e5508024bf272ac2511c1201348f68e6b04a2382428b85150a225d0c1f483e32bb6248c64197451cca114472a843f073e154aaedc2511c1201341e695daae8f1a5499655db8a624fbc29986632cae576aba1ce6b04a2382402697432e8a39949f7965708a23952ba2c251079a3822ba1ce6b04a2382428b85130a2a14446468c8507ce0f340268e6508a23954078957f25a15d0666694559c36368602b83b48edf013420191ec8e8b015ca2a83b484a309446b98da1199a145c28895850e8a1dbc737c4331b7b03346834da1808a09446b985170a2256143a187450d3a1dbc21980c3010a145c28a805300c20ed470d42519a0e0944666803d04a639bc941874323d64c5c12682d91b42509c6de4251807a145c28880cd08661dd43b786c30e8a4a0c73782512e7f515c6d0573d844a4d52b9dc225006a080c37c86b500aa01eab9cc5c305115cde2809680ae6b15941f05733806201e2b98c3c508025932b97c59b09ce10ac929572d8d1214b2a91c22305ea07fc29f86f10a8a548ab95c431085e2f62b94c5e12ab55c9e1c085f50cfd52f604b94bcae4b5c9416882bb1f795c967c782bd20755c8e2e885cd0cfd501622d9058a0f3117c83c410188e211dc7cb407580ea0404a025721838607144ac45c58b8e171433f4ddb821e0444978426199260d7461b40af815e09826ebcddb1bae06fab8fc107093a052490ed21d09095c762f88552a6230cd4988571b8b22154ab8cc6970682555ab8bc59b085e16ca992c1d126495c568a1914f08be4482b89c1d1015a1a2c2cd842f26115c462f9970f877648f40da8426ae1b52d490094a4ae171834309832124e219442cc85832bd95c260e88073264b4c94069531180e603e49889300ae0f4c44b5557018d125c02b82c3bb27b95c0e2cd80ad26115c060e984310a5d5bfe01283fcade743c48a782bb209d5bbe107830480ff17cc24a407d888a1352000c07f000201f2b76c695095614c2b75c57307fd5b1e0f88270ad7313f49f756ada2a611548a256a188e6404ab4ed32501a15a062ca8656ac9f069c0d795912cd604449fa56478af60fdaad3c133278a480cad195a6ac831a548fe56258ae249c26bfc1e7044a01546bf81fea4a71a249294a9186ba2a42b06d4b32b221432afcc4070b2d56e61d08552ab2f0cd41948a4298432b6c610836318ad564e5498b5706c62cfa585c35d161554aeb47965ca9731a243428c6aa8132db45ba84e315352a662738a988d431a8404f53df8aae562a122c2452d594f6e2c196b8a76f072cb4052a385b24a8a9cbc5f92bf14e063189396a6eb1564ac4533f8d2a5832852c62b2b253256312933e983317ecadc4ba1825a50225adc62d27bd2d0601894b888770e7421d471386f61c4a541c3832701289628093748cf7591cae4414b829619ec5ad47bba14e088c82d46ddaa560ea233dc3d32d7d052e337866702965bca2f2c7050e7116de6258c2d06b62bb2292ca9516820d6c5a544b3ac4a480a0a5c27904a6052c3378b5b0cce19ec19e92c707a20f2c541864d09ae165404093db27da15bc2c1832100de19f42cc86750b6e169c05b964d2c9e0f5c2f281d72b2e13e48e381bf2cd6564408f813501fe123c21a84b32dde149436e91bf0db11b765d08c19041e42e423590a28a4b16c43dd87b70dae1c14928822d0a4a1b74b508145171a30040cb92388dbb28f41078a1a8a4b46fcb4e44b38dba12cc2928c670db3128452f45258a4a2e8460c8a85041e07340a2822d0e0e1b62292c52526021ce436b8705028a08b4512820f148912ce64a90a5171a31846128c0102be12cc10793b70f1542962508a54992b57b4292969c8dbb56945a595ed0a4a073450745b78ade42920a5c66f16b6199c33d833d07962a0c26b859501024f6c9f6856f0b060c84037867d0b3219d413a964f0b5202dcb2683d70bca075cacb84f9238e06fcb359591023e04d407f848f086a5b1c0a586dd25da30fc64a8a8502be12cc2db95668dbb59046318c2714be5bac0a6414b8dba5a7452e8c61184a052cb75c15f0b6e12cab4ed5ed2d3a065c0e687b71446290c92892388dbb4bb43448a550b5e073c36e814cad8f5bb45b98a0f16a60734af645e58c9a2d6c04196c70b2a2d6c04180812dd61792b7ec3bb27892a0e333866f15055bee8e492eb08da114c80656f988ce11948b556cd839a29a2b3bc04923d15806022960082e702542638172a887157ca2153db8956179c5ad825301b2035c1e48083010219bc333859504ea194cb2793db05aa59dc96d96cd2de3108cb75c3f10a095b36337824f16b609d4b27808301b2020406b82530cce194c9ed96772d5a5994b0c833d054d5ab60b683549f273e4cb668f989f27117c23b8f92a7b719f433d82ef23e25804254833d03064f6aae3c1c7256d2d6e5ad866727da12ac5ad550f8d12543cae356a986b630aab50c1cf2de9) (ReplayFast.packedGroup 6 0x19d40da80bb017e48f4001839f02621454288892d2ab6111401683ab18ed0f6e28a8511100a276c1dd843f07dd0ed612884890262000c22085150a220f6c69d92fd076a1dc422a875d197d1dc600184890a2a1444661875d878a5cc4066939713b511061f191ed009a36f46f184bb07b70f6c23784631c910f6e69b84551a5d0ed667a845519f5000e3b883c50a2e144424481310a2a320c49189250006339428986a51bea10fc2a9856307b6384c66183b51c490f6e28b8511124a248c28a8c8302620944244877119ca000c3528df508ce0f6c6538441198d0f6e28b8511091204c428a8c83124624943b88ce504a211bc23386a51bea10fc2a98563078a144c3ae8e291c2e0ed602b83b50ea61d7c1ed475d8a2e144449289230a2a320c09884890ee233943528df5078a11046698d211a4a1db402b875d0769110628a85110a2e320c220804d173537d626a81ad078a12426e5c16b005933963b885170a2224944918515190604c424482511b9610fc2a98ce507d251226e5c771078a145c288851519061224a604ce5888210fc25d855307ea00b40268dbd1bc51dc6098848904a21dc4651cca308d6119c22a8dff097637d2651cdfb08be11c472484bb1cb52e6e28b85111a3a04523b8c5170a2224944918515190604c43b8843f0aa631bc2c9840c8ee3145c2888489026214546418923124a1a9426a81ad1959000e128848902620f4428b8511124a248c28a8c830a1e0f2ca2a80030922123c3b881ad034a06dc0968e6509aa0fd49d340038a2a144428b8c830262094424483d11246143c9e28c0f28aa000c0228a7316c64b1c6de8f9d065a378c10784bb1736328c1c196b71912176c9388dcb1b8635cc67240038262145c28894550a2a320c21f892512464ffc0d691d90006134c1fa8552a8ab145c288892512461a92001c5150a22145c64193ff04a2122409883d1278a110425d8ca31912176cad580031a3b13dc63740038a2e1444539848904a2145457a8115020e3e7468e8d251a42000c9154ca38262145c2888ca2a7ff122428a85110a2e01fc64143efaab610841f78552a77319bc20e93ff09254e5e248848f036a19d42134131a72e04c424485130a22145464685f31a0e123a9cbc4890a2614549dc9455272e323aa2dd6410be6585aa2ac5f3091204c424981a52c814ef6b7f8552a773122409886910a6247f427d81a528b632b62f98492826312242898515026232b49dc8c8f0d2214c463ac4fb18e94ee62448131195a4e5e34a8c598a7214542898c5925ee0da457d4cad891204c429c85170a26305c1dd8c51195a321cb2081db26930da45794cad8a26145c2448131182e0eec348853118db13ec6364c17ac82069403f4b9f8a2e144c6364b6d8d2a4fb2098c5110a2612241288c7b0a22144c28b8c851a0e4f745cf8515191a4f1460b8935074a55f465691d902620eac10d83d5008a2db465ac20f1f3932b691e86750bee10841f285528913144c28a8511095612242548c8c8ee31dc4a2a8df48ee3117c3b844978842108c33a81b5092d12262448cb5195a0f1c940c421084619bc0d784d4995b32d424483c70842122465a83c71bd20e942558511195a13d4708843f122e556a708c5150a2238446f44cad874a32d4255848904a2145428884a9125a324caad85dd17be0f1c28a8511084a593421189db036a02fc288851514f62e7430a83d3272e2da49228c1300e6083c6564e4d9926384627a8c769bd31084211866f277134ee26684cf0cde4ef2680c4a91905161e2c392fe99d705c49a44ca389ea31ba3a2c341247d1a96314862d0aa5122670884a7079a1a941288ceb1c9a145c288874518de144c63d83f1122e384435283a304a2143c2448441098e10fcaad8de908e2109c69d8ca31a02069c05b9281274e331a726c45f08e23932675c2510d4a1d147088dff0a22145c637851318f618fc63f86250ca6199c675817f15d655e48e2949c9c231d1428a8511095631da6c0c07316d132d62548cb48e8b145428885171b020f8c25487449bd311dc23a8dfe9b5702dc2134d81895236aa352c4a90d4a36046d5c5130a2a14442558c8c9b03145c28a851109de0f8c64146a589521a9465ac5170a2a14443a2c4ab19051a9612895db09760f4c1e683c70a2e14543528df5197e38442ad87448d4b0944aed83c727ba0fbc1e983cd0746144c28a85bb1bd2588c3ac87550d6e1a9421e845f08c6001400580dd01d232d468e8dab2e7e01e40fa83d3196a154ca3086151b02089c6e1573f819a33aaa30c21d248a0a44a304de988be37a2b11c5170a2a0ed402b845f1969576e254945b8a26145463a545588ee34ba737c01700520452735c0132c4539962fb85529cab098cad14e2d84ea568a001c5170a26000a70dc6950a6138262b885730999329e661846f194d378e69d846f1cb536f623384751a6d35ce01e876d0eb60ea26a1c03b0f41341e28b85130a2a144464683bb1909333600e81148f07004c04243dd9aee177497f40038ea61a743af874307ba000c1d4476d8a2e144c3b6477580be52ea3b8c4631a390ece34e83b484a30ecc704825107a23332128c5170a2239bc3b88de304a2350c01987750d861e0c1148d731a0e0934066973e8f071dd435b87711bc609446a183b31c12516c1e28e1a8ee309446a18771199a)) (q (ReplayFast.packedGroup 6 0x7ac1e28e19037a146428e81ab0762277c31e8e6d258a0b9472784571a79277e64983d1085a036c4ef43b187320ec423e8e4f258a39b45ce85550c7a485a5b4c1ab036627546b5818d253a340c28c851d0a3e31b469e817915e22da457a4c6d93aa35ac334867705ca0f3462cc2df0c2d308e1e28e191c7a38ac20b8c131cd2340c04694a507a21d8c66486c32435304e4ea82531ad5303e0f5808b0d352da61e6849b1cb927564ea8b691c011e0e00d878297b3030c71e85190a3e39a42099211139210bc6374b9f813a515c0468d9f29f238aa4eac9d507a233225b1c43116c52da65b48e6d258a393c229860b1cb92da623b845f173e34f24eacd0316d239b42ae89d51c56303ca7c8d9f17b256ca607d4f91b3e157401d82251b12303c7008bd91826100c734863d26f1304ea7c8d9f0a36147ca6783f91cd2006c92282572cbe38f2607d4f91b3e022c2ae803b1825275e9da87d093ab2da4736855d1a0600ec28e851f011a303c1128d8925e638644ea8c131c0127560378d03037a146428e81ab0a3e2f641e68e3d01b6397420b89d709362752607c08d0076080c37c86c1181d2da65b4851d0a3e015402b951296d3340c33881b3184638aca7c8d9f01164b14727839d18da2da40748c731a79308e681867103660e6c0468c231c024b147278c6d16d203a469e8c5918e754b46dc4c6d8076079c35186bd181d31661eb8d3d25fa093c2074c238076157c609c7d10e9a1b0c607c09d17b3033471e4b9fa9b2393a5b4c0e101be2da25cec5bd0b762da66dc94e91c9d2d6e5ad8fcb08be3f0a5adc47708c244323bfd701246a5aaa287c4d927621e643ef419989be1f7a098c7890efd000e0cc80030a7204c428b85130a1e31445ad8b69190e2e7427e9348973b04c45cf4b69800604c428b851318d92d6e70d800289e713cc9f7450f8006143c491c69109e214c2287c5170262000cb2085390d2a14c4277850f188a0da4639450f8006076c098851715c9000e09880030a2e14445ad850f078e0f1453985170a222bd449289230a263214083860d16c62da42e48553173a32242f38bd9022e0ccc68b4b698a2a144428b8c832406303c5b48dc31bb2114c6e94b9d86c630c412394ca973705bc6e5450f82622d6c001850f1736144428b851519064f146078a7316d22bd403f812d020e2e743068d16973b013408a4b9b8a2a144428b8d008a1f144409885170a2a320c25481310a2e144c2888c85124a248c5ad86a507aa145464193c5181e000c5398b690be6145c2888a7315ea1454641850f092a06940da81b7020e18348ff96011a2d2da61968b6296b704c428b85130a22321468e80030262145c2898511190a2da44918925100a2d6c2a94b698a2e14440988c6e925b077c29941318262000c33586670cc6143c8ff48fb867e555a402c5c70b9255e2130c17119d6112c130475d95fa041c53d45cd82e2098631883528263098428881310a2a29ec13081310006145428885cd15fa144c3ae8c8c8ee30cd45b4475d925a24bc63b86a52669173628a8511125a24bc2898c8d0eba2f7c2f385e31926556c1b18c370b9a532a3aec5150a221d7462d837d020e05d415481170ee20dac64947718a2a1444496892f0a26323428786252e525c9c33f8c130c020c9c68b475d820e05d428a8511125a24bc2898c8d0a1e0e143ae8c930c4a5ca42f38bdf022e0cc464e8d170c0219fa130c1310a26145425585390a624bdc1308c5918ea323a130c131277e13c4130813100061454573875d86d60da41b188fd178623ec61185e32996556c2e6c2472e3a48ba098c131036a12262f984a924790ed60c18114826304c40ccc60b000504c6001813103320ed42e483ef87764e5a1dac67507765742128c405277904c609881998776109a098c0030332172433a95ff0b4604c42a941998cea4ee49cb41318cde144409881ad034a47f448b83e32da6108a098c6752479000e12884890262000c1da83ef23fa069c2e68199264d1736001848907de04c429884f109de4bdc29c851718e631141b48ae48883199c332970e87df1a5400143b580061a540018489026214c427792f70a720ed428a8c4706d22b9a1edc3c508450ed60018489026214c427884ef04c3145463c41998882328a001c1310912094428a851100060ed465183ef074a1d741dd892d08961a941ed87012ab60eec28a85110cce19d46518425173a0f2c30b8b692b4606647ce820f18260c7c19f81a524d609ea0ccc5150a22324433e850f033217345ef834118b64e04b8582608b9b145428882a90bba324c64a811687b7145428880030eba0eec49683ef074a094428781bb083e0f6c96085cd0ee22f7c2ee927719251dc61ed800301761454288875d077624b41f783a5077a03c4016804b083e143c0dd81310d4a112c93882e887b71224098800307de0e9405b83db0eba0eec12883cb0a2a14446538d8114f51d761f783a5000609442448131076a328c212850f0a2a14441ea8de90842108c25f86750cfa069c0da80bb247a38444968b9d1926556c2ee844517be4e9caf98b69258e32d460943ef84a2122409883b51946000c9408251091204c41da8ca3000634ec28a851107420eec49686a529622bf472685150a2233ac1b18c36876b0fbc1e883b487df09442448131000611041e284210846) (q (ReplayFast.packedGroup 6 0x2346438d011a6914fe19b8e3485fb030c13d42fb95822a9212cccf51cbe094c12c8d6719f636d4021855f19ea397c67c82fd05f60dce159920b0de21c748f5808b068e08f4677929f0a8a391c711828b0b9212ec06e844c85fb39646b38cfb1b6a0acc12c80430abe19cc0d8920b08b211cc37c8e471a6a1b04a0c958d09a6514c6ce42599ace33ec6da80430abe398c15d85bd19f21e8437b87a904b218d42ef425999ea397c12c82fb849e367212cc0430f421be42388e590dee1cc436086f10e3a47ac67d8db50b7a0aec67a8e5f1942336c1b9808b068e0a1c95492ad253e0a2c17d82fd0ad215ac12c8e2301ca14fc2028ce5295533eea178e4719f6117c7314cfba85e391c1bf950b1a3533d61bf8cf51cc633ec6da942f2a16391c68dc4611a69340e17a8dd699f733ec6ce8cf91a06359c68bd427056647ac37892fe9a0733e401e8cfb1b3a33d4731947b02f249b469a4cfb99f600f467c4cfb87060dfca288e2319ea398c2ab8cfb19f234041268d669a0302342b282b325fe487c37886f90e9e1b041f080a1095a0d8ca0c8cef1c8d33ee1c1837f28a2388c69a855719f202340bc80a10d861d341d44cf599f2117c723863d285e36d42ab8cf51c46514c6ce949723c6509a67ac03d0c7a15949024ce98552082a672c45f08e2391c25d8e588ed31cf43b4842f0b3602b49ad873b0f7a5c5c2c1840e99bb14749b842698b9e0a9a0cbc269248903569ea83530c5617a2067c0cf032e0352669c37902421ba2664ca69198f53ac5314cc3998611d423490809987420c237907c997f06b41a94765815a1d9420d4cb58a5a1e6425b4cb3895614e2653c62b2c05328e34b9556993f10c4985928491f71a5c47d4c9d82ce13e40c64c958a02195a647c20f015616743ed935101a50a1e2de8347050d31e62ce8c758d125c04218928c98e712f422343378ab20cda611d6d12db52fee2a482a52c292f6647a88f100592e7e0a78b87839a4e825c2c0e92e712c6e52a8bfd064e2efa587ccdd19ad1e96ae281be8c7307cc0f782548b83102cb7584128b7f59d4a0c82e88b0f07dcb9290fb05723fb21c3c45308d63dfa04dc03b2416508c04d436fa242450c2308fd6866f00ec2c342f98a9a165a17bc54b0b2d096e0f996c6846f480c8e9421383b65902108d3c52b4630620bbc381025656fc073c5f5063500369c48186800b16fc15483871aa6336c1bf8383000a3654a28824f1bda380c67485650ab24bfca34803b243e1be431a863d0d82381c64380a11a3605d41b182e305ba2fec5cf8dc0800b16fc15483871aa6336c0f4837f070200141a38da91b1a34b46f9946900760e740068e072912542c6e08d1b044603840ff8d7f0de232cc34d805908ae379c1e48df8801b0e1c00283471b5234b46a9803b07020dfc6c68df30b7e0aa466d855d0f4216ec37b87a90e56118c68d82d51b82088c0069487066d00361c38d53000a0d1c6d48d2d07020dfc6c68df300761e842318d1b0b7e0aa416a8dc119b6088c37b87a90de247ac2dd855d073a51a40f49487001a151c109823a801b0e0c1be8235162100162df837f070200146d48d8d1be6003416a948918e900361c0837f000a36a46c68df3073a0e1c6a98d2d007651a42df82a919b607a464f83731b82088c0ff86f10df21bdc8f586c10e6208dc11e825b04b215ac006821105f20bdc00780e701ba0a9c2e58e070a7e05dc0d087a5071218e41b7453f86e2026c1b6863903a2497a006c3871aa6336c6e0822306fe0e0459740058b7e0aa41c38d5319b600140068dc104460bd4100853d0a7d003600283871aa6003401d8ce8801b0e1c6a987a10c1a381a002c5bf05520e1c6a98cdb0de247ac38e80051b822c3c2e0854505160a1c006820f046d001617a9523000a0a122e0c6f1161e14f42e04b0f8e3a47ac2df82a9070e4aa411e8cd1001a0b8c5ec828a8b830c84378871d23d616fc1548c9f19b60dfc1b9837d0a8a15a42b5828b050e003409280df01ca0bf411b8259167e170450281cd0dc917061be837f167e0e1c6a98c9f19b60dcc5a3868b0f4a06840e6973a8b7f16fc1c38d53056616fc1c38d5319b60e04a0a8dc104460bd458d45bf86fe0e046d4942d1b1a4f1c6398df2870f31e46d48b0f193e336c1bf837307020df45c38dc105ea33a4129824d170a380c6ca8bf10556509c1c3838904b609643878721050a0a1c07280e30b8216fc92f4b8798f236a49378d1b01be2e1c15482e11c0e16f46114ac199b60dfc1c08ac0984731e46d48253049a2e147018d95299233a25c3d26f1a3631e46d4837f035206c45c2818719d20ad40bc8aae961f2c3c5c3941d1b512e1e587926f1a360dfc0d481b107062e146118ce8961f2c3c63c8da9170b0934a374b0f9b820dfc1c0838306fa2e145c38329161d321e01c8179014131e61bf83811b1a52147298df318eb381c639c4631a3531b61b18c1e9847061c0bc8aa498270dfc1c082d5053d2f662de8e06973f0bd46d44b9d973a40448bb846123592e76805846d08ae45c25b4c1cd03a225824ead71b0ca10ec61d88c131cd10ec668183b11c0200f4941874d0d8627545cf49df827e01da4eac3b11c02160c01e92830e8e1eb42ab89d51ad609345ec8d9e87630f3472e8b690cd219c461194ed13aa35ac32a929d1c7a39a4a7c8d9f0ace) (ReplayFast.packedGroup 6 0x4c3c3cc852a88ff23d4484887f11fa1b9c480847f267e1ff2373c69509de38aa23fc1550a26071441288a301561674341837b07420e8c1d2930f086e1e9c3c687890dce1c5c3b3836308fe4a2420d87dd22fd394eb2688f8904b09d4412493f9ca624fc434500b8b0624247e1c59b1f3b10acb7a4f7f861e0882736c49f26b923561d083a50242048c46a91e5125d39a60d1923e9007139c26c87e91c52200a731c1d32629397e0ec8392928f4714138482584e6209249fc93f128d24a62168431125124fe26e893e9cbb0d0494b4e5b87460e94a624e598b364c52729ce5309c613a449b4e5390c2136c42e4e4f895239362f995fe9c9312ac692487f8be6129caff4825885223e4484859b0ffa10bc0568e49121a1a0c43f88252611392696787fd10fe242421488f9085e02b47248e4d120920960e588249c9b00ac010802700322f6427d839f074a3b8477b84591df53926724890103a6034c364879d09b24a12724c3a3074a189426684f511e910a62d384289c8f238430d8ceb120110a61d083a3018210a243fc7fd104a01cc43f47f38fe601cc4384e3da35645d422f91b49c6b0e7c1d291ab22ea11848074e2bacda4f0a714c1672785196606086589c4b0a340734e23859a40fa70cc49f2621205e1d28871110e205c44595611079385e19f85f507020c6c18c81b9025e5b5433f4e138bea5852708c5d1088d381e09186d70f02559c22e84829c070da41414e01850658dca154dff89d62baa6fdc15f196937e68a082bf20e937d619e95e69be737cc166853e9be737cc7cc82b71f1537ce15a82cf20852a6654c9408898b19fc26288c88c97192c323867e9bdb2a541b48b609bcf05b4b314de3a2ca468c23b8ffe9bb34014230919c9ba702541ff4ba3ae4a2e8a6e5c331064e2cc26e1c3a128da32b26e0c56f0ae219fa259c5fb096536f68098f9505763f126dcc5930aa536d6af089fb021628da6d4c6630bad367e8d18fff231641bc3df90e29887330c7ca4b0b8976141a56ad63d16162b541b48c4296170d6c5854b6596ca10b45b94c91894232426cec12d195936562e4844c9a3b02ec68e4d898bc2154a6c0c4d50896039a6bfca6106c229226b5c383017202540df4c2986d630a26b3c12d0925354e34993e69a7b447c22a91269a773fb42338fe89a6f34dc808846b203134de2368477236d0e1e1c38f7d08be3e1269ac179013d14269a385089a5f01041d44d2d808e0212221c3a1025a124c22185529a4b1a4427d85309a430d1ca4c823c9a3b0fcc3804d1b880a362a68bc03d0116027435c86c323d61d3411d8d018a7a0ea267dd20d25e533e6326859699eb10b453a4ce5a4524832650d33f0109316632192870b5d2ef62fd95e49747161c8304acd897659d2560d47928492abe0a1945e846f08dc9794aab871a09ea552c57b09820ff2464d72308991bbe26096468ad312ec226453f85960acc7e542fb95de139c9768a6d066a2d8213ec32b256d09662a485e8831706a40d8827d1a6a061c0c5817919f1062e0c582591746336c1c18aa1041e2a3212cc25904fa34d416582b51ace52146da4283a82658dcb428acc84b309f469a8e63059e0a0c339866b0ca2194c13e8d351cc60b3c0c58259000a0dfc0d481b119f2061c0bc8aaf08c6391ca178db528660d1c6ce428384fa34d40c5837f035206c41be941f19f109f60c58259000a09f494e8d6684fb0dfc0c58381278e36d412c8005009a09f41418e5929fa0eb472f8cf91c46156401d8d0085070964002827d25fa0dfc0c58381278e36d415986730cd606a40d884d70a6a0bec2f482830b92190472384d11cbe100c67c818d1c4605fc2578ab885f7096400292fd0ce619ac9f9428389ae17a45f685c909b213445f4427d83160964002804d035206c413e8e4701e2046c0c68259000a398c2ae837f03160e049e38db50b7a0acc339866b070653f472f865119f218f45de803b0f42345c4648bb117060a0c37886fb0dde367213ece6306fe062c1c093c71b6a0acc12c8005036e19cc335867907060df421a849308b63964a7e8e5f0ca218f45de8bcb17c60d6c21b82fb157e2fa4a2894b08317062c6da942f1c8e09f472c853f1a6a0b7422d8e628a7f09f472c818b1b6a50bc22e8e4684fb09f4731818b1b6a50bc7238259000a33e429f8e5f29fa118c69a453f84fa398c0c58db5285e391c1548259000a18f42aa84631a6a01347298d67075a5aec711427d831636d41548259000a0dfc1c085cb290a33e41538d67002a47a41d68e5f0a7e388a0c5c66b0cf2062c6b3827d06e70b9462c427d9a6a06a40d88cf9030e05e413e818b1ace094c7318cdb0ce619ac1c083831cbe194431e8a9f1596083c555427d9a6a33e40bc81a90362061c0c58d6719b606dc1bf81bb07020df41708dd705ea27bc56183352d4d062e13e81f70ad236740c582fb1a6a0bbc01f8cf901160dcc29e8cde85f707dc12c800529fa09520c5c18b154a2b020c5ce59035215a46ce834706fe06c41c18d35031605f417d4ac19cb206a433585350ad236741a382a919b606dc339837f037606c4a918dd705c6398c32987a10c7e1bdc620873109ce0dc22b4c569154b00ec67c456987060dfca288e23049e397c2b285688ad70234a9745698552156490586f90dea1b043d6856924fa398a2b4c55919f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2374426836b116117fe17b8697104a07f42a7802b0c4e48fc0d181a506aa0d4c127802725de19442ff85e72a3d24be49784d909ce2172497c86109c224da47ac03711e910ee9778877051a10ea494c4e525d92486a7280768d3f2454098819880f71a7c03d4919839a5aaa489cf6112263dca48ac4372bc5244e22f8f7a921b553cb3d49018856396244fc37706f6227a47cd1cb063d22e60e181cb0fd122ce0e99302914f09e417b488587420e9444391e510e5215e1a783510346198c91f482d83fa009a415c45722dd20062288fe48fc734f4235845322910a2e2e1828a8a9708c412a41fd8a9607f43f147bb83923f0a2a5c4991c9a152c49781fd89324cfc0fe454b8a9e152c3dd47fd80e6323a3f1c49b093a20ca3ddc4a110551ee62fa86168e9702342b6823c8e3f06cc33f46ed873e0e943768e3508ba11cc8b646ed873e0e947f3900708b2403a21dc321070f17d418c4027874a0e7c21d916d0746457c013801904160aa41c382db21ee170c145824d21b10e1e013839f087645e4129843b073e0e8c8af83a122ae0e1c8bb86ed0e9624346bb443b87461c7c01387b9232e49b421d47b991f21c7e01382530f710a2e074834705161c7c94f47b9804e0e7c1d287b90ab6155c8db926d17391ee61c39693011a00f41d4874d0d86027406192ce8eb7105cac5875b29491d2e31e91768ddb156c2aa9176895f05941a74387804e0e7c1d28f631efa0e1c93684611e3d0e1e1cf8f63074a0e1a21ec5150a2610f221cc1e7007602349b243d98d721d3ca404395859a0b2c80942d79c063802013c2d7004e0e541ec84af059a0acc16584392b0a1d1c3d686ed05960b342a7802b0032046c2f490128ddb00ac00c83a30c6a046c8098ff70c9a561c80844af80560e7c00c83a5117212bc3dc8595117a046cb308b9d0ab2393490588bb0df210dc3a5958522d912be42483a3074a232c1b1836911660bdc67584098a72141a1ecc39505ae009c1cf83a3074a0f6445c88490812232c1b1836911660bdc6758699127e511c8ba4409873e0e8c2ca840887b30e541ec839f0746102a21cc39f003243dc8ef8fe687b3215c1b583651242209417b8e5b114e09e434c89151002246448e8689252220b21cac2d7004e00ac1cf801907460f641ca915f2b0a1d3437d94a1059604647fb43d980560e7c00c83a522da56143a686fb29420b2c08c9006872b0b5c013854f005600642578395117214042f481190ff90e560f3854f00560e541cf83a107460e9415f82cd05961eec4808fe72ae23f5c7f8855f2b0a0a9415187430e9633ac8f283070d3a24544898fa308721584a8283d90dd91eee2a7802b003214042f48119202512be1cf83a31c521eec257840b12291eeeb498021073e00648ba95850e9a1beca5082b30596443c80787e327fa4b3a16bc0270f760e8483283a320d20e7c82d802b00323cb404682d7190e0284a948f9485af1ae4361874f0e9a0ea429e808d05ad1eee1cf905b007a3cb216bc3df082e41ba013c0270552511c16b443b87460e948c984611fed0b5e1d09065074641a48378417004e07f40618f2d007a023404e86b90d861d3c3a68d0107bd07f69679692804f0e7c5ec905b0552009c16b86f103fa482c01d8f6283fb0b5c35c839f20b60e8c8af83a122ae5a4c010801903fa15748bc8f630c1a023489087bb22ca3284977841708520274494892485af0e7c1d1915f197e416c8f582d70ab215748bb9179049e3d8c86c860d011a08ec890825725de1eea16bc39f0746457c65f905b03ce0e948b683a122ae0e5421d92ef214e1eec2b091210a8e16ec2e1917905ae43da21dc74f23d632fc0f382570f9e436413190a71ec601642b0803b011a10ec1f04027ad26009c13a92ce804f0e7c15492ef214e2214890802721b238ac37881ff040259842ae82e322f138ae1cf83a322be0e848ab854f005647ac37e929f042e0d141a382f3054e43da013c39f0742455c97790a70ac201641d1915f197e079c1d2916d004e152c127824b22ee3d8c675855926ea00ec046888b08761bc265fc5650ada45dc12790d8910b5a4c967839f0746457c1d091570f6a24344424bd9ad2609e4967490d882e4592484c28d06320c5c3368cbe920b00f4a329582920300ac00c811891fb155c3e848f9873e0e8c1d2915f08be464a47ad26100f5238633686630c2d228e347969a90a7073419a96aa842f158410b47fd873e0e9497591790f33404c23091ae8f1319b432842f78f3224143c482f7121a00ac0108027073e00641d187b511f22f643fe887f10a60724805840c90ff1ee4013839f0a0217023fec2f7121a008400c802b004e1e243da8bd90f720e7c26b85c08f7313d472d47b587420e8cb2647998f120bdc486935911e91e26412827a8ecf1264b7d447f83a6034217bc2f70b0600ac0108027073e00641d1840d17b10bde48488f50f12241417b84d70f321ff441288a30b3a1a1423f88530ece13dc48085b32dea543c3e087b903261ccc3da938485ef1e24482847f10a618d4714890109b61e643fe839f0746469420582f68ffb0e841d1842b1ca51e6641288a30b3a1ff40e984312de91e2623f8853073e0e8c47a84fd08151d9e1d183a50c3a391a23fc3a3074a11fc675836311c111fe23f890512021b9c72788fc8dcf13a40e486850936) (ReplayFast.packedGroup 6 0x207e40f87e504b6213c2ca86388ff71fec3fc835b0fcd207e40f84ff0fca200c0f781f30fe609542c18595104a20a4481882d91d20d744a2482990521fec3fc835d101920a600f81ef03e2005c21881d3105202147564829905220b447b890b0b361394b7a482da56e0d742cd892a9053239446f859b256d209648388eb06ba252240fc2750fc9206e0ea8f9c90330744b55481789fa471227fc69509fd096e0fa81f3069e0d440d7866f04b513fe27f87e503de15340f98817079a349429895f904a9205e40185510052007c00b84ab194214c41ea84ef07821134a2d481189de0ffa3f7c01f002e021227fc7e504ea1f9427f88550fde247c3f282730f6a23c4405c35b11c51fbe3f2827306d223c227fc7ff1006243c3f784ff123e246c2178683104e200c48780ad04e623c44408807866a5c22401c0c10b4e096a3f7c4ab27dd04c609887de8d3f17bc34f47e58fca22843f788ad06d20d7441f889d0fe707d40f984ae8fdf07bc0f982550b2a22923f6c33f03ea07c418c83170cca14a23f2c8190fda1f9419f88988fcb1f9444e8803112e007c00b8279010a21ac3f780730fda1fcc0fa827f0c1a3b2a401c3410fdb1f9444e81f503de200c44b82e7100e22b41b187ec900f397c73748038fca22741af8361107e397c45647f383ea07bc2ec87f3237a0ba444b47f38fe60d0444b47f7839601cc0a247f3859a0adc13c87ef10d607d400f81ef002e206404280731d311fb6b8c883e8fcb07d40f987e5069e068c1a886630e891f960fa81f3095e20fc44b92e506d622b2015c17100551ed60fa81f325c91e662d282708ecf073c250852e8dcf19b43328e6906a51aae083810915650bd62ad803705ea1aac10b443b83aa10ac214c59b004d0e9697591c90ece1e621d1c63d0ace00dc902439f88d611548b742f788ce1194228917283fb138427584e7192d07761b18bca81f307240e381c5138500ae0fa81f30c620d5a013c68b29b9008699d81868033009c00c82f703aa10a43da802700320bdc07c802103fa0e7c1d192ed0dce135c215840b1221009e00c82f703fa009c25580f9004220cc46a81cd0056201c3da89252d561ce439e86d72ace03fc083886104ea22a46c281512b2100ae00c82f703fa009c2558833039a235407c80212d561ce436b814d00e6223200cc1fd004e12ac21d8021005600640ee883311820d04b8c888d04f2218408a92cf100e041c0398e8883bb0e14412843b01f2077440f881b2e3209e440893d10fc90776010802b073e00641d281dd06825c6408a8c2303fa182c01341dd81f21a2434b8e4f03fa009c21d80211176048c97d884904f207643f981dd247d1fa60e697072acd1bb68239049082e412a214c0f9004207f4976877f08511b7e2189256887707f401382a9004200ac1cf8019074a046430586151845077630792cf087503e6376880b03ba236444886df004207f4727933f126220dc4a185ef025203e436a86d70e461ce43f483048ddb030c96786ec8fd3083c455879510491bb637681fd2d2612ac72788910dbe00844988943106e17bc094931101f2209436a88ab0e465bba376c1dd11b11b9e01081fd07411b7e03788910dbe247441b81fd2d2612ac4a181cf1c9e077460a87b5004200ac1cf8019074a182c30a96d11846052408a86d710fe1e6caee894a8dbf20dc039880a887700ac1cf8019074a0464b6743a18d1a24320eec1dd067e0bdc19e83a1074a47940fe8837126223140918027004207f425589430212572c98041dd87420e948f2802103fa20b40ee88371262048c25589430d1a4bb497d84d709b22194714893a8853135c40141dd8dbe0bda0a9c5ef12290086010801902a612ac650969282a707740a981fd10661f9441b970108621a243ce928f0f7a206c21488290b3616d20eed33f114e1ed40a981fd106620a441b868d03aa10ac98f41818d2e077491f415382a64cfc21d832104ea09e497782f706560cd40c0888510ee22342ff835b0a1e06b441e888b27fa13dc4414153a59e5a4c25584a908760c841d281530dce0bdc19a8877110e22341ad850f107a222c8ea835d11291b9e1c286df8d2e20943734529834a48fa0a9c3210302209417b8ca302a50606195833510e5054e21d889f095612a40fe88b903020cb446688d30fee226c4268515024601cc0558153020e4eea0c0c8b9113e07f443b87ed110e2234439886d107a145409180ab02a6139c0838cd30d4e1e8c36a86df0a52051c0668180890b19bc329443b890a0cac19a8873090a0cc419a8321087621c4712828d035a1f8221dc48506620cd41a2843b10e11b9e91f81a525de17fa242c32105ee1a5caab84848bff17d418e454f8d0a14aa242c3210bfe0bdc1d283a319d607f4015839f003204542a79297125e141c3768485020e40247f4845f0c164b72242c1fd0056006408a85ff074a0e8c67582f7252e141c3768697247e07740e0882510d2210442e88610fd25774254879b0f2e21643c09251086e048c242865f0bde1f6c426820d1211153e19085ff05ee0e941d18ceb0742153c8f286e7066600ac00c81150bfe0bdc1d283a319d64a5c28388168dcf232c42488bd11761b9c94b88c08a9f153c19085ff0bd200ac00c8115104a00841cf83a50546086c7d088b1064e0bd44248b5b020e3ef2458c3210bfe)) (q (ReplayFast.packedGroup 6 0x952321c7f90fce18661af87e50fe10f26344825b0b3a0f242878385000e160c2ca96f5097221540bf86de8a1f143c0f9800703de09542ca88f08a1f07d40f9800725ca07bc12a85951016215217ec25b04ae0bf2271c59510a912e647882790ffd0f260ea81d30392214413c87e684a31f94461414f91d2217c1af8836800f001c372814f0c8621ea0a7c0070dca053c0ba884e829f094425c814f07ae001c37284e3121623b443386390b3e0f244a48583127a251412d859d09b2206c495964d077624cc287883889c712e4128814f07ae001c372884f0b3e0f2431c85830c32240c271861f04b6241c2ce96f5085623dcaac83cb2c9918661ae88e711d2136c30c461f9062240c0e78822897307bc0f9854d0b2e09520a7c61f029d0f260ed81ef004a15340f982552732165c98c84fd102e199c9f780db079212e230fd33f04a112e61e78dab0b81053e003814f105a053c372884f04b6095c30f84d704f64ff40b3871b06ba12e238dc8ed09b6239a30fc14f0c861b9412d825704f61b9442781ef0a9a07cc12a85970b3e18641ae8359127a187c463464391260d7443a461f86ba187c9a287910e7e1e5427f88da8c33208419a85b389424bb20a7c6e5109e096c0fa81ef0a9a07cc48588df120618741b0868509c622d412a85830056165c483859d0b3e23fc9a2878b0f1a1e1c36b87bd0fae16cc321842b0bb223dc17782e92ab203fc190806f104612840a7459f82ce13dc9fe44e384b6095c26b84db11fe059c25b44b989b224f2015c02b04b512de9fe827a84a3096c372802b84ae09ea003c6e503ea07cc0158351069e1fbc30c866302a2068c0b282511216224c46d893d10ce0ca40e3800709c612e425b44e38f221cfcb558948800f07cc0f7800704a912e626b84dd0a6e2512003c25111261fbc46d81f503e60d3c0b2886707ae096c10786e5121607bc0f88365000e406c799817f105e423c360880d0df25284844400784a21b9448581f503e60d3c0b2886706ca231c1a288930fde236c1eb825b041e0ca40f8929f0ada023c38886c1000e12e44178f351e6e3d0c66f82e31e2512e60f781f11e4a407c816817905c63e22003c345253e47ac378870f0e421c4436082510dca07d444987ef11b60f5c12d820f03de07c425c901d1e4a001c3e444b983ea07c43d0800700763cd2128c6e503ea07cc1a781650fe61fbc40484e310a20ca412d802b10b6083c0d1815106a2198c30c834503de095425c83d704a214dc42f84db0f2a1cdc99b44b990a20d9c42281f503de07c40f984b91e4a3cd47998f3b101e3cdc2b6808f0e1e47ac66f87210de23c4c1718f43000e1e8225cc85106ce096c42d81f503e207cc40f8835007620ec845909301164aa429e859f19de026c25c87db0e361e4241dc03b03e207cc94f808d1076423c4069089287a528241dc4df10b520d60f781f103e6406c94f9022903f216c0f781f10e221b0440f880d105e137c815481f8e221b0440f882f80761f2240fc1ef03e207cc80d874b2041203600b91e88e9700f4a1444e384b61b940fa81f3069e05943f987ef1012083c1a8861900560d140f781f106d223fc271880d04aa1d2c128881f2036408c792929f11e21c4420386c1204200f43e4481f86d607d40f881f3103e3cd47998f3b101e15b404791eb19be1bc478994a129fa3ce240fc36904b600ec3e489070d82167434186f90f423162407c1f103e63ccc94f8f3a8f93096c12b81f103e609ec0619457013a02348454251803215442a682508e9707cc1b481ef005623fc271836b04b607d41a781650fe61fbc404820f068a07c4847902b1e82022c01d880f0de21be48f586c10e964aa43e4859f0f1a1c5c3ed809c901f07bc0f8902b035e068c12d8257294242a41e880db04f520360f981ef10912026467836910951fce43d836910751b9613c86e48fdf07d40f881f306a20d3c33695cc8dcb096c0fa81f11966207c42086e5101a25240e984310d124a3cb80883900e6127c6478933177a236a372c8410fde32cc40f880f10121b9449c802b11d61f941b088c28dcb074c12d80ab0a2207d40f887e5106a230c03983330dca3aac1c3820f11ad1b96461883504b60dec0fa802903de005c306833f298e235c07f811302421b943f9815f11d5203e659881f1082203c3f2883c901f096c34281d308624a3c942936127e2135c12d80ab0b3a07bc0f982550b0616cc3e086cb271e20bc407884d83b24e1a420ccb3103e096c0f781f30fd6223c44981d30b3a10c4420887506c620ec0ec884d10925bd2426c4d709b64e1c44448498b060952420c43104b607d40f984af25224d8441d483f841e48e497a822c907b07d40f987f106c20dac3fc84af0fcd207e4a2881f106f1f9445f481f83ea07cc1b0836b11d212bc42f4803844e40a23f2d71903ea07bc1a08e6f05cd13fe19e81f503e20e1a21dc32103ea07bca49425b84b610ec3f2827310f5096e12d87e508760d6c1ae8893107622040f881f30a0226bc4a3425b8fca10ec12d88748877207c21d84ff0fca200c419c917121e10ac48d443b8fca09d400f81ef03e2005c21d8085213520a6056932488770c843f2881f09fe200c139843b1012249c4a08907106a02b43468806887713fc3f28803122e243c21d88f0903f1f94139881e904b40f482582af1f21) (q (ReplayFast.packedGroup 6 0xb3c6a892e71a312226436851b0a3a22046d392631baa222468c81b3037a06e40d5860b111b115c6eb488990da22046d385cb03ea0aa433881b32a160d542f482470031220643682b7056a0acc444860d11023462444cd451bca49bc6ba486d85560aa4436820b002a222433881b3049a0d54a7a926d0582344a444c2c310da0aa497382c11a8921b644688930c1621b44444893911a0c8433881b9036619dc44996070636172ca8593a90aa521b644692c510da225c44c82bf1129226611382231aca32ac23e83cb1ab1225e436832f06660c84334851d035648fc52c48959aca11f4a8e486d90da223615f889490db182c190886d01fe2232436c3210cee06e443696070636172c2a9867103660afc68593a92a1521b644b92c50a3a147c449889925e64b1c4368d391a62348c654847d02862832436c897112622649638321258a14741628d691aca5474436847d1419226668782c51a91225e190888d064219dc0dc820d063a0afc4498895858635d2449c321239a54d41558d4c912303344a6488f911e010401b8ca8911f347c0198cb6911b223416582bf1a3122366a882c11a1508ce5948b2304662caa445c3271801220e0de81b9035606cc44148899ad20b1469c4887a9f60ffa442c47d245521ce06689d690e3146c28e887124c621cc69848839bae331409e8d38910349b46a848778c1a21b468c8143195121b609f81411961195643b84d70ce219a432a886d0b2a21de43b85190a3607f444084d909be2c22440c51b0a3207f458284e5160121fe72b95031c3921ee27289e290db21b443bc4d7035606cc0c648758936128453248739cae0b446b2487190e2351468582bb1a2521c6aa48dbf057235d2436c51b10da21be27384d915d121b628c951115d521ae33a86670b46217430b4869a7ca27c41ae89f290cf17bcaf146e786761b9cb13831b0cc614a2432c6970a52039a431c58f1019218624c88610856126c6568a7c90c3126424d8cad14dd21762f185528ad703bc16e811887b315b41ec856a90b7532c15345f78bee04b4248485985a23eea428c5f30c2d213e80791b91fd116d634485b48c63167401344458c521114abc418989ee059c0c4406580d201920b8c1710c625822425c1710c624fe422583528313075c0c44849854a46f2422c0bf005921060cf814c907b091c2a9483b8862074c9824839885e56b22fbc48f278a17dc15148378c4a194241ac2bf040120ce026940e906307c430391ff0b8a15f42a9482f85b6506ca7a482d8066526a10ac6ff042904c60988152803300646c44823803236e2410c0192e35207e00c89d48d4b0064352481d8032399240bc0191735003600c800c902b00649c4480f8032593a406c0192e39202e00c8dda901300649a547ff80325ca23fdc0192ab51fe600c93ae8feb0064ab947f380324fd2147c019051d1fc600c92aa8fdf00649d347d380321f4a3f6c01924ed1fae00c92648fcf006492447e5803247ca3ebc01923ad1f2600c91d8805b006401645538032154a3d0c40529991e56091868d1cd900a6014801702310496092840c8eff13442e0471f83621c7a11ac4a104690e7e233839e8eb7155c3ad42d7870a0b5a3a2c6971c2d0a1e15b82868e6f07543bf455189525c420fcc55103f11c9e19e8e248e37174463947198d2e1d1238ac1d516d11b96253945a82d7100c6c5407d82d601f236fc68d297118e62d18d1c8c3f03bc6094003800634a230cc0031bdd17b60018cba8bd7000c71d44e38006358225cc00319e110ee0018e408793000c70f4349800638c2180c0031c850bfe0018e0c85fb000c71b427f8032095c12d92f0846b070c97c42338b3657520fcc5f9241d058623796e8829f0d64b42412782c259aa092c41309ee0ffa015c06f045d001e0a781270056001c0f781f304aa16542c180c303ea4b9412d88e30972246c1ac859d256e049445b414f805607e400381ef03e6053c12a859504f207d4972931311e2238c1ac88b7029620cc0fdc0b70e0107e600c800703de07cc0a782550b2a15442a691c7277a079627c93fc824f053c015800704f24c4c30f41258876001a015c02b024a096c0fa81f3000e4b940a781d90d26095c51288e2824b00ac3f28007029e00ac72f82fd024a223c09388fb11ad049e12d81f503de07c409341258056001c0a78e5f05fa096c0fa81ef03e204943f587ed0fea049e13f820f203a0b343069096824b096c0a78257000e00ac0ec869305fa28940a7800703b2327409288fb11a1049600c825b015615442a693bd000e053c72f832104fe0bfc440827f04b60dec0fa81ef03ca07c40f9820f247235ec843901d21261c5438c823504660d240fd81f907361c940d08301024e04942f685eb24e50bfe12d80ab000e053c72f8321032a072c40a820f24721c9c17f42fd84b61fc405588c3000e053c0158e5f064221bc3f683c9115d053e31c814f09c6001a0a7c14f05fa07d40f9800725ca1fe430c87fa829f4cfc0a742fd829e32cc17e46438d224d9a1e4d2390e2a1c9412d886f041e030c00f8017010a20741e483472ca9143e0018d988793096c0f881f3041e01cc7544251800636c20a7c1f503e6001c972850f029e143c13c81f503e6001c9728251079210c432142518a1e07d40f9800725ca23ac431835f04a10f260f981ef0792) (ReplayFast.packedGroup 6 0x395ca748dbf05121d0cac2846d1aea399c98b861505d50a2606f85190a3e08141e58e1d082e038434e871d0e9e54942a18d8f112e0a22338d2c510e239422a1c5450a8619c2438c6550762193407f8870912f0bcc96347a18a364b14710467187be00241db451f88ee1dc228dc6550762146c28f8e710f4238ba28ece67258a392a28cc519111a38e228cc51d0a3211f47198771258a536472284771a55147610283cb1c1d146628c8771074e22842299279258a34c417186711ba9146607085190a3a226c40fc4a117bd1dc640f8770912305e404d47718ee237f4446c3d3040921b697f803b1a191dc63b888a08a8f15842a34771903e182c4368d1f103e37f49628df7040a0f2c6f5847d0c1a3714338c6690356183491f86710a3a06cc3b8889b14b20b742f3835310ef29fc1ae8a4c8ee3146428e84a10ee2316a436c81f0c1649e46fe481f87a20816102886d196e207c652486d90ee21b419086690cee185c1028877198a4b142298cc0903f081440f80e10caa0ec4a838407199632f419b8401197121de3058205199e0f3465b887729b211dc6544877913a0816436881f04520384a21888d1be2207c436822901c2510c44688771c16157410280cd19d9081607082052d82015c6c1488d879a19dc43683210cd2185c43bc877103e038432a83b1111a541c20384010c1639847138cfd066e38e2446c86d103e08a4070944310ee182c6fe4877903e21b40a182290356195428c81bd0a3e036cad28a0f141655544a7481f90da207c65588771ad2050c44688a508a635541e28d591ac611f4a73488d903e21dc6b4886d0642223422b8d6490ef207c655886d0caa0ec40de81ab0a3e21dc09e8891078653cc6ac8cd901b63574a778d629123355430584771ae921de40f88a50c160f3444b8d7490db21dc30a886c90ef21dc4488dfd1c72331440f8d69006a038432a83b10a36147c67e80cd113e389ca84840107f23984043809d28464bfa44fc0e10caa0ec419b8e61080e541a448ccc5103e35a407083a707aa0ebca8b8225288521de4368877112218346674891912211bc6544891a9b21154660487790ee21b243fc26304a921de448881f10ee18346ba487790ee038432a83b110fe0b8c45094f329fa39147178d09066e39c243fc89f027e115c93c94d50caa0ec4a7981bd0356147c306887f1c5e391406d94ee913f18346a24891903e038432a83b10a3a146c448845508de53cc452889f19aa34c46958d2708920cdc00a91e91a7d227e0708655113e0ec2452cd6529b2342a43bc60d10ee228693c88911c16351422994d91cad224693c846b08aa546468f487790ee038432a83b1037a06ac28f83c51122387472294f31c5e342406d8417019a266a448c0e10caa0ec422a846f29e6224444fd4d929fa38cc7288e21066e33da448c5190a3a147c6918d2b1a4e226c20b84a1111f12746414877903e35d443b8d0b29b211546b24877903e038428c851f027e28bc51a8a370856358a436c86d037a06e40d581b310ee37141e68dd7111a115c6ea488d8cd219dc962861690ef11846ea92c508ee3792436c1bd037206ac0d98d1910da375c68c94d91baa182c1e68de508be3712436d4d91baa207c6a8886d08a63712436c0e10caa0ec4a7994fd1b9a377c67383371ba1207e40f92e71119207e44682d90cd206ac436923f0caa0ec4a6c867710ee19c42eb8617079a07bc0de85190a36207c283850302ea208c06d840d07ae53e413d8257113a223c44894d7113e117c6d68e0528f6365a44fce331ca2597c6cd489d999e330422f8cb6912300dc0188cec911f39147388d092cbe5532446c877110719a432a83b10ce221c4328859529a521de43681bd037206ac0d992c51106375443b82e50c16223468c4877910621b40de81b9035606cc3058dd7113649b443b48838c16224444792c510da392c44e926d11052276070851d0a3628cc21b8a309123223c43682e50c16220c69c8cc5035606f40d9818719fa036c71c81791121223e32a83b10a3206ac0d9851b111e050c936889b0bce550a44dc0e10a32147451a8895893628c2447d26d258a330422b8ca8910316542834871835619541d885190366146caa1486da4de19541d886710cd214640d581b30a36094c0c3860d2a81046e112820281c30384306886c81c3038444082a90caa0ec4438888f1aea36fc1658d4501de226c7338d09275a333c44a889d023605d42298e0b29fa39c47228559019a56d244ec04d08a6382a44ac88f01c235d41658d45110236fc43682a90ce206cc11288951b1d226e30a886c9133017ca4f488f90e20384166888f112f117c6aa4895860e0874aa393c6911f0b341678d0b1102353407782a927ad21c607088711aca0b3472b4871886a4b14a6c887081c3220444a80e1258a0e76a748dbe81c322544368881111e36fc6d9953b195e21b493788811a2600cc070839d05524a741058dad002249d46708daf02f2015c44b824d1b21223e44a886d24de0aa433881b3049a0d5498b929d0416223c008801524ea53d470e8d451cae34246d18ccf1c160e6402b80e102f2225e60786b90e952256436926f0a3a146c44b92631129225e44082cf1a25225616782a910da49bc94e8d1f08be34c2449c2531a7d22262ad863d2b0e525ca99486d90da0aa44448de5059a)))) (q (q (ReplayFast.packedGroup 6 0x18ca676c3810fae00b40de80f7063d04d609a81bc9173205c45c4445880a1114b754ce796ae0cb46024ce590e22172670ca0f16a60cac59c4b9da676493c9358b9c99bf288c1078a4299bb081408a491b8762246a66cc20f015d335627384e5153d31ee4378c7b09c22baa667cded1695332e28385c0998b0dfc0de4cc1800e00643284b0589b22c1265fc3ff0986104a65ec095102e0ffa65dd02920ca41a465cc56d011e105ca3e9524996f001c0164b1397a64bb45df45a196962d745ac85a1162532c677e822920e532be049802c9957141441b850c896b136c25a49fd90d227f2654c5c50b9e0bba652c5d305d1247e1e6840a91d3247c47482c72009328649c831a993b185c47086750b02203264bc8cd13ed110eabf8443174124964548924991f57ac4f5810b1429320e2ad855f27b642121abc357129318ac4a44c739276405a051c0a3037d2c0ea9384e909b62c0a62cc6750cce185a60ac679036e12525ecc66d17b1304e274967c97b3160449c4135803604d25cec06507812e6e33b92b887cf0f9c3804b8599ca480a5b4c939037d2d6e031822095d3414c81c82bd1f192a0e284802c92fb253c195897c94fb0cac59e45f7832217da537c47308ee420a526c473113528ce44d847725b9222e5e3888b14b928c62b8862b0aa528be66e8552941b13a455942b99b7a0ae4afa908093e311dc7c241b983721284b4a49d589be31824d7c4d909ca319243dc4d910f5252e0e78956929318bc2a949478d4a58724a2c4bb29ed250e2868b0b081925064a0847308ea449a4a0d12308ee454a49fc4711fb124f623b847522e924ee236846f08d245ea49cc5f90aa524de352881709a524ce2bd81be8c1334dc8bb46018c0218240df4135804604d2498c5cf239d24be00387e71257179c493c68f0ca1249611088150fae06f2416c6b71059247e4748f90923b0a4c016491b826a06f214ec29d0aa5245e4068372890758643fa448181de00b20cdc79b0f2e1e043c38481090619740cd44b58c36153c3cd87970f021e1c241819b833612d248ac05b2bbd2446488895102162532488c107021225a2487d2af28ad2436352871e9217205c2684909901a241e0a583729207026401648ff848e160247bc17d0c822afa478c66f11db175c3f848eb81e604d2474c2c5059241d20ffd43d03fd239e320863f235123960bd85592b69238e39886be91bf15642ae901889231f2424848dd807652d246dc6790cd6185a46cd457181e1ae246bc5cf054523565c68c532cce3002265c4cb0e3f15ec1ff44c989921c7a2c4c6410b11234e8cc910521c60a2c8c548d1a16e190485a48cfa0e6190483845e58652083c2f248cd8d4a134a051c6a50145232e046886c9193105cb8648c7902e0fac04c42b99b7a0b4415c9112918b231416282ad1f8123167e982b921dd230e793905102f63e32460c8c11f46088c7eb48c185720b1487848bf82da22f60b4802c917713441ff48b9812a0ff245bd11d02823f8a45ac7f301b522c6a659674915f01cc0e58335269a20622f2c22d0bca4c02456c81d2bdd1b9e14686e68aeb4b5c2ba840c915709fc13848a980ce018c0de48a7835e49548e385a3084d2296215896090e700dc43948a19832112a44fc02302312276249812d0231195602286549137226c44e900d08e23f9244ec45908b63fb244dd6af202d225e04981bc9127076496c488d8fa6165a070c0e1111a050c09f8f8c911b3a6c0a08e8281c34894751406581c20192444c0e1274520c60708830910703846b5487181c23702262c0e109891fbe07088c88c97038432547a581c21e923f6c0e127351f9607091f684d3038413447a181c24e720bbc0e102ed1dc607096b08cff0384ab5467781c25c8a2e2c0e10b8919c607096248cd30384b93465581c247ea059c0e10165173e07085ce8a8703849f140f581c203d228fc0e10fdd146e07093a48a330384541446181c24dba1d8c0e125290e76070927086e703843f642e581c247fa144c0e10fc9081607091f0837f038433f41bd81c206fa051c0e12e46028a0dcca5d093629620d9d53f09425bda0d5c80d0c2d038628d80e1111a0ec2070c20505120f2c3b883a7262e0384691888d05ca228470a40e1840a0a24230931706e61dc401e92830e8e1eb407081ab1a260b6c4448d448357038428f8205262e223416c8db681c3147c1ce877108c200f41b992830e861c7410280e1037a06e40d581b3170a0bcc9638519111a49bc6818d868a330a2428c860b1a710e761ce888329b22234725451f8ee20e9c4508453073914660f6877108c200f41b9851925061d0c3ad855705120e5c6938d0f1a8a53e42b085bd289e344228ec05f268609d469643738a36081433486770a3a223428f8d6f06e64c5a28fc88d0a36094c1d843df8a820f7a28ec51b0512224c685451b8ee2157c230803d01c25112230c2890ee20e9c66a94d929b6535c67e860b1a110ec61448771114a114c6b4439d85124b149368d3085131dc4230851f0ee20e9c144860b24f21472144c51b0ee201041d892830e86147c7178e5705120e7228dc77100820ec4941874d0d86147c1eb85432a9a146c6844543a9f21dc402083b125061d3436192c51b3633dc28dc08b190d0ec628f86550762150c28d87a1258a542472845438a3e03fc3b882050ce2) (q (ReplayFast.packedGroup 6 0x28ce0118119000e33441d2831f089233dc1f58a329b8b3864830452d871637142964e19a0b6115482c4bcf93322efc5168bcf17a63864590487590ea31dc24e8a6882db0c24079830b037a00b4438816d037d32be18480f3195e06f23dfd16b22ba435c3df8fe29cdf41c4800918d21ca1efc8d343e587ca154a736c957085a295a6d7c1ad1b5d3576111935499eb154c12382a699db22942188cf4993717d46764c8b8d4a134259acce12b5210ac59a4bd98cea2f62526c2a52c3219fa4f3c9e7193610b464540f381e6357245dc2a71b1a152445d4a3395662f5c1b18bb4913728cc44d84751499280e5018323140d39a65008a0506c2284a6e5c3331b95399e2508a129ccb26844a8849f1339394e7298e648ad356042a48568899313243f74e65945a0cd45df4cc5aca2172c07b80f3198a0a8251ec93307f915ee199832f064a28f22bbc5770af60e72730ca5714be10ac52e4e5b8032141a72bc50d08961342648cc591921394e199832f14a939462f48e4fac321712499c57712653936283841298df25ec5958431165127264e48c6e9c1758b47054e4b8e3e55d43344e478ff636aa722c4bb089131c62b3890e939327244e8842d18e1390e2128bda9c832d645af842f130538ee5e68bd508562f4a5edcbdb2e56266c21589a09c73075c96c4e37856e0b3481e4e3584b2165a591c66904411eee5468b2316561eec5944e338b3a57b2718c00706e538be22483a4914b258c452895a9c57127c4ee481f893a207a714cf9120ea11dc82b4e27884610849ee81a7036a5912712c6d70fed38862be85790c01387e6b28431085659bc4de4e1d92b229ac2188a689c2f0e042fa88709c2b2f544cc843117a5383e8cc91a308c63ffa6f6c0431bd93836347865296d30e045b44a839eee05e48004a47866a0ca452344d3902e134c04c8a829c171e3c0df43f987f60fe42a4885a9c0f3e040bc900e9c0b052cb3f4e038b2224e46fe4e01a2c6116c8b54dfd8296192a552d62d154a06fa6fbc4f9031d29f653e8ce686970d2ca3582a69be3090c2a9428f8bea0a3a2bac5490ae937be42e8c5899230f2c6d54b8f99222e3c5424c91893a32426f6c03b007e3c6a637c9cf18de10bc63e4deb82ca34f26f2c6211255375e6eb94509bbf07342144ddba43254126ebc5cd29ed251620689450825204640884129bab11648d74b3594162cd41958b4c9ba30d745a24dcd940a0d745094dc5885630825a4c5ff16672d245994a6fa88e11c484041019276511c0808a6f1f31370e4fe84a12d1d2fce5f9835b158937060d4818696cb45d4a23907c960f10c42178c3095ef55fc411497795ee25dc2168b0696c74594a23906e907356bc5b295af10722d8a6dfc7fb084d36f65af898308622d7236ec03d0db936e65768ae508562baa6dbc5490b2d36ce00a92ca9887310ca23893a9b632f3c0918a2c8f2b2efc5e78bd30f2a28b26d7c1a5030d2c0e2908b0291230b2c448427d839a09f2006c007001936460e18d90927b11bc49e488d8ae222326d6c0b101b5369e02595309ab318ac6ac4da3839248ca432c33f10c9366e217932280fb18a403e4d999b8601fa4ebc03713ad10e61cd84389b2f127470340d582ca035213ec59d04f93646091971e9037166c40d4d8f8bf6569a338c56f0ce11fe600387f8851f581c147477f880a24343bf4b8b97162d2c1078bfc9a7743ac8c390bd233e32e48ca4b9997322aa41b18b88853b0b2c1668fdc82d305a414e4c7388ca31ca49dcd8f127634ea6c7d17522f211d47f34d89a1b2457c8539157197245926c2cd851f9a115c88f4811902210326c3c2472bf932ee81a8cbb20dd31ce2358c729b0b114c2368fd491d323a4a034d69a23a3f4c23b9140997f32fc20640fd8b9603f25a4d22d169135966b28d6906ce0da455d4d83859a0adc8204d7b9aea29745e3833316a535d66ba8331065e283a6baca35066a2ca2115c7390e0a08aa6b7c31b2c0e1f5a650cca103e20c5a526c45d149a45ca6b5c363152d08de1e382369ad32f1c1b58ade9acb2c24634836517d92026b0388089ac719dc249488b9116358c51a83231485358e19583311759358600c8616853b001c14e83549abb03dc0de4d2d866a21a46964d59852a0d426aad12122563d6c8a6913b0eb644ca5a4ca55065228fa3f9c0070fe52a465a48a9099cf339c5304d2d866a34b45294a7d94fa284a569cad31aaa2f1c1af8c249aab557c1b28bb895a72b7caaf8ad29693564c1b4835b16912a4654f8a91152535366a68c489aa3340c1a84d4d98fe0da45754c2986d231fa41bc657106e141214ec247053a0d4a0eec1dd1765053e0a78c289a93514465392d69a8b1f242494d3f839e295269ec093049534e660f8ad91a630d8c6264a33a5ba28cc974889a8fdf03d43f74d2d86b627f2695c4e509ce2bba694cc4d14aa2b64342937c9a4f3bec09e90009a4b599414f40fd8b9203f2691c09507f1347e31e8efe9a3b083c84e4d19866a0e82689c10f022200b2688c1d701b5343e99d93fc9a1b5a5c2ff48eb835a23ac3d282ee9a1749a47664d098452088c7574d03852a0a641a14d0183be036a49bc3bf126d33f640b84ce99ef06b404c87d682db06b40b685d3063d33c604a891a99df20543d24cd188960e92587c35502d2235c1a8416f961e33420b6c16f02da) (ReplayFast.packedGroup 6 0x2fee922801d17f529062158a4097e7474cad5807e920f181c2fe89069733171c32285e8960b3b64112909e920f0dcc2e285e891db084410e480390063a8a339c0f706a914b615f82c32101134e3fd8420837759fc134400d82da094c0fb8321001a0e040d4866b037619f4339926f068624ac30a91fd0a5a0f2c21381a90362061c33581a923fa58d41bf806f2a5634ac269452d835206c40c3963506fe19f40dd806f07960f44213841309ae134ea958ad515221b7c11787090e0e1e7c39d852c801b0f4400643f983fa1394582400d82da011c006833d041505ce5dc835d17d900360b6804707f20364040834305be003416986152c8209d406b824d04a607bc19086130c0a241c41588ed102e1a940df8b9909a615dc286855309a210fc0b94b99ac261032476c00d2c8201bc726952b15222e6469485e517e520ae4a4835087f30f440b68047010a017403083d300fe016c96a8783049a54ec12981f703de0c8498b82d305be24bc309860504f64f74138866f0fe20d442eb882b1c1636cc0378449188613ccb2083f91522070411787070e765aac69c484fa7ba09ea415cdb30f0610342098e4504f64f7413884c111d905b6306816d07020d0c154882b04aa514c1e883cb000a511c66b8d5f1aae35b43ad8d5a905705b41c1838104f6030c1a182a9049e0f4400294471056156c6b8482b800a511c66b86dd1a9520068dc882b08d22002415d1b91056213a38fcc7312751306209840d09821c7a6e1c26b063d30be9ee85c095df30bc626835b15dd36c663584db18c53626612836118d130b63b883a487f754ac56a8eab085630d46e1416d8c1a05b21fccc2d18960d74640416d82da36cc1fc834304f60fec34a84ab2c8206941e8952107963ab40038db0997732ec6c44db18bea33441d2831f1e6611221fdc3d107f5310e20688751392378a1fdc3f90796184c0b6827b27ba310c1a187831b620fec79d8e4a9b630fe41e5861302da548462183431d5a36cc6d84f3b84aa104c13384c10cd136c613d8255081a08fc1338bcf0cfe37ca67ac6852a352f3e6d88bce98870f2c1fc83431d5a05b46d983d107a6310ca908e1b0ce233d42cb84f11c5d3ce6166968299eb386c2778e2e99770e5465d4c4387f205b4003861307a60f441e5827b27ba093c2c183431d5a36cc3c1832119ea530cb75890d080a4eb4a658669031e1664b1a8a33074a48a46f98c4299eb05b41fc834307963ab413d83d107a654849ee8257049e334467a4f3380be09ac3528b2299eb37cc3dfcbdb0f7d0fe61fc816d1b661e0c00383cb067a12a42f994c12bde09ec02286131e66095467a82ee9e6719c4b104f2793ca0d744da4c2b989230ac1ae8c7e9cdb39b452e4f139f265b221fcc16d1e4e0fe23bfc9bb085e31121fcc3f902da1dfc34782ef259a001c7898de58fce194a3bfc3d1079605b43bf827b27ba0fe46f282a9139221d44f383d314de45921fdc57707f537962868f1305dd0fe619e8f330d1e05b46d986210ca6379416a877f0f060f2c13d824f27ba0fe413d8257049e0aa4b3b89c90f7d3cde13f879899d752c46758629054d3cce1e8844b079605b43bf8f3305aa226a79ac8710b2d3cce13d93dd067a36cc3c194b30a06112cabd82a70a92174c1fd84d48eff05b43bf8f278956084c96682ef09560f446684d899b12511c65d4f25aa562b54218896c8eff0f443bf82d507a6334267accf504ce173a3dfce29288e1efa3bfc2ef1e4a0aa41e9877e93cf459ca23907093b3279c4ec89e5085e32224ecc42b086227623bfc16d259a4b841e8877e9a87126c2508a7e9927324c24e8a868eff0f2c0b6827b27ba1e0c00383210826170420586130b06164c41181670efe39c42dc83b10b3207045198b6514de416c8bc8f631a8618fc2ae8d7c9e4b05b417792cd1e2701140c28183111105ce07a817312353abe23484672009348e40b8d229d5b12a49e24eab9d0610ac36c4e838942295a657cc0118c2316c0988c2491d72bf424e89f890c312844304795895201fa0b6c0830102036406b80071d5623ac1a185f5195e1e540de87d7012e23ac1a18083000e036406b80811d5617d46578795037a04ac741816c8f2b06b43ba831e82db020475580d701b2020c00388eb068632bc32a8df30796108c99f816d064201bc0de81331d5a1e52475c27511d539c633b855291d70f2c04080d901ae3aac04180071ce200b404981bd067a23ac25494c1012e108c12486130aa616a433b4ead87a21032350c6a124553aae0b6825499e345ac15d90f482db093c0418081000e036406b816d001a081401687f9102a0f2c67880989c0b511c6f3d06d08be41d2678c4050ae6165c0f28119299a38146d5416d849e05b261ac3691869326e8cd90e5231a0a2c883416d87a209d40b64a33971e57b40dc416da67e001c041808101b2035c1e583d30ce2184c30293430aa628cc678816d0686165c64d87e71c62194cb788482946753049e296570baa0bbc1a1416d8b2a3aac20593430c0a184c338800719e20d0c32a8c9b2afa0254241846102da37cc5194cf1800e0cf47388cf1005a04542118de705de16a41344cf1800e0cf47388cf100593aae00384050a0e205c04c81bd005a1f5c73883429d53042c08489f49d07046400647959c761e52738c20501e60bba70cc2b321f5))) (q (ReplayFast.packedGroup 6 0x11241358db70b3e09ea4fed18707f2139c27294cb13fa2b5c2508a6f21b20d1c87b4a29844a42f22e8ce3d02ea093c30a839f136a422465d8253064246b42e8916d1b0605cc52484a110ef28a451c835d145505ce0b98bc68ba346b471e818f02ea093c30a839f136a422465d825306420aa416a85d1067a2924250849b1fce30c443b81b89863472c03f91d309121fe48ca89e71d4a3cbc06688a494933c247c090eb22ea41f4976910f0116157c1a3809b280629222e8ce3d031e0b5415491ad01fe05d41278615073e26d48448cbb04a60c8419e917b0ba246e43b4cb751ba22d4a2e8c18f01e2093c4da8b8f258211240dc868b1b6e17442cf87152d564cd4805876919120d7461851b98552472c03f91d30ff2402c4f3919523633a940668f2ea32b511c85482251dcd45ee7848f8121d645d483e8b39221e022c2af8347232a026a71ec24f0c2a0e7c4da90891976094c2c18e3d235a2b5443484a11e123e04875917520fa022c2af88732d4938f61278615073e26d484491ad2a5526d6a65967513690e7e71e839f22f6114c8d851ad800e2a063f38e0c94f729ec27384e51566165455f4a7b957613ac5f6859517a526d61a8834f0ba256ea098ca431502293c0988a7a935b26d44d689e10262276a8b3d19b234e117c8b3518da5da46324c2c27b018222ac41c8599130a0e840e9931516a92ce659c8a0f16e62d4c09087e8a32b01cc527519382ce133a61dc35d09be30ea4eac9d518d146365038a932c222cc28c3d52b299607f4569cb0909be2c02437c6270c4a21bc5694b9f80e62e7a844c341211145fe232846722e741847758225215945c685a8b6508e2429e77290a7044a416a700c9e71c0a38028b6d1712ce94226844838f06fa001c3028de51e6942262c98273071e09e41c6824f04a618541be80070b060cfc406916d22fe06340b391cb238a45cc656918705ee42228c3d08b1c7945ce3b89173099145fe08b8100a2db0df48b68e231be6360c08b82f7031a059c8e591c50ee21fbc8b9d5c100fd45c6a659228a2df532c9e54e6398de2cac594897b161a1674731516d9162226c08b92b1278d458e238845920f51c4e4cc8bd716422f545be8ba70d0602ac3895069a63616c281fd077206a41a4145903e9977003465d8539095632ea8aed61919511bfe37f8216a2a30b341658fb91fea3fec65c8fa6a29343d48ae828b22c505b61a0816ca20f19c42cb50e1807a3caa5c1cb83134a2fbc5f691ef176142d6840944722f138de71b96589b07360c84182b32229388e85a82b71c4542d688982b3210125d64bb8975085e2bd2517c66d0cea19e45175093a7ba474c0604cbb84a605b419f8cbaa11f03048e98658a11729bc8bc906588b645b2458c8b11b1936465d68bdf146a2aec2f78d909ccb10c424d84a112b9332e5c78e65103e10c451a4cbba0ca09cca0682790f0636cc1a09521071e0df400383d30796181430686710aa609e41299087199632ec449818f28160a7c2028df308462f6a665d08b1c2932ee139827906fa001c12782530b0616546658cbb211737cc0c883a49977001c1d285d51976251c283810099770e9422483e31bd232ec26b9089971e399440f8c9f1469421e8438f399e7241d41678f90a10f2d8c7149447210b45ac2378fe29997120c6658629037d4196129816c9c3f27645ed8e1f06d625da82ccc492d522baa26ac6a509a9412688e845f2271411e1a78a90a08313ac54d502f938e13a44b74dff9a5637fc63f446188c220f4758502d8fce1942815d0d721c243a2814c4e725d9225e04888969d63118475849cd81de19fa4e5c32d15851a7e4e989b11356272c34f89cc969306945a44f319e62511c7b4502398465b3c1138fa0a0432ce45948327141d40765a9836716e9406e5ab83a116e9405eade91550c7e45425f8d017066a0cb45f8501794920ca451d497f931626041ae897e8c670d34319497d92fa26023d7cd790f5d3c7e0e9854e994b32947d149f193e23c7a805cf27138525064b3898b06c625fa10ac2152a0924fe4a08fcd127e3f7267bc1b519ed40262e785c505d53fde15b82cf1f753fc60e981c912993fa69348e9c9acf4474a21904a923b411c817904b203e32e48244245848a24741a84293848a0d441498355005a06b40d7806c854f0a9c6c68d669fcf37345034fe5870e280a3f1c7e32e29358e2a9881d1ac53a6633b8446855b0ab416382b11d310ab676582ad1d4d3f565968a8d06c62c727d1c2e928c60bc2501c57b1406505a7cec6a50a0d3e4e8909355209d339e2ab887290d321a44fe8a6106b6294a53eced3027e3f4a523cce7148e29f2319c57d0c653e2611082708a5b14b49104f6383e6352c42e89069e8316a40df4f3ba09e511c8904f33a19e49ec7ab4d5b9ab63f3423791269cb3200cb62498792720c724c2c989129e261c4c2959f1cb103062d380c104e13ac69b485529d5701cc4e74ccd80223332726d6df1d4d392e49c83189c1717fc1534d6d9ada3a926e5d615043935c66b68ea504463ac26b6c229044e40aa01bc03700823a226adc46b08da3f726abc5531a9715e42be82e49a7322846c64d299d5a2fca684c1af04e1289ead183d49407372c501457b8af634245158329144d342619a832d1749200e684880299af5b848294c738ff607ea621c8a92489) (q (ReplayFast.packedGroup 6 0x3e420a7c1dd05060b5c0a74b9d885610c44de41dd85ae07741414b3996522c94500849f1cc52c562178c5296072294539842f150921162188b02817702ec4224aab8b6e57b4517cbbf15b20d7c60f49739dfe089485c44858cce12124a3cb5d2a1e2d7a028c60d00a1243e1a18dc304f5240e21589728ffb4b2483e478582e6126c5e18bb706ba2f8a3a5d565256d17762ce859b162912fe13c83428887072c3fe412f945e124a028c12f0886014425bc27306850a6e83b845f2101014609784430c2a014429c834280a3185409784431976001c12783d50c2651d4338855300a20a6c64485cf0ba6502c9f08d111556349214dc4b70c2a32ec1ea9475000e19c42a98051088604bc30986050536441c27b8d1b049e094c2c184bf0cde5704241841f0bae55645558770897f001c0ba94750c2608741ea8e71097e240c2ee84150f0a388c3a581b28f0b243c0d98ccb0f09243e73190a7288e40fa2eec21d0bb9240e10e83d50776177627c8e231c6e20e44ec890f0bba5af422990bb044a41ea27ccbdb205638148a444bf83ae5a5c6b18b9c853751d4003891705365704aac8aab09f10146302812f088612dc65d8007049e094c481850d0a0e346ca6586a500fa0e7414f84830bae0ef425f933100a200b2481c4b70c0a184c2218cbb04a6240c028c11700a11d2e487846b0e9640dc821964b20d51d2eac282b30e9a432c7a986c30e95243e8b982b7121d24e65e984a11459225625088948e27385438944f990e2001c127864709f2192c14d937f2b72107c69287710bad240e4388007049e1654325829b0a0a107c20e87fb077a01f440b8902911b06140c181bc853716a4325412f8702110c25b8cbb000e093c14d861507aa19c449c8613128e223406083c100220074097811919a20c7a446d25d04d64bcc6ea8701080a22324a3c381000e480c524826b1ce10a6e1c084431976001c12782530c2a0cfc2fa827b128e0f5499d96970ce2184c2a995a3173a0c7c68185cf0536069c0eb8a4d022e0ef420e8051120529265de8a33a2da480a4a3cd8f136a480a44fc013113d110e1a08442921f3b0c848822520751e1670290572146089477047618702380a251c80f01b5123604c87c888870cf425b8cbb000e093c1298321091a185471e82d51a36181430984430306043c0888d89030a02640168d111ba20f52221c24f000e20ac68d82531c7a379407f82a9199a39ac70c859310460f542dc8a3304f6095c06083c108f6110c4a3802f0a0e14845248a910552429c8b9890f0946415c79480cd1d39128e2ae920b0df21e1425180731dc23b7c73b8eb70ec22b52487c2a91672415481d8f29206215b41a3890e967325b47524a49a88e345c7518f2d16c603347334a3389ae160c061933f26765a5c92785072c6a13545248e710b3228cc73390a71671399ea2390b51d463cb481a855b1c83022c4eb4e199e6a14341c193ed04f53796106822119b6019c6f28ccc9ba309ec1c1806496732ce436f918c9363362c26a448d867a12dc65d8007049e094c19086350b2a1644323868f101a386430a8e3d0aa60b542eb80f107aa399c13d8257070603047188599136213e46f2848d29a126c61ea80070aa635642dc8583199a04541e0802f128e14148fe81c1136239046e849b185523b2468b91731d4a415c81d8f2920623a741a380cd1361345e23594471e623a9c81b9075019a345a764cef91d7b16dcaf6877e9d4b15746be920a9ccf493c6fe4e3d85de22c41d24de5830a379270cc20d19b637f4325826b04f537960c18d89037937568e9821f16d1374654a8b4b2b8e2d7a6c4c80f101609ea2e8c5d11b0532660038de499134f1c8e78c418ba64f824f1c42f18ad26164c2916313c512de25b86151c3514d60d18534987b030413d4c31915609ea56bc677258129be7818ec91d7a0a2c779439f85ee0e7a524c5f3087e21c43fa8d6293c750148304985a10641e482e486f836a36fa3e9d6e31dc6116c7754741a11e09ea17bc2f70e8211c4832474185ee37548bc467f89b213945f445d19c4611942338e1920c112de30a85d1130a4224127832106860e043e9916d060e0e9417b811701de19fc25b84d909ca1d04a658165135e32649fe873713c51d0627284d92a2a174c6db957914de26bc1ac8c3c896f47141a18007049e05cc0b287410fea12da33fc68f1c1a4dfc337867e8fa7093c12987d310de12bc0b984d909ca29245378e2308ca119c25090db21f60d1c5294a6f97962fbc5f48a390b3e128439b89a494932f5c53684a11c4505ce0b988f99b120d9c1ac8c4090df094c08b8df314f51f4e2fa85951c1a21bc3e988f893fb41a4b554947901a251c2a949858ba218544c282d5127611c423296a0930b0aa42e886152112093c12982ef01fe46b44fe810f02220cf456b8a4909ca350c844832104a6093c30a85d101fe27f456b8a491976160c4c2818b1861292607f85d11976094c5248a6f22fe06ca537c615211232ec1298a6e896f09c425b4a498ba242241068cdb19120bdc3098a489913083466d86150ba24224618c2530c2629248454ad7849e0c8412990890c2a17444fe84af239632ec03f91d315ae1394618917f1ccd30c612782530b0626168b88d0f13092b5e537846508ce45fc86d90fb068e2d12537c32122e22ce2524cb9b2582) (ReplayFast.packedGroup 6 0x4ca465284cc9b072f6c5554d45a286452c22d914e83ff462c83781ff1ee931ee8e287ed031d0f9e4d383e683ff02340ff4c41853a1d448de4c39853a56648de4a3194624f825f1d135225a435465c909e934f0ef4796497797f22c1c4d3497587565b62481d16b288641d2246c1ad036a12323bcc97712ea10c43bc417d82fe05f478c477992ee240c4ba4673811650a4952823a83ff00ec0ff42a380261de2150c2a30ce60a82541ce9d15052da67e98f5702f227f655d8abd13fa2a8257fd2ed14692a960778aa495ef47048934aaba096511c88e4aa5ab32310414f4a8189fa063a18dccf7063529be23596dc946705040a18e8c93fb167498a89d5839e3fc24dcc2a3054203dc9594923a132433488d8cb92231243e2fc961491f341248a0429d853a0afc16182c11f310a7614e9053059e3e32478c03d276523360e98996911f223c1618df8914b333492242f5844e0bd244ec1af1f11223e6fc82cd2095216e5188354900f272447447d397823f0c5e4477f8fa64a6a3a5cedd1d9a117c76a4647854605a415046219466483229bc0f3053d0e561ca95f71f29078eae0848e825f078c09784b38956084a242ca39093a2f8a0d4d68712da26e41ad8978825f078c028812f080e0f3470d412f80a20f340d48597025e078c34a8e17068506a60f186910b2204bc12780070b060c842a987e71aa20d0c8fe8b6903821664555412f83c612ac02881e3090a04bc0f1824f0b2e06a4028812f1b6e094c19e84b28a674974979827089e31dfc62544b3a3da00540269688890b101c70d43fd8d160e2c4038739033e38920d4d4cb26d2142c0d18532825f078c255812f00a216548f6801303c61a442c8824f0b060c84491853123fa0ff432381c1034606a4959827b084a0e742cc8ebc825f078c3488595049e094c02892fd23da0bbc00a812f090a194c31096d704f614dc138412f83c612ac097444d8b36167450f412f83c61a44129859500a24bf417784f12cea164400391fd034a04bc12781a3256606a470786470b060c841ce8599089a295424e8c46889b1d2c6f2849d15fe0d6c61c41e38c2a078a1fdc8f9086259e20f1c1e300a212cc0b5824f04a60fec203844d031e09ec12b84251c3e223a257ce431cdd113602883fb0756078c3a88051000e0fec2c9880d0756101c0f184b302d6093c1298583064211348e591c5095e09ec1c18425023220cc4878205113a464c0e086130aa6216c5ed89d91b06388c291884490b738dc4fe4845987606e2226c1e3022d0fee0f18051096605ac12780070b2e36dc97e91ed002a0fec0c7884522da0a941518e0926d211340d7903f139121160c7824f23ea053a1fdc05123da005425985970ae24bf46db967f03c605ac1278253096e2a9415287011be62f6c13d82571272367a0f1c615067a093c12981e305de22c402884b302d61d0413d8257000e216c2038593031e223c42283fb10f735642a9484593b2278479291872996211443d488f9b3e3abc737485b80a205ac12785971b6e27248f68571002a2a0442d818f0899078e02883cd00a2001c97e8593101a0b5402694fd01fe093c259816b067a1d0413d825302da0aa42c181e3021e472c8e284af01322bdc466919311e2001c19086130aa631ec45281b9171e218438a95ed1606166c44748a593b2229453784e518762752537cf81019a29ba63dcc7b13fa1c540dc41e3800e203416a827b07060cf43a082a9064258d40f181151a8a03b4102834f04da184c2a989fd1e4a27624fecc7b037227f45c7409982c6026263dc18b2316438c882867705164662226c44d18f640d2552d40b0a192a062868503116252c2259c4b304f5192eb3889ba896f4f84b0d44b3800e2a0430a8e1900a2001c2c8880d0706192c2d3826b0b321a3c12b8595049e094c19084b709662a9270cc0510b22001c40683830c96169ca7e8257049e094c19082ef2bfa18542ca8591000e203432585990d1e0f14a608aa5939253f42c191e900262a9470c8d9ea0bb4bf4028502ba05611d422d8ffca0ab1284515503f99121c04b0587fa917306bc45c842299131094ad18c88a0771fec38050379f2241b42319074a06b40ac8cd8463200140c653d8e6ea05740148ce845d234d278680791b508c646aa452c9dd11492336a688167119927764ec89e1201654044ee49e190f627821ecc03107b13e9607884909e63467c8d1845b233138665c78e1903713cbe07785d69e5b02ec2134cf199e2415a794c37f053d3c0e40b84d49a8b39acb2b8d4487cf00b405d83e6973b2e744e24f01a0b60acc87b4ef382fe3caa6becd7d040138be00a80451c5d3b860d391fc985f0f1c6174ec9a2b648ac8564537834e14da6f2cde513f5389ea288e26973b2e744e14ea392920d4a74ec17d02fe3c72733cf0d08be3c0271ec0110415386638a92b69c0b04443e4888c9c070b2c1598fc09bcb581452f4c33886210b46194dd5957625a42188abc9b87370c80982b5222527864f284df13c1374685490c308ee3e926e1c2cf056e3f12677c11119dd111e22383a49b1f076c27e92b09aff06349588d3c9ac7112c56b82ee9a4b22346664d17936a2a4265dc30728b1322621180bf2489233646694d0977b053c4da889a976f20843f385d694a7227c08c87d701de0c7a141cd7f06b20d9c52941dd856a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2034032885d05ee154c12982e9052257f41278d590b2a0aa42c1827b01320f341e28407080625d49ee848f099a05d48e581ff0466276414481b910c2565c61d96ac851327646a2828907b508ce79881b9171e1c542d887c30e7e5aac523835d17e107fe41c81b303fd026613d80070376164c406806510ba0bdc2a9825305d2174c14895fd0b2a0aa4127823301320e7c1c187e507a609ac4c2877f288e49a204cc0070376164c2a9806504a62174174829104f6093c2ca880d2bfa424c15482f70466174c17880ef1ab2135c202844518b20264666889d07f502661c18d890222061404c8183124a09c2222c383093212a43f283d3078e09ac84d89d91e4a33ac1ed8d0b288e24721edcbf106ba2e747368caf065a10c460142338b06424c41c88f91206291c67095a912fa18fc64f41bb80ca001c119837d0d2e0f6c1198697247e06940d1929700ca5c64139837d0552094c1278583000e0bc417496d925fa4b3466680ef005e49142ff88b1037618d42c88821122e32642dc85992d7e135c24c8445095e342c3a59447209a335a257c4af1d4a3fa422f9027044e3a82257d173288e3932222cdbd128d06eeb3f8eb1037508ce032800704f60e0c119860707b717f4672423384f60e0c03282530b06001c11985910d1e245c64c85992d7e09ac2d384d7093212ac1e989c92136251a119c06504a60bc417480ef25fa09ec1c182a9049e001c6db8d8b2cfe165c2b887e507b608cc21289c916c65be44f343db8b2e1a5470b81bb29964da4518850b0a690d2eacb93cc8513291c5f884e509be0d74630423385d20bc428694b3096e36240c285191f450196119929704e60df403285930b2a094c0038697101a328c91f81a3034a069c22286170aa6330468282890b960fec487821d069605ac1ed434b822e4a5c25792bd069623043fe44af94f61882222c2331946001c03285930d2e045c91f81a703464a5c139837d0b2a094c127858309320f4c1e3860b079a154c6cc829d1cc611148b686771c26120c10e8423213610146ea8dd1232a39cc11388c2888b045c003889b07f710141ecc4d50a0d08ce0328595049e08cc1ec86952e8e12ac8fe8e1b03462e641aa814e87b3093c12980650b2a164c119860b088a17a495083d9031e053a1ecc5e90b9609ec2e3838305ca09ac1c38a030b4e4a846828007022e548444f91cb100a5bac66083fb078a0f648dd883913b22f8c72c84e510890f665ed83d887f734141fd444584f650842028407084a0fee13d83830bd2171c2e592a105ca09ac1c38a031b0646ec41c83fb07965484a608e1906dd0fee7048e588467001c0328593101a08cc17bc4ab27ed08ce00380650b260fec2a9880d04f6095c2ca8253049e13e4119829d031e29ec080816b095d08ce27c88e10e2611148de823322da0bda222cc59088a15443344713809a20cc79781188cd3102c22283e30cfe18865b28ccb13cd13e62028407084a111414e8bdb210d111662c8007022e548451883d50a661884501871f1b050fee032827b0b261654129824f000e1264254861107a60f1c1e6855327ba0fec222818f1001111648f83c727ba001c2a983cd022e227c8e58a31088a30bc0b39207237a32845ed8a0315550fee13d8257080a0fec14e87be87f7101426b827b0706160c00380ff022e13dc51894d107f609ac2e791bd09f10fee334888f1072276414183fb06662772334cbdb02e65a9484d8b2a80cb01940038e350b220062119d1c305860afc841406584a6160c003806506fa1a5c91f82732aae4a5c0d382330b22203430b83d3078e0f3424c8c99122e045c2828483053a108c70a8e63097638a45b482292d9d08ce0328697252e09cc12985831b6e08cc62c88e10cd230e4389423380ca4a5c34b955704e6094c2c18499022e143414e8e15150627f2032c2530b06001c13d838300ca1644347880d0c2e0f4c1e384990956245c9ee826b1392426c44782331401019603289b1031e094c14e8db704f60e0c1278007179e316447085531b1635a434a8e17161e053a6b4c25704a6093c70a9030979f09ec1c186110c063cd24d8c06504f6094c1278db7000e045c8e591c5146254548de80e7136231649f7827117e62f3a4d8c4a909562f3a032c9b11a3623846db827b04a6093c0328d6905421f6468d82571ad20a7462c814f2816084c1388e1502e62fcc44a8d9e9ad323842fa862127ee143428194b31b5e3602032c9b11a36238462c8db704f60e0c129824f29fa045ca9081852d1a060ca8a91bd084a0f5410989c90a66019431082211406426c6b349b184a6093c00384a90956143428194b31c4a0a746d78e151ad2280c073916d136135a61e68d689c4b52cc2818db7000e4b044d84c9b963a2cb41ae8b1e85173d447a48f7d05163dc21ecc3d91935387e43484a12a5538664ec817305060fec7154e0982e6128414147fd8ffa4d547804df999ee17fa1eccf57219e3b4c89c83d9226137966f293552361379677380cd1ec919fe33f8bed09be2f926ccc117053a29ea400c11717791c7e9ec829c876b126438f40ed81da0ed21a5c4991001024e049834a83cb059c0f2428f867a0a3a05fc0bf273d132e04a84ca890307d4240492583e224926a8c62b1aa11ed63da883c998312a46cc4ad38d1e3302222c02308890fe61fc8ad2899b) (ReplayFast.packedGroup 6 0x941ff40f38ace08f204ac279000a036406b810107a203d404a812709ea06240db840d09860ec41f483eb000e07ac2e680f3010600b20f5c00d000e036406b82750496095498b8047005a03cc17585a905c906de129800707a209e40288275049e120ca6582e505e2053a0c4c6290c5a058e00385528203049c002809501ea0f44205841304a604041f58279001a058c0038275049e120c0c4890d05c906261788bbc82c70f4498e410184f203d404a800502c60f44209840b0ae61704012881d091e4f146e994f704a600342a985c910b61c7c080416fa246511c828416387a2170401280230816104c2b98dd301b2035c48d877104f2003413a93431c96154c2e583a4824f09e404a800501ea0f4406c80d7024e06246d78b1d02c609d4513416380fe30b2093c00d012a001407a80d925b209d40939343000e4b6c6d7816f05e2181c0b1416f87a2094c023840d0f4204920b1c2e722ba382a002c09501b2035c1be81b10cd600349f68005030e058a002c37d001a0f440028381262e280c6a78d1513ba511c662947282c7062c1bf867906fa05ba04ac0f507a203642cf809506fa19e4335837f001a0f4c0c58c1527da058c0b7c8a31c3d058e33593ed031600140db81b107020df415480c302ea049c9fe84f7089206e40d988db24da05bc04f86c10df252846a78d5f10c2565a04ac27907a6036413a9343001a035c102859f008a03d41e880c3000e058c129926d05b2093420687a11c9626c4043801b012a231c48d847b103a123c96885b92c3239ac48b81750922291c0f585bf0bb63e1c2358f828bb74db411986b90bb61a74862922b231116fe7b390ab0d4245620f5c1eb0b7e027c35c869d0c7a3b222dfc63d1ed107ae1cb85570c7a08cc7b68f4b1e86158491581eb0ace519a248c4910b7e426488c9127219a0e642b08555257516fe2ab85bf08d608cc7ad45bf84663d7a248d12522aa11ac8a641638b3e058c0038275268600341e880450bfe0e1c3eb829105ba154c62c88e107da15d42c9858082c7124406c80d7040a246c00380450cfa01140b181148923001c006859f008a03d41e880d7092209542c988ad103a006c46385bf091d12461278945081a025c24849b1997e147a3d0c3ed0cfb0204016459f8b3e011410580f507a2036406b8007113e19f41be8381282a00145018b27288e353a2cfc0f507a2036406b8007113e19f41c186790b3d19f610286550a3e059c0c185c08b3f2f3c44f9343008a082c07a83d101b2035c0c088090b3e280c206824f0f42336c6e78d931b8e32e46e4459f901233146eb82552dd617344d8859f029d03d61e880d901ae4f74213957d268619f42d183d3010602045e78bd7173203d41028cb69733001c42e40f5996e19d4404867d01ea2e641b74bd787a632425e7c27900192ede5ba8b9d86d22a6a5ccc27914052da65b496cd18912da60ea8d3e96cb1a3c431858f1ac12ce62ae8d7c9197338c6a78ddd28a6232c6e44b2785523102592c32b06622e9a450c8a111610af615e958e963b14040c74b158cca36a2537ca6f146a07345e347f383ae063408781110fe52c1e9f48e068043075c0104a99a05640d2537c1cf03aa28aa319c5cf0c6606fa513c5e90c0e393a3f9c7f3111925f613a897c941b1144233919c8537283414d8dc486df36141b746918c4e1a443284a0d94de37124fec4551dc5279eb48839c9097212ca2849dd9a2a11dc6f049b189ea4c724c2d13f1eae21b4825497d9a7a09524bac08d2e69252e6118fa104463c4a4a3c7ad292d247e641905e920707c4035802c90b7001c42d48f98b5238c243dd1f510f523c62318ef6918b2f5c5068bd2904b231441248878aae3902263c095098e221a46bc55d244d233600388c1994e22f69d58552913b06f4079809283bb380c0ee903c8cd31c5433448058e2a20140e589c2908b4d0c5134821a45e0c2c2e648058e2a19a452e48019382270c26d89c68ffb304cb1c47c3986a2bc23dfc12f152117de9e285f689a70eec2694713973a56742188b148cd3074c4a546219e52235a2e9ca01164a2c9c58e8b292b3e554a29ad56513e5146666a904116e91236246807e89f30f0c21144df804605a412544d1960e30fa266d01d165112de4668bc6895f30dc24e8a4e826b0d3c67988bc8123092c69e8091026911166958d4c87f737e459943db97a613945eb42899e06141a0ffc3c107a904be4348073035101961ed806503fe01442ca8407025e1f541c6827306fa0eac2018253049e0d0419f8c7b022e0a2410e83c507f637cc79c916f03fa45446618f9687f7045c0038a7b1a760fec6658bdb091a12221fdd1a708de40020ffc0650c1a01940ff8051071e09cc1be82890642094c127800706820cfc1fd8591101a08741e883c50fce026464c85a925fa32cc2c88583000e47b425b8013002a0a7c5db8df3086a560470a8423036a502c24a8b391b22225477c43fb83fe01941be910683ff07fc1edc60d00c90a2603283cd00a108ce478958a83ff04bc03241bba5da359204cc591122d01960dd85930b2a01941548253049e001c406855310ba356417882e92bfa0a442e982f7013209ccb8c8697247e08744ba92cd03460fec26881ff0466342ca238984846708cc0fec1fd07f108ce8ca8d6c83ff250454c8de51c01026600381bb0b26)) (q (ReplayFast.packedGroup 6 0x176a2f2c3d12b1643ea2edc3d121f5174e045870d0d7a1eb4a1280a106c6525a2e0c5c106d60da458f45c1951a0d9c54945bf915208822d0d427068e1c3c39883708b3f010401e8f228b1f3fdcb1f8fdc8b03227c96d454d8c464d3a2a1d1cb0bfd14de9338232898702ec993448f8aae08ca068c0d108fe2012220c7150715101633287888543001406d41eb83d601940029477000e07ac2c8880d03ae001413a926b11f107ae20282a1000e09540f5848f0882030c0eb82750986179c2f0945d113e52ec41e860d2a16092c7f28d4b1b4a353c15988ca8987249c313862323a2036a247ce5f04e65c64306889f124e354c311824a88830a84a418255000e123a0f5c00703d6101400285e72a41101615084050882001403282550a3e1834261451f800e07aa27acbd517a62f34aaa89988883063c58e84f50b2233e422044f585421a3c202800704aa13d4ac88e3912fa352c81644f589ea0a8412a8405098513d634780070c1a40b2261c0071cbe123e13d824304ce245a150c2a1000a124498b42a1891e0a84261892e8543123c1058011002a11042028df71b2a0a82202c1b11b810a863068e5f0bc217f40c786450c92182c6d78405000e06fc3f88019248a15e42ff82a105f1110634780070881130e010806489230194497448fa5ce094c4974447849a30c2202c40525a65cdc9368b1c880b0f442238e5f000e4c4c1e683c5080a0954a3b848f04f64e2c121826304ce09049ee8491163a063c6fb8daf1392426c261829d05e201fc2e944c38c9217142a94491800e4bf402685012e6e103c45694f727064752247c7f90042140497e4447800e1a3c306973707a24bf4220c7e700420194328440580ca16541fbd2fd00410fd6ae8844685f33f941b74277807650fcac44249a8524ddca4b412783224fe49e540d981b2049a11ec23f212508460aa930c840b123c60a81bf031712f43f74177822e3ffa0b6c335071504b6196883e824f12941dd84411dc2109a06cc3bb0cce19d425295b681af001445a4083898202542064005879604b404085f507a64f141088005262e09d49a1961505b608f2040c33f001900160408083025a17d41e993c5000a001c06c96410422049c1e880d700de030c0bb802d010e05b44c2818b1922185c92086810d2e2da4b19838b0e721c14116820d10ea09220c5c081000a04b406c80c30422049c1e993c52c820f440c5416d8102001409680d907a64f14b208211024e0f44061816d0317181c43a82491aaa4d0c1358b2327ba1e3a0b6c081000a001c041812d01b2035c0bb802d0422049c1e983d1018605b41248d552de64d0c188888282db03641e99641025a4f140028874825b001406c83d32c82062c43a818b000a03641e99641025a0e0430385f307a6305400385531a9609da096c3d305f205b415485f7237a0be40b682a907a61834102807f025a17dc9d68df2840b062c00280d907a6590443a418b85f205b415492c70422049c1e9800507a2036406b80c30316092430683951c46081432a85f70a6e587c2a14249a29a42747ad9121225635542ab803d2b161d0c3a6869d0d865414a2b841504910be61e98211024e0f44061824d04f2003417c914d1eb6448486985570db90be606b83d3000a001c98b8279001a0fec10880d9049a011cb20808105f20fd42a488752982123421f83f687eb001c4708c5911b6154c2c08d23037a21d462c88e10b0217cc3e483f52ba10be61268005000e03641e996410bfa181c1c08875182a09da0b6d2c7000a001c06c83d32c82084409383d101ae0be40b6818107f609d412a82310b1a1684555840509221bb480f820f180d1246a238f55224a0cdc88d4405972e2e542158b9287f721ac21342f981b20f4cb20800500de2f4c5908ba704f22efc2f2827516f909262c690d2842308441e983d1000e1a3c0288591101a3582108c0d907a65904002824f04a6049c1e882f90b2e362cb3f857101060144246887503163cec172852c824f00141908127049e084417c8d8b010609e413a934307f5084613c800507a608442fa8b3284230c844518024836f332419a9632824f001409385f5036d049e13a934306420f4c09380050c2e1a5c5998025042208f606c800707a6236c06b81770bfe06b418c8291047a0f4412a82d919a108f612682f10a3e09242a9412784ea4d0c002800706420f4c06c80d70bfa181c093823d03161014213964d1b7e19bc2d185c90202020c04094c11172242c48d8023147910161e9823d0316181c0038e4f1aae17f49a18321000a09e4599802506320ffe16d8254847b03641e99641000a09e411e43818b92530443a427787a6020c2a989330919049e06c83d32c820c840028127030208f61908b33042221d2093c1270c0e001c1e9818b1c9e355c1e9818b0bfa181c093823d05ca191400286ef01b259049a18007064209e45998df9008a583211ec3d303164d0c0028007064219bc2d48095010615e46fc81b784f22cca093c3d3000a001c19080d7084e21ac13c80248203581c18c80f58b96154a04ac9331e8100967298b4b14120cc4590400587a6001c06c964107a2009420680950202049c00280f50a0e163c48b8b65090609dc0064025812a0404093800501ea036420280252c8206dc28381eb8fce249a0dbce5b0bfa181c49940258a9a) (q (ReplayFast.packedGroup 6 0x9a211dc53b1d2e4a9c066927f2cbe1ae412b823b0dda3e6211dd1eb068a022c29d8e970062159c112886d1f4e0aa465d80752b4608ec1408ff50732303a376c3470dd91dc695390048edf16e495c474f8e9e00ec80280cd11911d3e29d8e968b3f167c322453b87a23fb43a790190aae14ec7cc824d1e46167c3228fb88e9f14ec1298f988a770f2c29d841507a23fb42af80431fea4f749a183a91bb63e9a29dc3d11fda157c021900507963fd429d8ffb082e0ea43a1869d0e9e5494a268fa70eea3ee229dc3d11fda0f2c7fa855f00860ea43a1874d0e8e1a7436187ad0dde1dbc1e990130a763e9ca828885201a40647f6855f200a3c8c3b88fb9242210bc3504771928a163229dc3d11fda07dc44c853a8edf1bbc80c83d11fda010c2af83a90e8647ac3b78fa72686017ca5d82571f72560c791476f9aba3f723b0c4a700fd0a0e141887687bf1d3c34e8057082e0f7c1db47598cde55e4aba471f8e3e2bdc8a9471f8e3e451422f91228e3f470422d911e84730d1c11c47158aae23d22d2c4a9195915362d2854c8e1b4decb5a83728de7019412a46ef800a0192376d29d2a720b4c03a46cf8bee112a35fc2670b511aee76e82bb1d811abe15994468d4300eca2b4655a2823f4c23191388b6f041c0848a8c8a4b0a4448741b7836e490211dc00900a608ec12b9244861719941858620898f1a5c19f87b887c316dc1f0835b098d0f865258525064216dc35094910242131c1f090590d1a4bea1f0c3e115de19541ac46a18a4a0cf41ac4679a88e342a292c5b706b20f845778007098e0d6c497859100ca1494406814b1712228c3f383830fc916de2db89710cf24cfc575467987c22bbc1ac85210cf216dc4b889f515b2149413a8aa88b6f0d641f08aef01861242292c1cd0b0616dc2ce95ed066a149233cc5e70cb71a3c41b4359945e196c56783591565196e1ad83651769131e56c8c1f06be2efc1f08aef000e179c32d9059098e24ac70685b70b06135c2c8880d0cf2327c4dd46798ec237f41c18b8b19b5196e1f08aef15b2307c1af8bbf0cab179c99f85e580ca147a2edc1230386138410881070cb5131e1f08aef000e1f9a1f0c3e12cb62b621f0c36918d9028697f86f90d821bc43a7803b0aca02341f09333014212b4a78439b99ee2f6418e42c5a48a0044ab7820a813b15c4172407580ea0e6c87f4075813a425c1628ecb00aa17948218225006a01d488584c721f6176c03c86ad0d5e1a74379952522021dbc88b93751ea5176e1628ecb221603347a944c7858a3b2c04e90970bca5cf4821439b813a425c1628ecb0bca410c11283c526aa43ea162c5db00ea0014885809d212e17948218dbb2b0a1d0c34e82c504460f4c1e590f3222643fc97095252a0a48ac442800d1b66016c02e9101082a11ec886838d098e06f2162c5e526aa410a03acfcb00ea3b2c1e890fb08da0f4c88940759f96027484b85e52086089402a86790736027484b80550bca410c1128fcb22160b1403a9100858b027484b85e520860894885840305890e6e7e5839b2202195487d91ed079a004c00a911308d2115c88a85692219195604e909700aa179482182250caa3f2a1cdc09d212e01542f29043044a3f2c1cd8679a1f619562af88f50212510a1cdc09d212e01542f29043044a3f2c88583c5079a43fca929113105a1d6203acf53019a01d2162c4011ea6445c88a80cd11c901d61cd803f03ce023446e86b90d761b0434d86af0df201d204ec09d04ea019488b82c51d963d4c32a809c858b027413a82c500ca445a162c09d04ea017c13190cb04ae19e487980850bca410c0228f531f960b1493d467980be00342f2904304f24b840428df30092511c87d409d9ea64d0c765809d248a019c10e8113867a039a04ec5e52086044c88b85590cf2491404e805321e608a4885867d819a489a33cc113222e195612b82632196597c88546498d82486a04ec09d04f60cfc10e453b9be6511a04ec1f100de09d4922861522260274046808b2202432ca2880d7a6763a8a04ec01d00a6004406185e5208600d404e86bb0d5e035c03b81d7027e48547e5411380de019499d8dbb0bca410c29d822921e60194324861522260c3401a824f04ea432c92294570022014c00e80b30d76044c35789df1f9514ee32485e5208600d49aa90fb078a43fc02b865500f214ec35686b10d3a1af41db88dd013a105488080870806530a32ac5e5244e410a2f2c5e51ea519161d486238ba61d1a2f2c5e50c464c5c7654623849a179432286490c46094c88b46519c7a4912311c887219517962f290f31ea6194476586550c4643ec12690cb0c9200c4a2b86bb0d5e01dc0a183cd2225188e7a986511d9600c412991170aae188c3e8466b819a49fca7297328cab19447658f5304a6445c2f2805300ae015487f909723a6568c12b910b2cbe432c0f78209048207e46f846519ea6094c88b83d121f6155c01e93df0c471d1c2e986228c93033488545e584a649bc2f24645a53a43ea2f2cfcb222e3d4c0bc85e521f6155c119808b0c47093486545e5a53a179476582a905be3f2c7a9862321f60f3432291128c5300cc314464582f200cc09f910b0c530334a5b86bf0d761b3c35796cb0219188e16f8fcb08da185488945e5a22e49bc7a9824d1f9600e40bc90cb28521b0c3a685e50aae) (ReplayFast.packedGroup 6 0xf3c16f832116da5644b9896350a0e1a941ce85992a56387c56a83f925da557433d43f9820e21a2115c34104a6103c16f818f05a606c4126834f0dda51dc30a83cf05c20aa40f786050c265bb411582750992387c0c788a9160e00cc1fc91b31f02443ca3d90ea89931a941f1809484575bb416f818f05a606c4126834f0c2a0b8414093dd1c3e2c1c3bc86fc83631bb422e8615036206bc0d681a3009e094c16982e1055207dc0f783212676093445c8341067a1814309807f125e0a043e480f727ba2054106826b073a132435284cb081e135c40b81b3836606e41158b8e902f22a4469828b019a1c4c97689ac902b06bc0d6806d0f32205440b8cbd0a0e103a45cc6152c8108ae11596aa91533b1c7868f0b0f563aea2cfc5570b3d226613d824d04e122160ec8186910731e44f5445d8dda18541ea4217a92a0db20b0c21702c211d422e91ae90ef424c389482d82f23d823d8c93b127a0ed423991b48ddb0d040064085800a021231fcde308de11b48b543718c7e05fcac688e306e1162e045887320050f7e1268fb6879f094c17082df01ae0f3c30a8341001a3a5469b8feb078a400c7f9858b25a610047908ff90062033404683df2aa1162e808846720290f3e17082df01ae162c376803d0aaa0f3c1d447af8c2a3a421e7c2a905c20b7c06b863d079e15546bc87488ddb0b7c376458b85be162c376c2a905c2035c1698f170f56093478a458b8b160f3416f82e101ae0b4c15487ae8b170b8416f80d705a60aa42c583d10f5d162e17082df01ae0b4c154858b1d0e1eac1268e848b170b8416f80d705a60aa42c586ed0f5f093444146b7819a00c435b86c300ee002490d46ed85520b8416f80d70f564b4c3d782e105be10041268fb31f623ed406686ec8b1700c417082df01ae18f42aa82d31f8203349bc824d1f510f3e2a282e105be035c2aa863d05a616f478b858b0f621b043d7882d1f7a013c1d68fc71f82119c0bf8fc5296e0f3c743482d8a8a0b8416f80d70aaa18f416985bd1e2e21dc2c547af85c20b7c06b863d0aaa0b4c41687af0a8a16f42c58f171f7a21de3d8803d28811ebe16f82e101ae0b4c15487af10ee3efa3d7c88505be0b8406b863d0aaa0aa43d79586910b0b7c17080d70c7a20b42aa8f1b1fc23f8c6bb91f9082e1ec47ef86c1286e0f2c74548839f7a1eac7d6482d85c20b7c06b863d0aaa0aa441683d10f56220c2b2824d1d0a3c542c587b10d8250dc7d8488385520b8416f80d7105a21de3d5824d1f5d20b616f82d31e2e3efc17080d70aaa18f42b2858b0f621b0404683d11d0e486c7e047ab8c7a15542b394970f5620168f5871d0b7a34822a3c3990a8d1d1674a8f1108ee3ba2375c37b0dd648e229dc53b1f2200cc74f422d865a083c11646bf867a17fa162c057058915a68f68013002a15a2334c55924150ede02b83b6899306c4264461f8c3e24c2270c5790d7d05b60e6816c84231384108401f803e20b22a7c4e50a9d0c2e2ca8744832f19d4185406380c6065a07bc8050a4219a2049c0f7012521360028dac8527001c149483f97f6087218dd607063500a60148a5288c3001c2304245800e09121bfc37f161d13260d184c8906f0e14696482d8022269a415c0071d452076b5e8e668fdf001c81647eb895234a23e4c00710551ee630d84db09611bfe37f95048f4313dc42644fb89f65a022a7c1cf0942153a3c7c04d23b91e260e181c5038e255a3bac45b1d1d1dc62158bfe8e9f17045ab8b2d06ca2a7a0bec17d1eba05e47ec474580ca001413c81eb2676093c95983e08b23019412981eb04f21d140128117000e019413c85910d1e4cfc40687eb1932185c14e84d709322c4a3a2c00700ca00142c8947712111bf68cf8fff08ea468a35cc065082519f606992430b6919ae50989e906d2281a29dc035007e3a32140c34104f503460e9935301a108ee11d868b0d0e320211dcc4b0d06313210bc16113c1035e11d9019042e3fb480285570a763a5c3e8874d0d86035c7cc8f2324fe0a0206bc53b1d2e085c7f69355044a08a47d380d71fb908ee129853b1f323a5c11d8fdd0452085c9aa8fec8477014410bc53b1d2e0f148028ff500ae08ec35c866b01ae094c7d38f991e460334b9986ad0dfa085c03282f32c9209e4a25466b847614ec74b83c51fea015c802866b1f32237c33e8f228d733c8c1e28ff5047614ec74b866b1f32015c80280cd053a5922335c23b0a763a5c1e28ff500ae40141268f230cd63ee211dc53b1d2e0f147fa8057079a404c802823b1fba050c1148f99049a3c8c7dc8031019a248493f423b8a763a5c11d8f99044a035c7d3423b9e461ae4802824d04763ee2376c58309ae148c320817f0cae063c4bc892d16111a86a2692010d411ae61299018858b023401880cd07be566a140c24d1f71035e140821d060e01d406b9019049e0b141a38fb88503350413582631f720b141a28281068e01d2162c6ed2032019499f86b903e20c8410e82c52ade0c1c19f824f1be620ac5dd8bb314de38cc5bd46ed8d72035e06b8583058a3e6446f853b1d2e491402995a31fea087430a833f04f6030c9138845200a3c8c11d874f1f7251447fd40d78a76087418381f10dda19bc3a280d704f51bb66a081f112920e7235ccf2304c63ee429d8e9704ea01943b8901885030c1ca4f801d0c26)))) (q (q (ReplayFast.packedGroup 6 0xdf4483487186fa2e6a418c37d1ec520861be8a3c8aef0df42bb481786fa388240ac37d14991fb61be89328fcb0df473847cf86fa32a23e4c37d1249028e1be80a28c030df430047bf86fa22223d2c37d10611e261be8870898b0df4262474586fa1f92134c37d04d119de1be86768b8b0df42e2467186fa19c2319c37d2ad102ce1be80b28b9f0df42e7451b86fa146a1cec37d07390dce1be837285cb0df417241bf86fa06fa0dec37d0379187e135934284df0df413788308a7b0b748ef447386fa07cc6ab441f88e614f220ed2b906fa586433b43b186fa225c125430993724b9204ac37d0c220252151ca332c85078e523836317e22a420cbc2b5056e035a05fca5500e62d2a049c63d147102061be80ef05aa184c30a81f30762020405f857909c2024c0268553083e065c0d287ec832f0df42bc81e3032e22720f1c37d05aa068c1c6827b1a06575c151824a81270df405f82d509c2184c1d88093034606941c6827b2bae045a049c2d5017e138430983b101021854049841d07a902fe1be861305aa0e744e68627017d065e18483072b86591205fc37d05aa03bc0cb861f139a2084319409386fa0b5430983b1010203bc0cb861503e615e4270926b04f60cfc0c88093017e107c0f187a487630df411f8267139902061be8005001a4b84040838d01260ec23a0ccb3267e0f3a20fc41f017601341ea472f839e070c575470b838e295237eca2d064628fa369cb2516351a860ba81071d5228b2326c37d1ca10f961f2903a8c7f11ac23680d68c570df4332866d0cea0d544e6462981e6082a04ec37d0c9a0272103c2b3040d0bbe17780f305d516fe07993168b5f3aac5ae459f8aae51943e7458b8aae241226fc0070aa6092c31584de8ad31a0c945453d88e2035a16bc4170d41027667c967f01390afe15f82ab05823e2a0ddc3850a6a06ec19a874e837714d41c281bb09424cfc6b241bb8a6a0734b1896ab05ae1fa41c2868b04ea58bc39d87bd0b3a16bc99f88f703750b5e16b83852c6214d40e682752c5e5aac39a92510b3a067c12f823129964cfc33f81ba8a6b28e41b489ec89a3134429a8ba506d22ec229ac36b06ca3012268cac3155a0d9c56544cb800a5a5a246d29d04a911764f4810b14010f7e5c39566879f1e249db8534870710042b4437d86fa51da086c0df02190df61c1837d000a09ea170cd4718850b4e02f800525c107b6079929c826302ec211402f8c1a04c4079929d22fa0b4c01741318c2a00bc098860d08da46da098c477005f03cc9378f21253a04c4105802f002a4c5c17080d7049a3edc04581ed0a7a0f3c954943b0e210f3e1a2834729ea3f22170c0f3262e49bc94e8feb0ab60f7c0f6cf211d2a162c7f5413181e649bc98b81311d2a3c840f680cd200507b6937813107be49bc09880f31e424a747f593171d2a022c4eb855b0c1a035a098c615026218340bc8f86826311bc0bc8f8281e707b40798131079e094c24682d38c2a11bc8bb41ed89a204c2079c131079e123423b80f3079e04c417087cb0d820aa43d582d3049a3d140f690d685c30aa4079845d02610b7e2b3822b900a522a0d9c63d045504c630a8130811f23f4385808e826304c4170848d0dda0f3c154916b1ed205e40d941ed82f252da098c25305c20b7c69b83cf08da167c16f82e1079e04c407982d3074e00cc06f81ed0f620e9408392830e861d342df86c321da132c7c28b41232d16fe8f5942713e1167e1e780f301be0aa416f82e105a600cc47e874d0da604340bc89f085a7094c37682d302620b8416f92d30e890b4e07981310dda0f3c15482d30b3e18f423b92d31cee05e42d084751d6e3b9c26581ef1dbd08ae1a3822a8b3f0b4c1e781310dda0b8416f8e8102f24b4c775859f1d7e155c23982331e1e02342658ef489934b4cb6742d385c21bb416f848d2d9d03ce09886ed079e0b4c17080f325a601d423b8ec281e704c496985bf079e00cc26482d305c201d407981791e9916fe16982e100ea134623b83ce899712eca5e44c984a60b4c26486152221132612982d30262132496990f8899311b41e740f38c7a15547a6824901e51236027813123d911762aa83f98c7a16f42ef422b8e5e0af20f7c565011a49f49bb8c8681e70934863408f868e023c07941b3a2f23da40d98eea826304c430a86ed04a60b8416f81ef04560f141d283c50c26103492785771ce209d4923422b82620f1430a83cf05c20b7c126863f04a624bc309833d0682185416981ef10f608ac97b8281212621dc4ec835d051626dc793842b13650a2e61984d084570b4c0f7887b067a094c4978341079e0a0484983f915aa06a42178c2115f20d7456841b3827e18a2098c253125e04c20d8cf0d0c7a3c2a098c45d0c2a06c402786ed04a60f3c16982e105be0aa40fb81ef06420934a3b834f0456135c2008341067a123426482810e8204c4106826b0b7e0e740e086a51c220a2c37e84fd03650a2e454881711a60a2c54080cd035104c60f7804f0802123426b84cb09fa502c27b82710b321efc45487c910ee4bb409847c9a20a46848d187ab21c504c64d6876900e604c23dfc0f703722e3c01389d91cca0d7425744cb8802132c37ec3f910d204fc24e846f1dda2bc477f84171de9132e3df88a8899307bc22e822b049a18541a084d705a606c41a786ed28ee) (ReplayFast.packedGroup 6 0x159c14e83cb1f9e17f430395250a8e3f442dc87ed0aa5144e7c694470086001c02f861f268652ec12b8fab0b3e0a747e8860709a5144667d91d28a03022c2af887289e73c6401e84f289fb57f465044f384a609347ed8f191f5613b62ab864489c7093478c927f1f550c1610787db0cbe0c12269c5fd0fda046a261c0cd0ab2562491386f90012192225cd20d078111168d2863d234d0d2e1a58ce082db048caec414b89da5acc4fa8a95088a13b429084b90642134c56c83a11b724bb4261897102da2b9cb7e85510686052c695416d89da148425c832109a62b641d08db9098625c40b68aec888b130c4b884b9064213b457684d315b214841d084451b71134e26984c389720c842768aed0d1210c439b84c315b112e657684ed13ea12e456284e315b20cac48c873d0f3e13ccb80897109c62b644fa84b9158a0cac54a84fd04ea087468e8aa889fb13b429084e315b227d425c8ac506560e846dc8aed095205b457344e389722b144fa84ed15da09e44b8843104e6138c54a44b989fa2bb428084b909a51406276852113ea1cbc27984fd15da1a24ae48273251e2aa227ec4f313ea13b456c850109fa2b644fa8aed09da14846dc843112e211162548ae7152a05b609186890a4205b419a873925da1fa46cb84450d560ebc0a58daa8a0317d457684ed0a4221542808db9086225c400282752c2a143cad196970639143e05b8dab1b7e172c62c450195b213cc4fa84ed09fb0e8419a8a9489e75acc276caeb13ea2bb46598ad90d16073454a833502da1ce436b933f12e201cc27680d915ce12749a044ed92e22bb43458ae511ca20a2271c4431551134e13c897089870c8419f89f5158a2a5403995ce897310c46598aea892f2bfc515447588d211d48a7445d889630640c844498892498c00e812b248a0c7a16ed2fd009a172c29e82dd0a0217a202dc05b00ba232222cca0506562cba229c5b708b910f610c828e8473159c11c443b9f2a11dc8404397872e0e648ab441f9dfe18ec77e43dda0ea4a748b54313862608841e4c01d04d10ed68ed97008767095c12d87f08007000c37543498006334a0d0c00303410bfe00186a685fb000c37442bb80061982128c7ff0c0107d62408d6e82ff24e4589417b876a24ec3d8841f201d046e2e28552813700d408d400382f60bf421d855702fe125c00184b9007a026c9418d730e860f243bb81f504a20aec17f41f5897205ec17e843b0aae35cc1e4809b092e000c0fa91cd0b9617d430387ed05ba00642f442ffa9520d2217ec2ff05fa0d2217fc49702fe001c04d80030b92506425e83dc85fb05ec22982fd0c16026a0bfc5eb097205fc0bd84590692119417e84970006026c2e4941105fe130c21d843d02f612e428b85150abe5614119874300120eca261c5eb02f6125c00184b9013649b448784e2892f026c0bd860b08da0bf221ec25309c50f763fa82e486034804a1a417b860212e430c800307ba10f425c85eb02f6125c28b85150986134c57884a51c35134e25c85eb02f6145406c8ae6898705ec28889f923da01242f6813f11b5125e28b85130a2a14441d596ed15ea217c5808afd07c624dc6f4443d887a000c28b85110986125c0bc8af4892f100404d84d30776108424b80070b921fea269c0030a2a14443ae44c38a26145427784c301b22bec0838a788987145c2898af3020e29c221ec09b0006145c8f683cd002a005c02482fd0bda04fc22b83490b920e0ca3884d314c50f7604d80030a2e14440c783dd23da0f3400a801700920bf42f6813f08ae0d242e483831b2a51c427984d314e50f7628b85130a2a144420084f709fa0eac49a8c85191a341c2618ba109a50c0625c8301078a1862180c2ff0c324bf41e885ed122e1d543a987930ebe22443b6843b079210042f585130a2205fc32084ec8577170c074843c813712e4180809b0bd611c430c846711b5026e180809b087624841a4850f09c61e3c30c83dd07922b3412882bb288d0f7628b83dc8f1f24841a483830f1e0f22287c301013610ec49083490aaa145c31e8d7707922b3412882b70f560934287478f8a2e52943b186fb0d8624841a4803b297e4bfca1a878f0005248622f861908aa236e1e682fc8f1f0aa40ba878e87bb52943b186fb0aaa0f72448c4030eda0f22245c67711b64b4424584bd037d026e03282530602093c06180050972143c27185ed011615744eb8619049e030c25c850f09c6022c2ae82cd013622440bf800329fa17aa48dc4a70d2a214248bc5170a2a3682487c5130a2219040bf84ed0f261d24ac2490981ce280a483c5f51011128e00281d7000e241c13c84a30af5241e483827503ae4cec170490786423432482c869106e272a47ed431066a0ca452248f99de23c1c7828e8f03de39ea47bcdeb030d23d6018947a90b30744b4e445b9b5e1222162d141226e0b14897416188b60584b7380d68a7f2ba429f82bb10b11dd694c80d70eea3a4a22dc16113c2035c22d9006842f170c10b48e592e22b942178aec86fb0df448448e386fa3372386c37d0e19062e1be818a81070df404147f386fa1fca46fc37d13cd02661be809881230df404848dd86fa381246dc37d15ad232e1be8cee91930df469248c786fa457245cc37d1ac522361be888c91530df4883489d86fa3a6244bc37d201122261be8f3490ef)) (q (ReplayFast.packedGroup 6 0x24894909b14ca04cc23e94712271188e97e88e9145a187e1e88619879a0a8a30bc2a3104a28b224bc18f092d1826032824f04f2001499d885b25fa56441f046018aba15648d445eb801211b404d45c39dca27f4775458b83a2072c52f457d96361b4c37e45798af215f41ce445997e2116459f456b9cd23f541938b3d165e0d8c547455f847e09522a6cd5b0011143e3048d371fd611bc8be40438a1e010c01d8f608a1f438482b440b881622042064259822e07ac12c4501800a49aa261d6750dc9125e541814a89072d745348335189111d69e7823f1a1110ceb5c91ec86df012404243378a72003202dc05b01090c46026856a8547590c1518a7c85cf09ac6e542d78b262172160c27304961bca0b5c1a5036a472c471413580ca014482e8007000a05ac1d5933b04f2093c30a83c527fa24b413a8ccd2d46595c09a8cfd248a07f470f8d3a84df17fc50140fd822e558c04d40cd85860b0406b4099835e09fc07e84328013002476b809907a2448204cc099229a155c066824d1eb6434cac5803d0c45033689d80091dae0f2c8958099074e413c79d95850e861a74066827326864274a9295052266105412a852d1bae04162e58472819b002476b83cb000a09ec9ee8257074e026479d914d1eb635542c590d309c2025c2c684c105ca14b204cc0090dde3b5a004c06f1eb602640328035001102660378035229a02648278f5b006201bc89080cd1cb24a0c79d874d05521b0c89d85010d6e52dc8698175020a52ec90a809a819b3e4c04cc0991eb600c4037824d006a434c2769120806b44ec173904f1dae0f14895805707323d6c16b80cd000e0cdc032914d098600d472c82a90fd6018c1fd8310806b3b5c8278035098639642fe836f21a609bc23985cb1b950dbe066965f254e236412b834501ba53d46e543379dae3d6c06682d7209e0f14895805718b2453c46b8e590fd6018c0328427229a14b4188c86d066e022c89990d30b1a098ca7b840110950b9e76b929d04a609341738f5a85af0b5c89d4009a24200242af8557209e0266129914c80133b5c06189d700120264aca42d79dae3d6c188912105ae02647c943119dae3d6c188904f1eb600c40618099078a130c895914d0732015c12780792c92434c35682a90596303c04d80dd27ad02660028f5b22763b5c003827506de0f5404c83111b56396433a850f1b950dbe76b83c52b46448472c82d7849a094c869914d0116339a04cc00504ea001c7ad913b1dae030c89583d50622413c1b7914d049e120c04c90d302d60b5c899436fa09e001476b8f5b00620c5486984e11062453c29683578c7a4ccc2a28ea4862b160c2a54311a53a093412982e7a1a645342b3927f254e0d1c36190f10f660b6c93e914e83c7078c4828a9083f35a5c35f4133802a008c00e954503f207c42a986070bfa0a3c70b87ed248a15342f440a399da2c0a016c0a3005a019c186924504420c5418882f704e60bac033822102664914051830d005a026c2f581a5023e29bc1ab881f020e0b9c1b78ab1178e2f24344957725b214ac3cb87872ca613dc589436f86de2ca45f588af04ea26821b7d2ed05cf0b9c04d4357813628d444a849705cf135c23a83cd127d0a2e2138bda8147028c0168067061a06940d681f12daa088430586070bfa046c17285c306e6134c18887890c5a59040c382e70a0e103c96940a380ce028c09982208147019c11080672daa0c540da81a503e20a2c30380a2851700b4186860b06dd03ae10485e8805b019c92294bb04ea019412a806704420c4418a8133297603ac18681f1009649b467b802d05160f3430b88e106ae154c1f692d286af012c58a92fd075a4f04a68428ba4da0c34033828b04420c5430b81f101d6012ca5d8cf7062204cc169804b005a07fc31c83f10aa6534458a428b80ce49141868221062a49b417b92e704ea019449781f1297606b41888357009609cc0da81a509320f1c47193dd02ea472c0be84d70e262764976835d0516402a2f6c6bb1d3517ae033822106224914154830d04d6170c2c782a900ce491413585c304420c4418692e72379170e0f888768b6f35c458288c28b3f38dca9b888e8b230bf43c8453d85960b3406b45178552212228ad33f00c913ceb2b84f28a271814af744f388960bba271ca0d233611548d3448fa7ba389a219c29705dd081e0e9867c83cf090c13d417d9eae433c89f911d0116123a07ac55904ed026e7e98f1901ea3a2404d83d11f9903d60f38fdb09c63e342798fd101363f340668031000e09542bf80f50df21ad436087732436027c004817d080216341e684151fae01dc250843281eb15640189213040e035c07a8fba89c7079c7ed809b1f9a0334018824d253a3eac27185670a2513ce0f384f31fb5144e63886c3068e1ecc7dd927d05b6035a279c0cd0062026c7e6970d082e0f147e741e7849e3eac04d8fcd04a63e3406683c51f9e0b5c7e884030b2205aa04dc09b1fb61bbc744824f04a63eac78c85011f19026e1d3855703ce3a2401b87d10e9a1b0c37d84e31f1a511c04d8007053a0acc7cd8fbb0b9611cc2fe860b0c0e154c7d588450fda095c2cf8fd083cf13cc7c68583074e5614a2387430d3a144c7cd81e71f560a741e58fcf2a4a54147e88415012e163427084c105c9079e7c695850e861a740f380070aae) (q (ReplayFast.packedGroup 6 0x7ee2f885d6837b004400d8219101106ee2cd8689083105fe2a48299049505beb2b839e826b27e45278363150d04560288064813b13bc2984051822a001c04e867106fa0274338811501e6001c4548051080e100c13a83c5026a593430988c70aa5045604e8005049e19c408a827900a24cecafc885b27fa053a08ac09d0ce2001c2a981eb049e09e42ca8d5106b102760b781150cda199413a809d04a60c2c0028279000e093c28a85fd101a17c42fa85930ae6182410e837f03f638ec84d8c9a82df0c2c0028279013a093c337856f04ea4cec2d483552ab2053a08ac007013a21dc185811504ea0274002800702de101c0bf81bd004214547ce874482ff0274002933b2d2e0c2c13c824f0a2a2114137885b00120a0c250817282df0c2c08a8d1b03f6135c13a809d04a6001413c824f0b06165c6db85710a2a05bc01086172d2e20fca8a826f237a05fa0b7c0050a0a1424a65883f0a2e231471d909b0f750456003809d10ee0014687809d022e1454129829d000a343c1858279013a160c08a83c514f636ac53781bb0fa6359208ac279049e2ef204ec30b000e0b242c9885d0592094c04e816f0ff209d412782f105d203bc08a8ccd07564914450839e85930014129809d0ff209d499d96970b2e59fc6db88cd0ae20b941788fa3114a17fa04ec09d0c160b2204ec00708160b5c04e440b8a2a001c68d8005049e0bc417494fd04ea21140fc96972676188c42d8fa31b1a36dc26a840a85930ba40038d1b078e593430186111112208c13a96190b9d05be305800526765a5c311825304ea09e412782f105d203bc164816f10b6078a164cccd248a1afa0b7c2a9079a094c0b7800526765a5c3118275078e093c10e82c90c56077c31994cb03f918ce17483cd1b1a1c7a315c2e9049e18cc42696eb2996329445d41bd822e001499d969703ae06f405a830b079a0f1c127827904a64ff430582e11a3609bc16491bd0c560c7455242c9923a19e416446a781de4f5a350c6290022527a29fc4f726550ac60ed82b0894f13bc70d42b1894e5902157c53f055e0b1c15844eb89ce13ac5f646918c36176a1c7c38f001919f62188235033e20ea331c19f046905b6108865d02d91986b4b89868c8359e4320465f9a0620aa32dc8fb01022a92271c4e31e61170e40e85c28c930934178464580463e92162cf5f058a3b72321c05104a9077698b81dc81eb46a48c8907501ea3dea320cbc906ba2eea31dc2b70f5518e6abe842307e2140a1fec33507f918beba381168b1f18bc47f416d893a05b2189c6650625151e0f485468317198c0c540cd819a163a0e1c1c30e15007e00e801e8c5b0aa470443fd839a0ff20c5c66f0315176e24e85da8c471fccac8461f800e21ea30bc007146118261548c388093012471742c9923a359ca21892285630ac41648f8a855f035c03a82af0a7d17e623b809a8a4358a4b6185f90f6900ae34692e30f461cfc29084408007000c015861714aa29b41b4814a80571824534802b0c5a331a015c00314da185c52a802b06ba292c11f8a1d0c3e18245b48a6914d646fcb9692910c462562316c6091c3a16de0eb850080571824534800314da13942db81d70056182430b8a5514d229ac40d850114c5188e2518a088b6f00ac304861716d22954534800314da29ac70e861f2dea46fc1b3859d145a28742db8b328c3f000c536860909ca29a2015c60914d229ac0018a6d0056298c664859b09ca182430b8b6914d248c4535402b8c3e02dc0eb85830c2e29543048a691412095425181f726021ce4382802b01b5187e0018a6d0c2e29543048a691c3a0d9c1ae8641145a292c8df8165069e0a34599461784f2000c536860914d22564535827326e62872304c00314da12cc0a58cb306d229522dbc00314da0d741b48a4b02960c260b2828d0fc104a60a581170c59000e0f5814b000604a42f38a2d04f20d9452a412980064cfc30b40038b6e292c001861f0a2a1a42001c14b2e42256453585e7145a0d9452a8273143a02ac00193d114d1000e2db8a4b0bce28b40a5836514aa09cc50e8a090bc229ac41385150c86299c0aa9297067e28fc1848003102e047c0948cc114c916de30485b68c3f07ac30b45b783d6052c2db86178616196a304c5150a3e052c2dbc5e706be28b2291c0731051142e02b93fa81c3013447140178c1203841e883c5079a24bc28591ed25a64bf400880170b6e187c5348a6d1412139484d92451a5209d49ee88750a46467a2dbc61704f209d40109245029614346ff85b7199d185e4e48dbd07f621ac031855110ea3962291d2fd09ae272430f8a6b14d2298caaa89588a171824070892f079a0f14b7686952c8212cc00381a3034a1d8497e91ed25a6142c00a86a50a4619d462c9471070237ba291c2e505e10e063f684d481c34b4c07041339356302c2188c0c81c304cc1e883c5079a185c3118b6d004a00d40708cc9104e36ac05b8dbf07023162070c3d1079a185c3118025006a2db409992fd004a03845e9852302fd188e30b83cd078a04cc311821325fa052c012862d8d42026a311c84f1391185e1e683d1026632cc13c8dbd1c2a387419992fd01c30384165809a826704cc65983d1078a0f3413992fd0546185c2fb827914d629a44ac8a1d10ea31e2099c62325fa0f441e283cd0c3e185c0128a090bee) (ReplayFast.packedGroup 6 0x134c3f6826b020106be13a81af04da09ac3d286f284db06bc136826504ea1bca136c26d04ae096c2f1885d08e61e62136c25704b609d40d7887704ce1bca0d7c60b049a09d4185827304a649b412b825b0bfa181c30682dd05f209c40d7940b04da11841ac809b0012005c09f886886b3095c12d85fd05ba078a17cc5fd04ae096c16e860b049a09d418582730c0e088413591d317e6004400e82e50b8a134c32c89490d4a113c936860b04a6093410582f9148e116416d82a903c60d741ea843303721c4c46942f98c1a182c04d8009002e115c7ac9139228e597c868427184ae096c306860b04e21e641d9885d0b92172c24682f88617095c12d851d262e011c6d98f3710b902868988f57227e028482542dd8bc20ecc1b94105815a03462cd924d267900de056842d01a1005e16e80171d9a39d401b8e9b288e045476d830b0e8647ac3a3855706b23ad435781051d810d663d6949706c2509201bc1151db60c2c3a38557049a49b473a8eb5006e174a185d3df1ce90b7608a8edb05ba0f14766840d1cea4f7c3a3803d0aae174c75a92d70b963b04357830a85bb04541ac8ecd079a0eac00482dd1db20d6c234809a86b749b476c80070012103c12a857f012e22b49c184511da90b761ac8ecd1d9e045476d8ed308023b4473a808d082e52943b186c30df639d4643809b05ba49b47608e9b05664bfa1acc3a70c160f52185c24d1d350b5e1e38ece85a724bc94e42bb89ee063a14cc0c5028909460038165214a22f2117c4a92df908b61a088a310c624ba10ac1171b6a026a0f2c63f1bc503260648590830f0c8494b8ca302fa1a0c0c381c309d2073c9428431251e09cc50a832d16f1073e4c9832d12a1070e51a832d1759061e4f6832d155905f651b832d175d05360c085e48283045c488809a818308fc0604133885e48da096c115125d01fe2d586370575017e20f8efa80bb00143c183d300ba14e4002827b00be4c5c023807f087a4b1a03fc05f008e18a400283d300ba14e4126931703ee0f2c13d93dd0dde0f44037807f025a08bc38487070d961cec09984f1188a26ec0be81c3246d04ce0a0813313a105064298002826707441c5892f047504b60158b5913065c4c5a5405f80ba017c259814a80bf05d41e9805d0a72001413d86ef00bd01fe29c8b492c810096012812880bf157c1f0405d8006001402e89c907964f740378dbd00be04cc090832d025a01fc5cb822d0e0649443918304825b000c1968121139e26440e7822d0e121b6c250814c80ff10c45ca80ab0259017e002805d13920f2c9ee827b26860f4c003833f0bea131c18c85ff0b9621ba02ec141010a017c02e8005030e0f4c1e5806f0c1a01fc43a9181216607945ae8b5f1306077463c821483cb094400441878282021402e800505320b4c0c383d307960f44032807f0a3e21d48b280092342468c0f2863d16c1061e37681868533061c376818702820f4c00282d704f619240028299010a017c62c827085af061c178814104a6125c00282d703460e4ca5942d7892e1efc442839119550a660d781a70f7d061e1e5800500de4c5c0c382d706164f7413d838d06b23ce45e98bd513322df42ce829886b34b8490a851b114e2452185c0052a422f3498b83d307960f4418542d7a62e0f4c1e583d1000a01bca9082d7061752b42fb8cd085af2f4c5ea81dd13310a66055820683bb02b42cd8206830f4c5c1e983d1000a000ca9088e917a612846f14141830e0f4c0018047008a0f4414c81dd116e05047c893550666511a0eec3d3008e0f448b2906f04a24d520c3c60d008a1bbc24b8013002a011c0c3838f1955061e24b84d7001a0e341e580051126061ca0588a708465c640ee85490581077615281dd09e90a662f5911c84a30f448b2825100be0792128c3d1010a011c001833316c50796859822320de09341298f7521c6468401e84ec82a336f48b3402b942200ac0a88b2b03ca2cec090832729fe09445b941e1805628440f28b3b02420544595832729fe2dcc0f08ca3153909461b58361153a2d1c6c78b5e83cb00ac0a88b2b06ce2d541b588fb153905460a88a9d005607941288b5506ba2d1c14c830904f50a66015825116aa56a414c8b732b4a24a214cc15109662a72128c1512e322a720a8c02b03ca262450881cb000e0da41b18b55168e078413986e716e62c5c59d854f01561e8c1a48151118100ae1288b5516ee07ac54e802b06ca2caa015c25116aa2ddc0f58a9d03ca0a645b995a506b600ac5a383210a4256a214ccb770bce13ec5af425196ee09440f2849084a32ddc12881a303d62a74595835f168e189c95993ab049e2b4a128cb7703d62a740f08b7309ce56943498a11020e0794003923f06421c6419f8b2b16760d7caf48b471072019431382511aa5076634981d905310b2626d8f1e853309cc51241e19cba2cac0f0836b16ed07860f08b5e83cb079413c8b5483cb079414c8b7283cb0e14508868d0942079419083312b522cac16b8a9d06b64b8c5a3879b0f2e579c3c0878705922daa16bca1103ca0cc459582a1800e075c40782a083cb0b5c27284e709b2079216bc5b314210b2650881230d1a0e141b2835b02da4bec5958b4716de05c4ad4429983be1a545af932d27262a741b48b7683cb2ddc54e81e516dd071e0e384dd2945086600d83f303fd))))) (q (q (q (ReplayFast.packedGroup 6 0x41f203ec0650faa0f1409a83d10d2e09e491f81a700320a7417883cd098e316410e828b054605f2032c065068218543068115026a1a5c29c848d0af209cc1c683c511ee32ac20085790c1a0454003851f0aa60eac283807d0d4a04c446f4065826a0f4400c83c502824a7414e83cd04e6006434b923f034e068c651929704f2001c26381ab18b208749d5842700ca1fbc3798bdb0afe426c2b580a082fb426c500414180321a5c09a80070c920bc41048253075a0f3464e4135800e01341e6813525fa0eb429c81411946045cb2b8ccd045a0a220a0c04d026a53f41a0848d113e0464139857909bd04d609a83cd0d32013434b8279000e328c91f81a3034e00641e28c59098e23840d5865327560194213965709c61de44ec88390146405c196836312ed04d608a8341091a15e4139838d1afe045a095c6550256089c77f88f11d1904ae7cf90b108c642e208dc1e1161a25ec63c8b288203040455889ed06562ab2080c10113e60c8c4f7410186620c9c56140eb8546000a047c2411155015600d801301090066303860d01d604040958279000e48fc94b81a7011e006402a8a0f1486337c4b08a8514460c942ce81c30fb6179c2f19251150e1edc341923b00060f9405140558032023c303812b0c1a48fc0d192971946001c0808055065a0ccc5638bad0bce217460d93ab06c62fda02ac6070c1a48fc0d192971946001c8108a9b0bce21745ba93ab06c62d1200cc01900aa023c303812b0c1a48fc0d381a303824a5c0758ca304f2001c08085fd0c1612840a081350aa6217408d85c70b96045c2cc83530cf610c44888fc512820aac0e7413589421fb49d5813502fa20e42ee867a82fb0cb40be8acb12d64dcc551417dae5e30441b18bf4828300ac1968333159230740be836310ba4eac5fc4019822a015404786070256183491f81c1252e328c13c8007020217f4305892f0bc21c341b980190fce096426b85990ff6191c250814100560ccc0be4141a9c219ec4888bdb05563f1202ac08f0c0e04ac306923f034e069494b80eb04f2001c080860b00aa01bc1e583190f2a05040ee81e300320b720eec12b01d6183413c860719464a5c91f81c10346069c02a860b0202023c03783cb063206943ca814105ca09b20a0c00712c629141928a370bce0fec5448b8f19ea29d202ac08f0c0e04ac306923f034a4a5c0758ca304f2040410e85fd0c16015417c8319028227ec5228325146e179c2f18a89171e0d8c2498a5108e626d20a0c0eb0c1a04ac13c805506320404651808f0c0e48fc0d38007028225344a9832512a2178c001972f07ca256a0a0c0eb0c1a04ac13c80550632040410e8ca3011e0be4303923f034a001c305843103ba081c50f8a17064a28542f3886b0282330416e4319805627fc4a782078b3a02ac218820685f3182c13682f910060c6217cc60b24da39f202ac08f0c1a03ac0958ca304f2040410e805504da0be418cc02b13fe31e44a742f98c1a182c72c822724da3cfa172c4e7000e17f430386892e5e14ac3cd878105ca254c4a7895d064a219c0a98951086a257c1c0885c85cb181c63c94e1143e1664269870084db253444189fa80ab1834095929701d609e4003805503c6006416e8b8e83c7181c095860d247e069c0d181c1252e03ac6518279000e17f43c487ed275604d4051826d0e1a2e3c26b81e284db028c003826d09ae325a0a0c60d02564a5c07582790c0e48fc0d385fd0fda04d405181a32756328c00382e506e61a944fb826c826b168c3804055811e181c095860d247e06940d181c1252e03ac6518279000e040410e85fd0c1612542498065078a0eec2e484730aa6028c9d58d8d026a01540a0892f0e1a135c0f1802b146e0c94522414181460d1c0a04055a12a43d4884822700aa1c520a0d0d708ca09b209aca3b140a29444aa91ef1431023e303812b0c1a48fc0d281a3252e03ac6518279000e04042fe860b001205042f385e3022a217423987ed27560be491e8495054e0f2c1e28017026a128405190cf22624474877808f227d04d609a840d0b5d0c2e543807313c90be65c782dd11d612bc1b18c9285bb126c250895d14fe4dcc51041418c161834004812b252e328c13c8007022e21dc0a082150136166423494e104e358ac0838109157509b64ea81e313f62a241b18a5083c71134918412b81d609ec080812b04da001c00286070c1604540f1840d07aa491c26941e3800a4cec26581150c162db430383c505f209c416e862303c50be608a892f0bc211cc24642dd8c16183400483c5000a4cec08a860704e2188c70f42718c9a123c246426d822a1834136827103d624bc094427181d609ec095826d0c1a182c004933f00061284615426d82022cca095c00701d609ec0808115129205a4172812b0b96594423983fe82570d441a984e103461402080c0eb0bfa181c30696072c2a172c23985530f121fb4080826d04f631cc09593ab035a17fc32882548257205441f812b063909b62fe860d0c0e09b4294831c84db17f4303860d107e48fc0d193aa835f0604379410181d617f4306961505b6181cb0385cb0aa61e24239825481d706bc08080eb022a095c12d85cb08e6154c1d982550b1e20ba075c60d022a04042fe825704b60b74303831901ce09ac3d28cf70b8a03ac12a410184ae096c2fe86070c1a) (ReplayFast.packedGroup 6 0x93494e82a905b20f14049822701f61fac30f800724b604ac71f90e71ef246848849183068e022c01881430732015c0bc880525521ab4388870f00ee003c39080c50196038c072828703420ca43e085b1184d05e616c9109068e0aa4026856d231e0eb41b891a482570f3400c82d90552013431e855502f216f409585df0a82158c2b285670f8a1f2c3e381ab21be3d1c86e90e30d3a1ad43d68681075a00c402b8143076e439403b80ad01a216220bcc5550c7a496c87e910521923d3c1cc8057011600c42e987c70d4611542ef80dd0ede440a095c5550c7a16f4a4785de81f742dc85c908d0f564252049d13f219e450431d90ee80cf347c77e40338102019c049929d009e07b41e8824d00660064175812b0baa03ec1d988aa806700641398275049a094c1e88257078a4f740d780d71dfe43a47bd91a90066159c0bc8672835f07b41e883cd05460f143f5825305a64a7417581af20063fbc7ff863d14fe11f42258ffc835f0a8c237800923423dd431e81ef14c22a2453b896507120412049c08107a2019c12b80810126426c1318115003223a40d781dd2ada08a479941af9f2204341e6846f20dd024e049801920ea18540e0906e832f006479c409380ce020400c81970c2a3be404981af044a11bc85c41af88de3bfa0cbc61504d6098c12b825b078a184c1ce87eb129206bc00c825b073a1a943098115295a065c0e1807508de44120e1d4ad032e180429d920b0de247ac0e190e9047246a20e1c46f113a383a0cbc6011f62400c06b8567032e3f020d7c3070792527a086c0190385024e7468f91044a3e7a033c00701020434033809300be0f141268019022a15e4309851f0aa609ec010933b0cbe123c463814e81270934003909b2976006408a801b003a3ce417881c303ba08741e682a3035e372c2028092835f05fc41e82a480cf043404081af0032019a0e7d4390d525432033c067253a0bac0e7821d116204aa0e7c067253a0bac14681cf1a7204aa0e7c067253a0bac146825305a60f3447682a30896195402f827b094621a2033d09b248a08740338115039e0776658913e839f070c1788f390aaa073c7468eb91d3e159c0cb8ec522da23c20e7c1c305e23ce429d81cf206e45b407341cf8c7a155490582290dea251c86741c3a0ea3bfc1149140838311bc7c841b392e60f720d7c08103da061e08a8254821b0f44040c01922d6043482b8081223a0b1c0c390d7049e06bc8b44081822a45a4040801922d6043482b81af9ec2010c1ab4081803245ac0c390d7021a415c1688cf101023f8a0c3c187022a45a20cbc5bd28fe20149b14187862a0436129824d1ec245a486b81871fc600e4416810d22d6499c31e8248821b043487a82db0b96061c7f1882d1ec200e412690d704a645a4560834528360a92086c1871fc620b47b08039049a435c1299169056a509c1a381b301be1684388870f22d6532431a86d10e421cc42dc85e9021a0a141b680f3065644720c3c25322d2093486b8567009649b48b592670c7a082c15482d921ea16f4115418180e62d820becd9b27924a120b7c335202d054650983671401053631f8f8f08de41820a0c045199a021208dd38308960ba2048cde303ca4212041cba30c7e0ae2032c0911946060494b80650032017c0a6808305de03344328273022a054424c811b1706061c0a08c23161624fa0a8c091030209cc08a808310ca1a5c91f81a31056006403280cd05de4a5c02f8c5910a20e940a886772572506c12a4151a8a20502041c2730106024400c814d0d2e48fc0d381a319464a5c032805f000e04540a883a50c060f1c44d8cab0a0e1a941c096990b521d120a8cd8d098e12a42254083812200640a68697247e069c0d18ca3252e019402f800712920d546c3824f0d2e0e941e3874504ce138444d86390105024613c8115003218141a0833f0c2a019402f8697012209cc12a86290b7e005465983a5032205bc0a88141881a05020b7c4c5248e0f520a8c0650c2a006402f81348123017c00c80070af2154c032861504e6045428f8341067e0e340bd88f7074a10240c885cd087e024209acdc3032e18fc03a82cf1f790286b6f8cd680cb006402f8697000e0194937804b252e0604651923f2546068c129824d10ca215c139851f259a595c7358083082605bc645877f000637fc24c84a90d3e01cc0a840838a1a141c20692df07d220340414065803201941a08697247e068c17480ef000e02842638c5904d2173c45e40a1803201941a082730d2e48fc0d381a305d25c6405081350e8a13841e38d49084504d61a68e6b26d502861a081ae80cb04d413c806500be045430a833f014214e413982550af2045c6f58141081a20aca2841419c2a26645d38bd516422df4221800280cb019405081359946045a050c65b022d01f6040825480cb09e48de861500be045c44f86430ba215e40c1882b0581017e1e8813500ca017c0f6929d009e006412683c505d60f3413984c711c208741498d8d02c1017e08a827300ca04d403e860d0c2a0cfc1a0805f1be606440b0405f80fa0cfc10e80650c1a195c1a087d507a209e405081411706017c467822511a105060158a01161a2ca4596959f0b3a239c91840a18682185403287d5078a04d41e88279000e31bc5ed8e152afa063c1d58dd50a2613ac6658f091452)) (q (ReplayFast.packedGroup 6 0xf2021cc1908960e1a020c94b00820bb4032857a80830bc422e403d8a9a0f4c685400b8a9a335c1e98edc8003001402880c304ea010402183a7004e000400590031d1a15648f392271f3e015cad18fee8017010c1e2800100860e9c0138005007a010429d827500a2030c0058efd1cf24dd437c86c1296a04747778efb07063bdc23180191dfd002e02880c300321804101922724461bc4005805300ae42bc09e871d2252461410d830705a20bccaa590fc8003010c002803d008214ec0618f2b1f22000435886bd296a04748339071070641b47c883cd08ae41ba000c0051d3e0e9c01380c300f2000402b813f20c60f0c8374043800a00f4020853b00a2030c040809307521d3436180431e5634d47c84043810200f40208197288d010607d82a900320144002803d0082024c021808104ea4cec06183a9288e1d3479586c30dba52d404f903320ce51447798ca720e2529c6f340fb80a2001401e80410126020413a82792d2e4cec07d9245021a426c302807d0065043600280c326aa3a7cad0902481f702cc90a4041807a001413a82792d2e4cec02883a7004e00bc12a802b0462010418880d50c460b8c07d8247257e32845098b571632291c0e6863081f70e9c013827900a224bc54840d5822e096444f80d5049501061d38007005e009c026827900f60104596874f1c6e075c07788b480830e9c03d802f004e013413c96972676188c54896a32d2e4cec3118a9f005609d458c859d04f22d5c3458a13039a0ba42e6832116e20e2c39e87350f3e49440e3825f16ea0294680403d800a09e4b4b933b049a00f40408027253a188c020926d00f60b648234041800a5a5c99d803d01024a7431180270056013c0f6824d04ea09e4028810d1506010454989e915160a8c07d8a990cae13cc252851881f70b6c08980fa821b001401e8027005609d408689ff0b3a5a5c99d8081253a188c4f484d724a64cfc507410d807a020400281ed0c3103ee547832b04fa3b4c7ab90cf11ea43ba020d13d1506349c4f4403d849a010402880050236030c07d926d007a1b747bc8e7907463dea01ec0510236030c8738f4721d24f7c01e863d0e9a1d2490286c30f52151404f81752546432415b85de80830144002811b049a09e499d80c301fe01040108d2f021a1d34361812b023234bc3a387ad0e9a1b0c020824d0186515c2b3949724fa18d42e08f7b15220b6c1a7410d80a2046c086412b81863de4a2b90e682370e9c00c9266821b093401380c31a5e1d34361810d023334d47a3410d804e34bc3a387ad0e9a1b0c02080510186515c7bc856724fa01ba07dc00500a2030c8018f1d1f62221c74640f5822e09c404d40e989422982072c003020e052a06ec1f301ba237a071c6130af21f9206ec94926d5032e6a18c928127006448f408b8bea00649fb400f809a0f341d38433005e003c0f5808b14262dd45ab84a104f209cc4c5802b18f22c62045c019009a47b41e683a70866001c017800f03d6284c5ba808b18b20734250810f07ce00ac9908b668117082c4478b2c80f7045428f406d8032147a017c02f022a006402f402f8102009c06594fd005e01b400c83c50c7a4612036c3c5230500bea7e804d00da46841e883ad1dfa463c0178019235100be7bc803100ae01ec017913f02862abc16186b30d621cac35e833906d250d203dcf7920e61574166808a80db53f4036801907a2019a036c04d075a01ec036863d0032464203dc63d00df00647bd406d809a0eb402b94fd01260064937808d0062015c0378399075e013406e80e3155e050c35886bd102650d4036807a81c718f48d140dd8c7a0b12049c0190b3e18f483a80f50ab2024a065c3cd0101024e0368438811710e413b806d81ba482202fc8e7088900ee352890a80670d0cb4b831e804f00cc0408027001e00ec00383c503da183418683cd0c2655bc19e8d2927ba08845ad805f04d622e202fc01b022a01348f68ccd1192103c3ac890d073900ee08a945d29761232013c03301020f34007860d07a207b408a90bf1df2009c0d9863d0076001c1e6804d0ea2046471b83c50c8a121201dd2fd192a045a013c00f05aa00ec0f683d100ca045430683cd1df2001c02691ed078a147c013816b081e095404b805f199a387c45f882a80bf001c8e2806d1a25009e026800f0c1a045428f83c505aa00ec30281ed07a2019430983cd1df2001c19080ff09ae0eb402f8077021e060c09888b5105603dc140825504fe099c10281b9171e46fc013900b0b360ff45394077acae3334144405f834606144158e1e8077003c0f683d100ca0f3477c860d009a084c5b6964125fa595c0d18e49105604bc77f84551ded00d60029520801f0f44007909b022a077408683cd003218f4447805f006a3a7c75c82631cf223b401d80771d4a16ec77b403580be003c1e8810d213604540ee83cd006a08a4837903304c623b403b845520d901de08d8832806b0064447863d07a2412c8678035005a098c7ab821d266611542b184fd2271017e00781150a95003e02f929d05b20aa41e8824d04a600640078efd1d723bfc3d58ec4801f0064129824d253a0b641e28093044e496c154804d01f61fac03b90e91ef646148d48075284e022c018839900ae1c44360800f01d24674a6884ad039e56348c883ad234d01de1e6801904a6) (q (ReplayFast.packedGroup 6 0x9e4036806f000a5a5c99d82750042014c0128051267e000409495591c763324084809b25ce0952029d33f0002280c0db890904de12242fa80790b6e32249228dab0036199c3378e5710410086012806f00a2123402b806f00a60014973802080a70144029802500de01b4002933b0416004c0a784c106a9014e012806f00da014a02bc0250129014e2db8051267e123496f4025800a09d4037806d267e07cc1188025012e014c05b85b72c6a045c07e821501365aac1f28c8f08a61cd42a4859d24a20974106820f0cc21342029c06d00de009413a805100ae395403c80531bae0f14206405380a2025c002969708ba1694029405780da01bc0128097000a093413a933b2d2e014499f879500fe014c6eb840d081e0eac26b80570042035459383cd10561e140044057a67e045c07e80f500ae22549764053800a5a5c99f80010896014c07e80f510c24bb426b812703f9014e00281d700421604353805280ff001413a933b2d2e0144073808300fe075c05980210b0210340268480812f001413a969700a2280c484807f0106103435380208107001403c8ead03e609d499d8051267e112c03f83d9081d01fe0f980970afe05fc2a94025800a09340f9827526765a5c037806d267e000401281d72ab202cc0c68e3b0b1a491428185ff09aa00640c891bc80df028403f806f010601b4002933b0542047400c88e106aa0f8208ed33f093200046dc9633205230a2037c11d00fe020c03680052d2e4cec311801900a210342098275267e141c1f5805108264cfc4a1806f0fc50476002933b2d2e020c0368051267e0eac1e28019079a00243ca88e10196188c2799017075a56c2050c24d013d01fe041806d0142047499f85b72c6a0014b4b82750912006410e8ccf0006052c11d8c0925f608ec99f800118fe31f46248b95181631dc1ba838b0b3a083c2f7873f2bda01fc85040a1800e0282049c00707c9020e036933f00020014b4b8093023a17fc39380631a22020c41b802b176e10ac5b38d6b1685020eb2e8c21000210acb1d8082812704ac99f80010696001c0508093166a0cd41948a4111f902860028051267e02dcaac80a125bd04ae99f8001036e2ccc08ec4ff023a01e4723411d84ea1492050c3cd078a0fea036c05100d900f600c80a11dba00f475340a1adc2028208cc019123504361268c3c81f71754a5340df84c609ec19d821c81871274961409f8186027c08a80d784aa001c2bc85528187001400380c303f2027c99d8019117a3e8a061c00504ea5a5c99d8623248a004400c96d8813f027c002933b194e09d413c96970c46045412a9451081e0f8204fc00504ea152499d8ca7022a095412596970762077ca288623000e24bc2f18e6b05de57f41ec409580a20952049c34b00022cd473088fd065a1dc2041c00118d610ac6344079800a38b4686406f8c0610342608094807f00fc6ec405b96a637ec5a8400f801e020c7ba400f878e3dac0078f2b011e182c30a8f7b1eae142c1e98e78801f003c02d926f1e3a183423b8f7a80b701bc007805b08ee3c7202dcf57001e0e9c02d8e7900f23dd43058f7b12260f1c7b580931e7a0bd47a782d908b9024e97382d9001e01e47ba860b1ef611c47bb83a71226184430182e7091501e603c926d1ef5016e007926d07a63dec2358f74808b011402d408f811e020c1e98f74811f020c73c808f01263cac7ab8f750c163dec16382292886003a047c08f0127020c30a8f74811f023c73c8f57027a3c740078f7b0ab64b9c15482d91e9e16f4129824d1ef23d1c31e82de811f39e40478f57027a49b478e408f8106183c7ba408380de01e6235800f80323dec03c8f75001e11bc78e400f80323dec0418f57004e0b0c03c8f751ec2023c1e88e79028600bc08a8f790aaa024c2ef87cd0e5a0ce41c2807b08aa3dcc126800f1a2d024e2de85bb1e9e3dcc16c8832811f020c7ab82c3005e009c08a8f790aaa3cac41a8b390dea1514a4640839ec2009c08a8f790aaa01e47ba926f1e560b3410086f50f5a11547b984671eee0e0ca9e8f6e80f30f347b040599d9e105c7684057857e026c16582b52071014e2ba81248047008c009808e808739ac0fa403f88ee117c7fe400b801643040218063074a05ec3098053061e4f1401f826b2daa112400e84bb08461072029c613074a0874110826b003a00fc2f988708087184c031821f00d63dfc8e9925903e20e940bd81bf03165b5c1c6808301220e940bd871b0fce0eec4a4814f03ae076c5ed403f874a05ec33b81bf097a0fd2005c20d00860894029800b022a18541d2850f00ae016406b803f0796027c03c87570cd101e68ad83a502f60834764950508f601e48b04059841a089430a8057022a247c02c8092813f0aa436785868127045448f82cd1bda045428783a502f619a437b86f50f521eb4a9e8fe1159a0fe47de4079800a36cc7224059822a143c1d2817b03d211bc01f809308960f2c87b839722ae037c2de805900f21bc438e869b0a8e0af404385630ace15941a290d922be514425d94008127024c1e591568127158402c847b00f21bc434e83b880f30454909850e80af3b94b72917280a7010c00586150c7e0e54a23400b841a002a021c0430c2a0102021d045013501060a6843b20b5002e4a58043001500f61118eb28017010404d800b08ee) (ReplayFast.packedGroup 6 0x364083848504a61d3a11ac4b3085e0da455a80d9156e048c24e88af1519081627796ec82830de42f787a681c7038c3c8413381fe063a02ac05d008a104a023c0190b7e09340a083d307a20e944da8047040a147402a8d39026508161e883a511620bbc98b4141808e0f4c28e81c7028200d40798ca318b2086a0f9c425032d07be51a814d086228da0e2c2430f31068612b8196830307341c587390dae2104992417f98d6278c028403380060604019417da65e065a0bbd3dd032d04ce0d0831682172eec0c68431177103f656a952b086206a207dc4c103f5033e59983de80eb0acc03a40bf80e61a42054ca39031601cc596409b80f204c419685f5012d01fe43f819680b355ec0cb4053802e014c00c83d3022a017420980450a99014e1e880179da6014c76c80171d9a0f34131800908ce3b72029c263002e3b34029804d1dba0eb47688e75002e3b3408a8edb0aaa18f46bb83c500b1014e04d8edd002e3b340298ed10706118c76a40539cea04540f78eda802f005c08a8eda802f005c76c847100a5005e76980171dba11ac0048e7500fe3b443ad82d680ff0e9c03f824d074e02a474d80530bb21d2c07d8259288d02a61d382631dba17e4766407f80a63ad42c180a9013601fc12a40a988ee3b3203fcda70c763b02029c2631db900e60018053096600e2029c03900a60c8459984ab0115014e0a58053015231145a58073039601fc0998c4a80ff014c03f8c4702462d2c36386d7020e1fda054c10b00721a5425591fd034e109c1d7803900a601fc6238b4b0d2a12ac8fe81a50966052c0918073039603f424e8107028e1b543be848707c21c9c5fe407f80fe00e425280a9029617ec07e8df5067a307c4518d3081530ac401c4071806201c4a6f407f8072000c06c8c4500a6072c59981f300fd00e662480530006312c10080bf03a605dcae482490f361e740cf80a9014e1b5c3648147019e00e4624820111de23cc081823529bd05de250800280ff01fc136823a80ff000c03f8053017e5c0c625407f885201fc291802a8217169c0cb40fd8296032408584ab022e000c07e8c47093a017405f8e9081fb05dcae9857d068603f20bbc0d903e6312c6228053029607141d780bf0ec90326064817f179205dc1d7841b0ed61b3421780ad04e905de0be8bc702ee1264515849d182e2f0a0bed05502ef2efc064817f179208145588177178e139c0be83d7085e0454afd8027163d09d613a8a2a82ef12ac10280c902fe2f24217956302ed09de1d78764840b28ac0bf8bc9019210bc0568205178e1a243b3879d0d9209d2102d747177d03265e4817f040a10c45e38bc1177e4efc5e280d9178612ac2598e490c5e28ac55882271796558c09181550c3612749878d330192176a102cbc1040a036425584b3178628acab18117093a3ffa102c197040a2f1c5e485a714562efc2a8932f27ba2f0c5e283af0246127cae4879b0f024e5213ad38f163d09c604a8adf08622b82137c0190d1e193a136c01900f5073e0e781d706ca081a125c24b000909a69c6802a84c7183400b425d8cea0c4a12dc1152525096615685ec817f02fc0294253866a2e7a127c431076a11fa125c43700dd092621888b32e0106fe9ee81be813306d404c403f807e0202048c01907a60f44048410d80ca065a071c37b01560bf2000c0010219037e00080de800f001c071403b800e00ea03bc00700ed00de000803684730004185422d800e0e02115c0010d7108a6003851283cf00040f3422780020f3a111c0071a2508860008898843f0004140421d800e0e6a10dc001088d0856000844081ef000407b421380022002097c001025d081e0008712840b000425b4203800e0f9a100c0010c9507e60008dd483eb000440341f3800213c20f8c00711b902ee00380ba83d7000470a41e9800e232a051c001014507960008cca83c7000481741e1800225fa0efc0011e4d06a600081a883bb00044ec41db800227220ebc00117b5073e0008778838f00046d941c3800e24320e0c007129106fe0008838836f001c43540f9800203e20d9c007101906be003880a835700044b641a1800e1f5a0cbc00104f506460008962831b00044ca418b800226920bfc001132d05e6000899282d700044ce414f800226820a6c00112a1050e0008982827f00044bd413d8002259a098c001130104ae0008954825300044c641278002263a08ec00112b5042600089bc81bb00044b240db8002276a06ac001138902de000899a816b00044d140b380022662058c00112d102860008960813f00044c54097800226a204ac00112dd020e000894c80ff00044e840798002255a037c001137d01b600089c280a700044dd40518002271a019c00113a50096000899e800b2704000c033004a0014aac81d7109a000408a8051024a15dc206405180660eac000802500a2001468880b52676564402984bf005317d40144053804a075c170405185420092019c033004a00141fb8051000a00940eb80db016202d400080dd0c850146002933b004a000407992e72b2100ce2db8025804a09e400280010c1a014407981ed0c524b9c1a183d50c0a093471680110066014c02bc3bb19a1014e00283d514920f02028c007013e0014000806d2676045412a85790aa6197c0a7400b8642002a012c615000100861eb87b88003)))) (q (q (ReplayFast.packedGroup 6 0x1cc03340c58b36106c92591e0817700146288a5b085e01cc3b2409d8072016c136805114c2072c039869509565d1cb20809d15c6069463280bb18be127409185db00e210dc32e921c817709b402880d90f2a315c0bf82768017002c041408f82c60ecc9a740718246041c24e814680b72d2c064974716a6281c1368b570a9e1e74364802b0262032406684a118f22c4427280bb167e187434181cb00e248dc5a6932f084a0f5c02d4071805604c443e8879140e02ec59f80c902ea12841368b570a9e01c40668361004a1e8c3cb80dd018a023a06ec02b04da2d5c34180bb167e0ddc0988a0703960d2417f92b5166204e45a7833d09520022038c19d02ae056c127807104910336098802b086212cc5a940c9817609b454840bb832e55ec13680bb032e042c503802b02622d4c21886890ece1e5c3c3879b0f022d4426c84a11526141c0b6919f09522d3a05dc4ab032e590411f81a303820d5205bc3bb02ed02d604a9611012d02c699780388117033404540a985d246f401240a185da0abc012408b85de0092041c29d05e2009203cc26d01ba022c041806506d201e2045c08b04da0372045c0650322022c05080f709ca02a4051811d0b3648c2054c07906ba04ac1b38025032e0c2411e408b80f20d740958d8f0005009607a80a901ca032439e86cb016202ec01280b703a212ac317808b033e034c09b813b1ffd022e04580a901ca0324b7684d70d2a12ac04e80b10176009439e87330d961cd434580b7016a07441ba826d02022afc4218847157204a417f9337015602b41eb8aa1084a2ad2094c1d1033a05640ae885900e2034a080c0a901921a54255809d04da04041b48be88203022c05480e52dda135c39e86e10e721b5c39a80b7016207441ba815505fe041c14c9390811702a407280c90d2a12ac04e873d0e661ce43c080b7016a0e14190832b0232022c0808ba902da2eaa072c0bb016e02d41c2826d10a61d3a064c0bb0162009405b80b501ca0ff459040bb816a2af4136836917dd02de05a826d0a6902d625980a881675a7c3c540b1815202cc25980b081670194064826d029d02be00c88e0815302a405d80c9015e09b4059812903160d74085818c816702dc05980b5004a02ec06481d52e5a1e8c39f80af027e28544298b0c827f02dc05980b5004a02ec06481d52e5a1e8c39f8819015209b40858c9b066a0a0a085c1c12d1902a605b80b3016a009405d80c903aa5cb43d1873f015209b429a8853151902ee05780a9017609cc55040bb84e602dc05780b5016604a450a928509421e743648b0d016602d4344802500e64e3c0cf8ca306424d7205bc0b70166136427280a9022a02ec55f8ab90296189413740bb816602d408a826d07b6062c33f80bb07ae0f8c0dd8bdc815f02a405980af09ae13640d0810b04b618945e881d91571042e0d080b3015e139405483db157e1e8433f40b781661284272826d147102be12b8197016a02a40598689004a042c0588ca3029a23ec1908767094204fc0bc879b0f2e083caf4872524a24fac05780ff02d6116c05b410b816a1674a7080b2815302cc27380a9016a16740e48025246102a6085826d04e6032405980b509ce05d40af83690a6a02a433e415f8192053e1b4818a821704a4586810b00e62852085c0b50166139c094867d142902d605a80f580ca032205ac26d17de02d405980f503ae07ac1c283690c822af429f8a3717ce4ec425087970f0e00845f08123262200aa07ac0f5019202d408580ab04e62e02085c0b304da2fbc3428a37016a074c13486c90f3a1d9a07aca370166128468c802a81c710dc0cd40bb89ee059c0c784cf10661042059c06501760c8405940bb9652053c5f58025004e02ec07180c9146a1a2c03983fd08da0602071cbeb029e009451a827316fe110c19f8bac816703240598a34817728d407a8ca3019202ce0a78b291aea01cc029402580ca02cc05d81f9004a10c4064836904da2fb205dc0b3004a10c406481d103ae07ac08a842f03ca10945bf826d146a2fb4207840d09ae13dc1d58be50c3602ec11a80e3096257c43ee8d7527a5038e2ce81150f1a1e4438b873f25121f6c40c8231041a0c8410e888a817707ac08a840f09ee2f9420683ab09ae075c2128b7f095213e41e18bdf01761084091866f02d2042c3ef815f01c507960598025086203240eb81eb085e0f5c1f18be504da2fb433f861b03de2dfc2ce8a3504b212642548bdf086e048c25888af0f161e343c0871702a6079437f87da84b302cc012843103ae07ac1f18be504da2fb430d867f07ae032411a84b10f221cfc6ba8818846b10d421b83ef17bd07be05980250862075c0f583e317ca09b45f6861b0cfe0f5c9ee9705075e2f7c21b84b10f161e040f2cbdf146a0794b0740b3804a019411a80c8804b0094136818a804b07bc01282590d2a12ac04e80b284b307bc01281eb03ae0f8c12c8489036a4c9a12cc1eb03de00940eb83e304b207bc01281eb03ae0f8c13087a106c607e2130c0c906ba0966130818c83df09640a781d70c3607bc2a784a10f361e5c3c0878704c600840b5821102a607e447d8178804312a424483ef077606d421a80210845098e12c814f03de153c3d1873f0192214c09f425980ca12cc0648369016108d6259826d0a6a12cc3458385085e09b411a8bdd157e) (q (ReplayFast.packedGroup 6 0xc841eb80252ce61082029c4150dbe035402880050426186c02981270b3a03dc295879724a21e1c010806f0496066425893070fba067412f4053800a186c21293dd2e0a0f5c1d7806f049612d42588195016500e60ba8031003e1b7c024811500b6016402880050426149c3cb87870072014c1eb95fb004d014e30d93370326014a02cc03100b23194030801f2e02016c4d7806d18ae05dc05b83af01c6317a036d7010f3a1b24056938f14c10166018801f135e016c030801f2e021e743de805902ea00c40368071014e009c119800e80e35c043ce86c9271e296a036c01f0dbe007c02d81150c36074c0ba805280c305d4018801f0dbe045402d80d518d6318c6d881d30c36014a02cc5850b61014e013800f023608cc044808d196900c600f8049006201640cb403781e60092018c19700a6016c039801f00621b7c024803700d900c60cb80b10062014c00f805b00c201cc4f98a6114be295c274955480c30124103801f01aa02540f181090b36494a018c053003e012402d803100b303dc06a8039265e0162018c175006212b436f807314be0184036c0b114ad01860e9859b08322404180897480a7007c36f80612a36065c02980b118a9014e00f805300c2065c03686df2a36074cb8082490f36067c36b803909ee4cbc52b8133028d01b636f951b01622b6a030c19701aa007c0248039265e03dc02cc20726420422029c039003e014c0288da30f3a1ef406a8049032e4cbc10381090b3616d2029c049003e014c103817d0401014e00f86df2a36012407c852f0f3a00e436480d30156014c62b932f1721014e00f81970dbe00e4a8d932f18aa13a433e8a56803f012400f826d18d1007e0248c6700b6007c029820700da314c056806101f22974039938f0eca1b1c36283af0dae4944038836318b6309475687952982016446a81ad2cea1f82030c0f900da12a452e8c5b00e64e3c9ab807080a7007c0ba804900a609b46b24053809201b402d805300e62972029c04904da31a400f80f900da016c52e810700a630041a58121028a0d8c36a8c2524a21c8c182823d1719014e1368c6900a608bc62d405381f201c436a877d0f0e05b41b18c6102e2309200fc04900da016c52e8073003e126404d806100a602141a540618136012456f8061003e06e40798115091206d46d791cb04aa07c412081968137012456f801f18ce01b452e81cb00b601cc1038c53246e1d9436383af0dae06e475687950696047c9af8dae80c3007c0248c6700da29740e5805b00e635ec029834300c2081c6298765075e3ab40dc406180922974036805b00e635ec029834315be09b40308196810b5bf40dc406182e60594042401f80922b7c136806d00b62974039801f1af6014c1a1817302ca01840cb80858fc20c1c060406180da072c633820718a648dc3b286c7075e1b5c756934118b5007e024806d14ba072c02d807318ce026c00f820718a648dc3b286c7075e1b5c0a3811f02461e5462d401f80922b7c030811101760f4c0068085036e007a05dc04904da31a4036805b14ba01cc08a809d003206c204ec3c702ed018604d804914ba01b402d807300c202ec029800d0f5d018604d82a900922b7c036805b14ba01cc2548daf1d2212243ca804700c20dbc1038b628137012456f8a5d00da016c03981cb18ce03fc04d8daf09121e54103827718a5026e07f804918b6026c3948a5d05522b7c136806d0396016c039810301764d0402986d5067a1df43c38c01013a0c0c10b88668177012462d8adf00da016c52e8073022a0d2c6d786bf0226112c03f8115008e082416d87752d9e0eb426484f711f210dc630409b80922b7c1368c6900da29740e5805b00e61b6c3999341069636bc393809b1849027663480ff0137066463082bb0071024624d8152809301241368c6b0122318c30d80d50072016c2c58a5f00e612acba3964115c206940aa85db18ba036437284c318aa10d4056968b0f220d241b58c0302260092048c2050071019e99c83d703e5012601c8067277e036404e804900de001403c861b093a048c25597472c821d0404a81a7020e0844048878b0dae0524190809b05ed012604e803904da012425597472c8227cc0d1836b004a2334434404980b6019c06c8039277e01cc34a84ab2dda006402481970b4e109444e84010b85012600681c700923164101409186d600942f1809280cf12ac033809d0072016c0488c4f2d722b6c08484a714ae02fc62840918122019c01c96b9013a1a0c2cd842f012a01bc25380052c8205040d2836b012e009439381aa8123019c08a80392d7202740488095021201bc2cd801923c2017c3e084ef0e664c3c00240918072016c01383a700ce0454b5c809d01762b6c06283d5008e024400c805f09de534414d836b288d031601c805b004e0e9c0cb811525e60f2c0ff801b017a071440840bb8072016c01383a7013a0454341810507ae1032033c039094e5ae404e826d00b65bb4b2085f30dca130c26b82270346069424a8435075e02ec03380c5085e2b6c52b81552d160dac3c880250dc6044c9c88bff018e0d22062c09502125a2c1b5878d004a1c5c0898097035233643f0812680cf016c01c84a72d72089cb2081a50be612541d780bb0dca10d408a809d02320cdc00c8067012a0424b45859b0ad21e32033c0c514ae) (ReplayFast.packedGroup 6 0x3164057819708ea09b408a825503ce06cc17b80fd21362a4200dc019078e316403280130152012c0cb801d0bea06f400d401d849a012c0cb91d32126086c29996571b39006e2fa8042802b00641e38c5900ca065c1368013002a02a4973804b049a043c45591d300d6240c2fa831b022612e41f88503239500560cb80af2d1a316408a80ef1b4e21fc12a800504ca079cafe80150446009414f852d170a21d200ac3bd00d223240ed84e28027006400a808b00ca065c00d800f00260464b82801c8027006400a808b00ca065c041801b0012003c1ea8c5900260824126925d0a661c041109093052210f410c8162803700241e384ab09524f742258020802b00640418013001e0064032808b002a02bc62c8209049a065c08a800907aa103400d85f30aa20efc122802302c60a9c1f6828e804708242ea8297046e086a00dd25d0a66024c14b8202802b01940cb80190116004c007811500120f1c25584a90c22180c206844b0fda058c44b826b007e408c0df401380320454004801b078e12ac25486110c06008c041820b0826103400980151c8a1fb4032819727ba04940e7803e80470064004808b089601940cb93dd0043076c01f401b8036006462c85510032022c0048cd080370084007801b023200760ed80ea8037002400783d5004200640458c59004a07fc979801100360074483820b0c421a540fa4021801e009400c811500120f54041820b081a0194136801107ae007c01083c1023221443408023054600a419796688047007c024802480430f5402b808a801f017408a8009081a003c02e8009008a08aa007c01907a6011c00480a102f62b341d240098032003c13683cd078a2384004810d27ba5a343ec93cf2af6008c0d181ad2c821e54931957b01c2141c0b0400980ca0f140bb83d1001e01941e683c5004600240108196801300240cb4021801e0f3447081151c364fdc2f881b3011e0714200825d25fa022a004c01f04da00840df80a3066a002400b84a100e6077a010c01f04da0e9c013802b1b9a0a8c0178021013e2d9c5ba8a470b3631d475680ca805300ac03c81051415008e00783cd11c2019400f826d022a0f141e883a7014a069cb2081970046020c027820b0132023c1eb8029004e0a8c015868b01a2282a014c1bf03ba028c1d6816e80470f340078065034e59041e281b50f2a065c05e80b911c209b408a83a7009a09fc24080f10152039c0fd820b02c6023c0d78243075a00ec0fe8023019600bc80b88610695008e88791b5236618ec8754021804e00ac017807b16ce538c04f400f80ca003c0f6860d022a0f141d38613032e007c9ee802100460952010c26d004e00ac1908e37004a0bbc0178a131bbe2d9a007c065032e003c0f6860d022a0084012861304aa37cc011c57904ce0162010c00f03da045430980d7032e045412a82670f9d003e032800f079a0f140f6811504aa013407f8321032e007c07b93dd037e0904132826703b6028c114826d073a07740e18687081e085403b87390e7a223436b879f023e1fdc061854f01b5003e0f683cd022a003c12a80df078a14e40cb804d048208a411f93dd003e10cc13680ff06420f4419e8021152204bc43481a900625c4c24e87c28043008c83f80210b5a00c2011c01f005619ac59b87e8801f07b408a804d00ca01fc01440058046065a001c61500ca12ac0018063078e045400c83cd00a212640cb8005013a09ac09687450312141c0ba8111030a060c44687c9005a021c00780a3066a06fa001c003030e014c00c800301520f1c24784e100ca18440f380598b9e058a029c0510032000c0548295030e091c0b140038956014c2558da700a20e1c025811500320f3424c80ff0a9204b42548065032e001404e8059030a06bc0f4888d0036047c09280030476033a02cce6b2cae03ec2864053809603b4029400f810214dc007405380a204b425480650c22180c0b192c1032e071411681af0a0d01461e386150956045c0288ca3032d0146973826d004a1264139800500a200644474051804a4f74024c36703b900a601483428067005c80b80328073424c5b34031847e2b52010c01f035221a41298a90803f007c00286d9003e09b400280e9003e139400f8021009200140dc80b72aaa3a0a010c005003e128403c400584da001401c801f0dbe0124010963500621ff4295879d0d92016c0298ae300a22982029c0210062012400f86df2c6a1ff4295879d0d92016c01c800500a62b740288a5a80a7001401c801f0dbe0124010963500621ff4295879d0d92016c0298ae100c20f5c02c955515b5018630d8cb5033a4e3c4f94059ac6a14ac570928f084a2a9a029c01f0dbe0124010963500621ff429587970f0e4ce41eb800500721e74364805b261e014452f928f2aaa296452b8a1b07761962028c0730cfa198c1344005803e1b7c02480212c6a00c43fe852b0f2e1e1c02d8051000a0254b45836b0496009403c81a91bea02d419680968073007c36f8049004258d401887fd0a561e5c3c3820704e200e4218805100ce001201cc049040e0084138801f0dbe58d401887fd0a561e5c3c38c6b00ce318a010c031003e012402d8039040e014c0e9843118d6318c6d88a5f0592186c039879b0f2e1b5c3c0877b0f0e008462e8e7f033602440cc9341096211e41d78c03184e))) (q (ReplayFast.packedGroup 4 0x3c2598004801f004c00f826d0056065c3a78a91047e005c0078a4729c600e2007c26d0e9e2a440cb823f002e004c007801f00560da4547832b047a538c54b4013800a004cba381428027007c136809f06d204f2002c26d001e00540028b75173a007a002c01f000a0cc41958025003e2a440098017167a0da45474017851a1c9c0d6834e800b007c0e6802b2d561cf43cf80050a9e027a00ac26d002a13341288768802b003c250801f002e00541d04017803e09b40158431013e07841b38165119a009200ac3210005004e11f810c801f019400f826d14263f9c0a8836904a227a2002c5192509000e0078009000a0f5400a8065003e09b4009800f0032045400484990956027400184130066076c241805f05f500560028065032e007c1368013001e006408a8009002a0f549ee84b30932000c209854303b6017c523801720360e8411c401580ca065c009811510fe369c002826d001e006400483d50006104c8e5803301ce2cca002c01300320f1c62c801b0966007405492e70096005408780050406144200ec01b096601940cb83c7015e5a3400c826d002604546d3887f000a0094316852c800b019400c83c718b2001400d84b3032e004c08a8009035e088c00a80691192104a00dc3c700ca065c009800f0032045400d8da710fe) (q (ReplayFast.packedGroup 3 0x44a2580170d42000400781fe802f185430680090269001630686150012001200ac60d001200dc30a8005800a0102009c0050535003e1548a488017099c0864005822a07dc002800b002d001600781f7002a0aa4a23821f000a095443f8243001233fc00986690ab218340b186f722e616e43d494ae802b00943068014802f0064054401580160b3403a400b80120014005810d022a07dc43f400b80160454012801903ee005403e853c802b003c0fb82cd0079002e00c81f700060b54002800b0c2a000a009c00f1dd20894855400f8012003c08a8054801f003c00c81f70dda0bc2007c025006a006429e400580ca) (ReplayFast.packedGroup 1 0xc032800d0c1a1854000926f0012045412a800b000e004a000c009002a18540028ce9049a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36249 : (runProg 6 (evenMask 217) (s36249,get4 s36249 0) p36249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h30 h38 h42 h70 h76 h84 h86 h88 h94 h100 h104 h106 h116 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u100 Z2681 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2687 100) 116) 124)
  have u120 := (R u124 (R u116 (R u100 Z2690 100) 116) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36249 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4016 u38 38),(R Z7154 u104 104),(R u1 Z3 1)⟩,⟨(R Z886 u22 22),(R (R Z4923 u76 76) u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1955,Z5604,Z1955,Z1955⟩,⟨(R u124 Z3101 124),Z6556,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4218 u38 38) u84 84),Z7286,(R u100 Z174 100)⟩,⟨Z1241,(R Z5047 u76 76),Z1241,Z1241⟩,⟨Z2210,(R (R Z5815 u38 38) u120 120),Z2210,Z2210⟩,⟨Z3264,(R Z6730 u70 70),Z3264,Z3264⟩⟩,⟨⟨Z462,Z4536,Z7611,Z462⟩,⟨Z1363,Z5183,Z1363,Z1363⟩,⟨Z2394,(R Z6087 u70 70),Z2394,Z2394⟩,⟨Z3506,Z6869,Z3506,Z3506⟩⟩,⟨⟨Z693,(R Z4773 u84 84),(R Z7777 u104 104),Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5428 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2750,Z6255,Z2750,Z2750⟩,⟨Z3719,(R Z7027 u70 70),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4074 u76 76),Z7178,(R u65 Z27 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z4960 u76 76),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R Z2024 u104 104),Z5655,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3151 127),Z6608,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4326,Z7342,(R (R Z272 u22 22) u38 38)⟩,⟨Z1283,Z5088,Z1283,Z1283⟩,⟨(R u42 Z2255 42),Z5935,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3320,Z6758,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z518 15),(R Z4620 u38 38),Z7647,(R u15 Z518 15)⟩,⟨Z1394,(R (R Z5226 u38 38) u84 84),Z1394,Z1394⟩,⟨Z2454,Z6135,Z2454,Z2454⟩,⟨Z3559,(R Z6899 u70 70),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z741 15),Z4822,(R Z7825 u104 104),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5503 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2826 63),Z6347,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3763,Z7062,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4132,Z7223,(R u1 Z44 1)⟩,⟨(R u86 Z1052 86),(R Z4983 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2122,Z5704,Z2122,Z2122⟩,⟨(R u30 Z3197 30),(R Z6647 u104 104),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u79 Z346 79),Z4408,Z7391,(R u79 Z346 79)⟩,⟨(R u30 Z1300 30),Z5115,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2329,Z6008,Z2329,Z2329⟩,⟨Z3378,Z6806,Z3378,Z3378⟩⟩,⟨⟨Z581,(R Z4710 u120 120),(R Z7672 u104 104),Z581⟩,⟨(R u124 Z1433 124),(R (R Z5249 u38 38) u84 84),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u49 Z2514 49),Z6166,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3620,(R Z6928 u70 70),Z3620,Z3620⟩⟩,⟨⟨Z758,Z4854,Z758,Z758⟩,⟨(R Z1817 u115 115),Z5534,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u49 Z2930 49),Z6454,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3831,(R Z7100 u104 104),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4176,Z7256,(R u65 Z118 65)⟩,⟨(R Z1154 u24 24),(R Z5011 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2145 42),Z5743,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3247 63),Z6684,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4472,(R Z7468 u104 104),(R u1 Z415 1)⟩,⟨Z1329,(R Z5145 u120 120),Z1329,Z1329⟩,⟨(R u42 Z2355 42),(R Z6052 u70 70),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3456,(R Z6841 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z645 79),(R Z4747 u76 76),Z7747,(R u79 Z645 79)⟩,⟨(R u30 Z1507 30),(R (R Z5284 u38 38) u84 84),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u49 Z2610 49),(R Z6207 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3668,(R (R Z6994 u70 70) u104 104),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z794 79),Z4894,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1896 u38 38),(R Z5574 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u124 Z2992 124),Z6490,(R u124 Z2992 124),(R u124 Z2992 124)⟩,⟨Z3885,Z7129,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4038 u120 120),Z7159,(R u1 Z8 1)⟩,⟨(R u86 Z907 86),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R Z1971 u104 104),(R Z5619 u38 38),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u124 Z3110 124),Z6567,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4234 u84 84),Z7297,(R u1 Z199 1)⟩,⟨Z1259,(R (R Z5055 u76 76) u120 120),Z1259,Z1259⟩,⟨Z2217,Z5834,Z2217,Z2217⟩,⟨(R u63 Z3272 63),Z6736,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4544 u120 120),(R Z7616 u104 104),(R u42 Z475 42)⟩,⟨Z1370,Z5189,Z1370,Z1370⟩,⟨Z2398,(R Z6100 u70 70),Z2398,Z2398⟩,⟨Z3514,Z6874,Z3514,Z3514⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4781 u84 84) u120 120),Z7796,(R Z719 u70 70)⟩,⟨(R u30 Z1619 30),(R Z5445 u38 38),(R u30 Z1619 30),(R u30 Z1619 30)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6280,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3735,Z7037,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4092 u76 76),Z7183,(R u65 Z31 65)⟩,⟨Z984,(R Z4967 u76 76),Z984,Z984⟩,⟨Z2029,Z5662,Z2029,Z2029⟩,⟨(R u127 Z3162 127),Z6615,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4356,Z7358,(R u15 Z305 15)⟩,⟨Z1288,(R Z5093 u38 38),Z1288,Z1288⟩,⟨(R u124 (R u100 Z2276 100) 124),Z5960,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3326,Z6764,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z531 15),(R Z4640 u120 120),(R Z7653 u104 104),(R u15 Z531 15)⟩,⟨Z1399,(R Z5231 u84 84),Z1399,Z1399⟩,⟨Z2476,(R Z6143 u104 104),Z2476,Z2476⟩,⟨Z3578,(R Z6907 u70 70),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z745 79),Z4827,(R Z7832 u104 104),(R u79 Z745 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5515,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2855 u115 115) u120 120),Z6410,(R (R Z2855 u115 115) u120 120),(R (R Z2855 u115 115) u120 120)⟩,⟨Z3774,Z7069,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4136,Z7230,(R u65 Z65 65)⟩,⟨(R u86 Z1059 86),(R Z4991 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2131 u106 106),(R Z5721 u38 38),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3215,Z6655,Z3215,Z3215⟩⟩,⟨⟨Z360,Z4419,(R Z7416 u104 104),Z360⟩,⟨Z1304,(R Z5124 u120 120),Z1304,Z1304⟩,⟨Z2340,Z6016,Z2340,Z2340⟩,⟨Z3395,Z6814,Z3395,Z3395⟩⟩,⟨⟨Z588,(R Z4726 u120 120),Z7677,Z588⟩,⟨(R u30 Z1455 30),(R Z5257 u84 84),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u113 Z2534 113),Z6172,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3637,(R Z6941 u70 70),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z762 15),(R Z4868 u38 38),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1853 100),(R Z5539 u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2946 113),Z6462,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3847,Z7105,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4188,Z7267,(R u65 Z129 65)⟩,⟨(R u88 Z1161 88),(R (R Z5025 u38 38) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u42 Z2149 42),Z5749,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3251 127),Z6696,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4498,(R Z7473 u104 104),(R u1 Z426 1)⟩,⟨(R Z1336 u94 94),(R Z5160 u38 38),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2364,(R Z6062 u70 70),Z2364,Z2364⟩,⟨Z3463,Z6846,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z656 79),Z4754,(R Z7752 u104 104),(R u79 Z656 79)⟩,⟨(R u30 Z1516 30),(R Z5299 u84 84),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u49 Z2713 49),Z6216,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3686,(R Z7000 u70 70),Z3686,Z3686⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4904 u76 76) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1905,Z5580,Z1905,Z1905⟩,⟨(R (R Z3016 u106 106) u114 114),Z6535,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩,⟨Z3980,Z7133,Z3980,Z3980⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4052 u76 76),Z7165,(R u65 Z19 65)⟩,⟨Z934,(R (R (R Z4934 u76 76) u84 84) u120 120),Z934,Z934⟩,⟨(R Z1975 u70 70),Z5631,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u124 (R u116 Z3114 116) 124),Z6579,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4244 u84 84) u120 120),Z7322,(R u65 Z232 65)⟩,⟨Z1265,(R Z5061 u84 84),Z1265,Z1265⟩,⟨Z2237,(R Z5857 u120 120),Z2237,Z2237⟩,⟨(R u127 Z3293 127),Z6743,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z502,(R Z4592 u38 38),Z7625,Z502⟩,⟨Z1381,(R Z5211 u84 84),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6112,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3524,Z6883,Z3524,Z3524⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4804 u38 38),(R Z7802 u104 104),(R (R Z723 u70 70) u94 94)⟩,⟨(R u88 Z1652 88),Z5463,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u86 Z2788 86),Z6300,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3741,(R Z7046 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4106 u76 76),Z7192,(R u1 Z36 1)⟩,⟨Z1023,(R Z4973 u76 76),Z1023,Z1023⟩,⟨Z2050,Z5683,Z2050,Z2050⟩,⟨(R u127 Z3166 127),(R Z6631 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4372,(R Z7377 u104 104),(R u79 Z328 79)⟩,⟨Z1292,Z5104,Z1292,Z1292⟩,⟨Z2316,Z5984,Z2316,Z2316⟩,⟨Z3353,Z6775,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z556 79),(R Z4684 u120 120),(R Z7660 u104 104),(R u79 Z556 79)⟩,⟨Z1406,(R Z5236 u84 84),Z1406,Z1406⟩,⟨(R Z2501 u104 104),Z6148,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3602,(R Z6916 u70 70),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z749 79),(R Z4840 u38 38),Z7839,(R u79 Z749 79)⟩,⟨Z1782,Z5520,Z1782,Z1782⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6423 u104 104),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,⟨Z3816,(R Z7075 u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4146,Z7234,(R Z87 u70 70)⟩,⟨(R u86 Z1109 86),(R (R Z4999 u76 76) u120 120),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u42 Z2137 42),Z5727,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R Z3225 u94 94),Z6668,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4434 u38 38),Z7428,(R Z377 u24 24)⟩,⟨Z1308,Z5130,Z1308,Z1308⟩,⟨Z2344,(R Z6030 u70 70),Z2344,Z2344⟩,⟨Z3418,Z6821,Z3418,Z3418⟩⟩,⟨⟨Z618,(R Z4737 u76 76),Z7683,Z618⟩,⟨(R Z1495 u94 94),(R Z5263 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2538 113),Z6188,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3644,(R Z6966 u70 70),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4873 u38 38) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5554 u38 38),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u113 Z2955 113),(R Z6468 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3861,Z7110,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z146,(R Z4200 u84 84),(R Z7274 u104 104),Z146⟩,⟨Z1181,(R Z5031 u76 76),Z1181,Z1181⟩,⟨(R u42 Z2153 42),(R (R Z5793 u38 38) u120 120),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3255 127),Z6712,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4518 u38 38),Z7573,(R u65 Z441 65)⟩,⟨(R Z1340 u94 94),Z5166,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2377,(R (R Z6075 u70 70) u104 104),Z2377,Z2377⟩,⟨Z3488,Z6857,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z660 79),(R Z4759 u38 38),Z7757,(R u79 Z660 79)⟩,⟨(R u30 (R Z1525 u22 22) 30),(R Z5306 u84 84),(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R u113 Z2731 113),Z6230,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3691,(R Z7011 u70 70),Z3691,Z3691⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4909 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1912,Z5587,Z1912,Z1912⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6544 u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,⟨Z3994,Z7140,Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4062 u76 76),Z7172,(R u65 Z23 65)⟩,⟨Z960,(R Z4954 u76 76),Z960,Z960⟩,⟨Z2001,(R Z5647 u120 120),Z2001,Z2001⟩,⟨Z3124,Z6588,Z3124,Z3124⟩⟩,⟨⟨(R Z244 u70 70),Z4318,Z7333,(R Z244 u70 70)⟩,⟨Z1274,(R Z5068 u84 84),Z1274,Z1274⟩,⟨Z2242,(R Z5867 u120 120),Z2242,Z2242⟩,⟨(R u127 Z3300 127),Z6751,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4608 u38 38),Z7643,(R (R Z509 u76 76) u106 106)⟩,⟨Z1389,(R Z5221 u84 84),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6124,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3542,(R Z6889 u70 70),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z730 15),(R Z4817 u38 38),(R Z7818 u104 104),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5480 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2806,(R Z6323 u104 104),Z2806,Z2806⟩,⟨Z3759,Z7052,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4118 u76 76),Z7215,(R u1 Z40 1)⟩,⟨(R Z1045 u22 22),(R Z4978 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2095,(R Z5695 u120 120),Z2095,Z2095⟩,⟨(R u30 Z3190 30),(R Z6636 u104 104),(R u30 Z3190 30),(R u30 Z3190 30)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4388 u38 38),(R Z7382 u104 104),(R u79 Z340 79)⟩,⟨Z1296,Z5110,Z1296,Z1296⟩,⟨Z2321,Z6000,Z2321,Z2321⟩,⟨Z3372,(R Z6786 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z573,(R Z4698 u120 120),(R Z7667 u104 104),Z573⟩,⟨(R Z1420 u60 60),(R Z5243 u84 84),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R Z2505 u104 104),Z6152,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3616,(R Z6922 u70 70),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z753 79),Z4848,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1789 u36 36),Z5528,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2912,Z6436,Z2912,Z2912⟩,⟨Z3827,Z7081,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4168,Z7251,(R u1 Z104 1)⟩,⟨Z1141,(R Z5006 u76 76),Z1141,Z1141⟩,⟨(R u42 Z2141 42),Z5738,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z3229 u94 94),Z6674,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4460 u120 120),Z7448,(R u88 Z396 88)⟩,⟨Z1322,(R Z5139 u38 38),Z1322,Z1322⟩,⟨(R u42 Z2349 42),(R Z6036 u70 70),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3436,Z6825,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4742 u38 38) u76 76),Z7739,(R u15 Z631 15)⟩,⟨(R u30 Z1501 30),(R (R Z5277 u38 38) u84 84),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u49 Z2548 49),Z6200,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3651,(R Z6976 u70 70),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z787 79),Z4882,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1885,Z5562,Z1885,Z1885⟩,⟨Z2965,Z6475,Z2965,Z2965⟩,⟨Z3874,Z7114,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4209 u84 84),Z7279,(R Z164 u36 36)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5042 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u42 Z2159 42),(R Z5806 u38 38),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u127 Z3259 127),(R (R Z6724 u70 70) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4524,Z7595,(R u65 Z450 65)⟩,⟨Z1350,Z5171,Z1350,Z1350⟩,⟨Z2384,(R Z6082 u70 70),Z2384,Z2384⟩,⟨Z3495,(R Z6864 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u30 Z688 30),Z4767,Z7762,(R u30 Z688 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5418,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),Z6242,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3703,(R (R Z7020 u70 70) u104 104),Z3703,Z3703⟩⟩,⟨⟨Z878,(R Z4917 u76 76),Z878,Z878⟩,⟨Z1919,(R Z5595 u120 120),Z1919,Z1919⟩,⟨(R u127 Z3057 127),Z6550,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4002,Z7150,Z4002,Z4002⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4032,(R Z7156 u104 104),(R u1 Z4 1)⟩,⟨(R Z887 u22 22),(R (R Z4924 u76 76) u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1956,(R Z5605 u120 120),Z1956,Z1956⟩,⟨(R u124 (R u116 Z3105 116) 124),Z6562,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4220 u38 38) u84 84),Z7289,(R u100 Z180 100)⟩,⟨Z1247,(R Z5050 u76 76),Z1247,Z1247⟩,⟨Z2211,Z5824,Z2211,Z2211⟩,⟨(R u63 Z3266 63),Z6731,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u42 Z463 42),Z4538,(R Z7612 u104 104),(R u42 Z463 42)⟩,⟨Z1364,(R Z5184 u120 120),Z1364,Z1364⟩,⟨(R Z2395 u106 106),(R Z6088 u70 70),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3508,Z6870,Z3508,Z3508⟩⟩,⟨⟨Z704,(R (R Z4775 u38 38) u84 84),(R Z7780 u104 104),Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5430,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2753,Z6256,Z2753,Z2753⟩,⟨Z3729,(R Z7029 u70 70),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4078 u76 76),Z7180,(R u65 Z28 65)⟩,⟨Z972,(R Z4962 u76 76),Z972,Z972⟩,⟨(R Z2025 u104 104),Z5657,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3152 127),Z6610,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4328,(R Z7355 u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1285,Z5089,Z1285,Z1285⟩,⟨(R (R Z2267 u36 36) u60 60),Z5939,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z3321,Z6759,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z519 15),Z4634,Z7648,(R u15 Z519 15)⟩,⟨Z1395,(R Z5227 u84 84),Z1395,Z1395⟩,⟨Z2465,Z6136,Z2465,Z2465⟩,⟨Z3572,(R Z6900 u70 70),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z742 79),(R Z4823 u120 120),(R Z7826 u104 104),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5509,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2846 127),Z6348,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3764,Z7063,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4133,Z7226,(R u1 Z45 1)⟩,⟨(R u86 Z1053 86),(R Z4987 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2125,(R Z5706 u120 120),Z2125,Z2125⟩,⟨Z3198,(R Z6651 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z353,(R Z4410 u120 120),Z7394,Z353⟩,⟨(R u30 Z1301 30),Z5116,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2330,Z6011,Z2330,Z2330⟩,⟨Z3380,Z6808,Z3380,Z3380⟩⟩,⟨⟨Z585,(R Z4712 u120 120),Z7673,Z585⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5250 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2515 49),Z6167,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3632,(R Z6931 u70 70),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z759 15),Z4855,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1846 100),Z5536,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2932 49),Z6455,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3832,Z7101,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4178 u120 120),(R Z7258 u104 104),(R u65 Z126 65)⟩,⟨(R u88 Z1156 88),(R (R Z5021 u38 38) u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2146 42),(R Z5744 u120 120),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3248 127),Z6686,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4478 u38 38),(R Z7469 u104 104),(R u1 Z420 1)⟩,⟨Z1330,Z5147,Z1330,Z1330⟩,⟨Z2358,(R Z6054 u70 70),Z2358,Z2358⟩,⟨Z3458,Z6842,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4748 u76 76) u120 120),(R Z7748 u104 104),(R u79 Z646 79)⟩,⟨(R u30 Z1510 30),(R Z5288 u84 84),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2700,(R Z6208 u104 104),Z2700,Z2700⟩,⟨Z3670,(R Z6996 u70 70),Z3670,Z3670⟩⟩,⟨⟨(R Z810 u76 76),Z4897,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1899,Z5576,Z1899,Z1899⟩,⟨(R u124 Z2995 124),Z6491,(R u124 Z2995 124),(R u124 Z2995 124)⟩,⟨Z3886,(R Z7130 u104 104),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4040 u120 120),Z7161,(R u1 Z9 1)⟩,⟨(R (R Z914 u84 84) u114 114),(R (R Z4929 u76 76) u84 84),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5621 u38 38),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u124 (R u116 Z3111 116) 124),Z6568,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4236 u84 84),Z7299,(R u1 Z200 1)⟩,⟨Z1260,(R Z5058 u84 84),Z1260,Z1260⟩,⟨Z2218,(R Z5836 u120 120),Z2218,Z2218⟩,⟨(R u63 Z3273 63),Z6738,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u42 Z478 42),Z4550,(R Z7617 u104 104),(R u42 Z478 42)⟩,⟨Z1371,(R Z5191 u120 120),Z1371,Z1371⟩,⟨(R Z2399 u106 106),Z6104,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3517,Z6876,Z3517,Z3517⟩⟩,⟨⟨(R Z720 u94 94),(R Z4783 u84 84),(R Z7798 u104 104),(R Z720 u94 94)⟩,⟨(R Z1631 u24 24),(R Z5455 u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6286,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3737,Z7040,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4098 u76 76),Z7184,(R u65 Z32 65)⟩,⟨(R (R Z992 u24 24) u52 52),(R Z4968 u76 76),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z2038,(R Z5676 u38 38),Z2038,Z2038⟩,⟨(R u127 Z3163 127),Z6616,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4360 u120 120),Z7360,(R u15 Z308 15)⟩,⟨(R u30 Z1289 30),Z5101,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z5964,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3328,Z6767,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z550 79),Z4646,Z7655,(R u79 Z550 79)⟩,⟨Z1400,(R (R Z5232 u84 84) u120 120),Z1400,Z1400⟩,⟨Z2477,(R Z6144 u104 104),Z2477,Z2477⟩,⟨Z3585,(R (R Z6910 u70 70) u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z746 79),(R Z4829 u38 38),Z7833,(R u79 Z746 79)⟩,⟨(R u100 Z1751 100),Z5516,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2862,Z6411,Z2862,Z2862⟩,⟨Z3810,Z7070,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4138,(R Z7231 u104 104),(R u65 Z69 65)⟩,⟨Z1075,(R (R Z4993 u38 38) u76 76),Z1075,Z1075⟩,⟨(R Z2133 u106 106),(R (R Z5722 u38 38) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3217,Z6656,Z3217,Z3217⟩⟩,⟨⟨Z364,Z4420,Z7422,Z364⟩,⟨(R u30 Z1305 30),Z5126,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2341,Z6024,Z2341,Z2341⟩,⟨Z3397,Z6817,Z3397,Z3397⟩⟩,⟨⟨Z589,(R Z4728 u120 120),Z7678,Z589⟩,⟨Z1490,(R (R Z5259 u38 38) u84 84),Z1490,Z1490⟩,⟨(R u113 Z2535 113),Z6174,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3639,(R Z6945 u70 70),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z763 15),(R Z4870 u38 38),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5541,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u113 Z2947 113),Z6463,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3848,Z7106,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4194 u84 84),Z7271,(R u65 Z130 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z5026 u38 38) u76 76) u120 120),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u42 Z2150 42),(R Z5751 u120 120),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u127 Z3252 127),Z6699,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4502 u120 120),Z7479,(R u65 Z434 65)⟩,⟨(R Z1337 u94 94),(R Z5161 u38 38),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u42 Z2367 42),(R Z6063 u70 70),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3464,Z6847,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z657 79),Z4755,(R Z7753 u104 104),(R u79 Z657 79)⟩,⟨(R u30 Z1519 30),(R (R Z5300 u84 84) u120 120),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u49 Z2718 49),Z6220,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3688,(R (R Z7002 u70 70) u104 104),Z3688,Z3688⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4906 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1906,(R Z5581 u120 120),Z1906,Z1906⟩,⟨(R u63 Z3031 63),Z6536,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨(R Z3982 u84 84),Z7135,(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4053 u76 76) u84 84),Z7166,(R u65 Z20 65)⟩,⟨Z935,(R (R Z4936 u76 76) u84 84),Z935,Z935⟩,⟨(R (R Z1976 u70 70) u104 104),Z5639,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u124 (R u116 Z3115 116) 124),Z6583,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4250 u84 84),Z7324,(R u65 Z237 65)⟩,⟨Z1267,(R Z5062 u84 84),Z1267,Z1267⟩,⟨Z2238,Z5859,Z2238,Z2238⟩,⟨(R u127 Z3294 127),Z6744,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4600 u38 38),Z7626,(R Z506 u76 76)⟩,⟨Z1382,(R (R Z5213 u38 38) u84 84),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6120,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3536,(R Z6885 u70 70),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z726 15),Z4813,Z7803,(R u15 Z726 15)⟩,⟨(R Z1655 u94 94),(R Z5473 u38 38),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u86 Z2789 86),Z6302,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3746,Z7047,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4108 u76 76),(R Z7195 u104 104),(R u1 Z37 1)⟩,⟨Z1037,(R Z4974 u76 76),Z1037,Z1037⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5684 u120 120),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3175,(R Z6632 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z331 79),Z4376,(R Z7378 u104 104),(R u79 Z331 79)⟩,⟨(R u30 Z1293 30),(R Z5106 u38 38),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2317,Z5990,Z2317,Z2317⟩,⟨Z3355,Z6778,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z557 79),Z4690,Z7662,(R u79 Z557 79)⟩,⟨Z1408,(R (R Z5238 u38 38) u84 84),Z1408,Z1408⟩,⟨(R Z2502 u104 104),Z6149,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3613,(R Z6917 u70 70),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z750 79),Z4841,Z7844,(R u79 Z750 79)⟩,⟨(R Z1786 u36 36),Z5521,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2883 u24 24),Z6428,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3817,Z7077,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z88,Z4148,Z7237,Z88⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z5001 u76 76),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u42 Z2138 42),Z5728,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R Z3226 u94 94),Z6670,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z378 u24 24),Z4448,Z7429,(R Z378 u24 24)⟩,⟨Z1316,Z5134,Z1316,Z1316⟩,⟨Z2345,(R Z6031 u70 70),Z2345,Z2345⟩,⟨Z3420,(R Z6822 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z621 15),(R Z4738 u76 76),Z7684,(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),(R Z5264 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),Z6194,(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,⟨Z3645,(R Z6970 u70 70),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z767 15),(R Z4875 u38 38),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5555 u38 38),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u113 Z2956 113),Z6471,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3866,(R Z7111 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z158,(R Z4204 u84 84),(R Z7276 u104 104),Z158⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5032 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u42 Z2154 42),(R Z5795 u38 38),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3256 127),(R Z6713 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4519 u38 38),Z7577,(R u65 Z446 65)⟩,⟨Z1341,Z5167,Z1341,Z1341⟩,⟨Z2378,(R Z6078 u70 70),Z2378,Z2378⟩,⟨Z3489,Z6859,Z3489,Z3489⟩⟩,⟨⟨Z669,Z4760,Z7758,Z669⟩,⟨Z1553,(R (R Z5307 u84 84) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2732 113),Z6231,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3694,(R (R Z7016 u70 70) u104 104),Z3694,Z3694⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4910 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1913,(R Z5589 u38 38),Z1913,Z1913⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6546,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,⟨Z3996,Z7143,Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4064 u76 76),Z7173,(R u65 Z24 65)⟩,⟨(R Z964 u84 84),(R Z4955 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2002,Z5649,Z2002,Z2002⟩,⟨(R u63 Z3127 63),Z6599,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z268 u22 22),Z4320,(R Z7336 u104 104),(R Z268 u22 22)⟩,⟨Z1277,(R Z5069 u84 84),Z1277,Z1277⟩,⟨(R u42 Z2243 42),(R Z5870 u120 120),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3317,Z6752,Z3317,Z3317⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4610 u38 38) u120 120),Z7644,(R Z510 u106 106)⟩,⟨Z1390,(R Z5222 u84 84),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6130,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3543,(R Z6891 u70 70),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z731 15),Z4818,(R Z7819 u104 104),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5484,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2814 63),Z6328,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3760,Z7056,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4122 u84 84),Z7217,(R u1 Z41 1)⟩,⟨(R Z1046 u22 22),(R Z4979 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2102,Z5698,Z2102,Z2102⟩,⟨Z3194,(R Z6639 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z341 79),Z4400,Z7387,(R u79 Z341 79)⟩,⟨Z1297,Z5111,Z1297,Z1297⟩,⟨Z2326,(R Z6003 u104 104),Z2326,Z2326⟩,⟨Z3373,Z6788,Z3373,Z3373⟩⟩,⟨⟨Z574,(R Z4700 u120 120),(R Z7668 u104 104),Z574⟩,⟨Z1421,(R (R Z5244 u84 84) u120 120),Z1421,Z1421⟩,⟨(R u49 Z2509 49),Z6155,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3617,(R Z6924 u70 70),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z754 79),(R Z4850 u38 38),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1796 100),(R Z5529 u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2920 49),Z6446,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3828,Z7095,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4170,Z7252,(R u65 Z115 65)⟩,⟨Z1142,(R Z5007 u76 76),Z1142,Z1142⟩,⟨(R u42 Z2142 42),Z5739,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u63 Z3234 63),Z6675,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4466,Z7452,(R (R Z401 u70 70) u104 104)⟩,⟨Z1323,Z5140,Z1323,Z1323⟩,⟨Z2351,(R Z6038 u70 70),Z2351,Z2351⟩,⟨Z3437,Z6827,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z632 15),(R Z4743 u76 76),Z7740,(R u15 Z632 15)⟩,⟨(R u30 Z1503 30),(R (R Z5279 u38 38) u84 84),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u49 Z2549 49),Z6202,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3661,(R Z6977 u70 70),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z788 79),Z4890,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1892 u38 38),(R Z5563 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u42 Z2982 42),Z6476,(R u42 Z2982 42),(R u42 Z2982 42)⟩,⟨Z3875,Z7116,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4210 u84 84),Z7282,(R Z165 u36 36)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z5043 u76 76),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z2189,(R Z5807 u38 38),Z2189,Z2189⟩,⟨(R u127 Z3260 127),(R Z6725 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4530,Z7596,(R u65 Z452 65)⟩,⟨Z1355,Z5178,Z1355,Z1355⟩,⟨Z2388,(R Z6083 u70 70),Z2388,Z2388⟩,⟨Z3496,(R Z6865 u104 104),Z3496,Z3496⟩⟩,⟨⟨Z689,(R Z4770 u84 84),Z7765,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5419,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),Z6243,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3710,(R (R Z7021 u70 70) u104 104),Z3710,Z3710⟩⟩,⟨⟨Z879,(R (R Z4918 u76 76) u120 120),Z879,Z879⟩,⟨Z1920,Z5597,Z1920,Z1920⟩,⟨(R u127 Z3063 127),Z6551,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z4006,Z7151,Z4006,Z4006⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4034,(R Z7157 u104 104),(R u1 Z5 1)⟩,⟨Z888,(R (R Z4925 u76 76) u84 84),Z888,Z888⟩,⟨Z1958,Z5607,Z1958,Z1958⟩,⟨(R u124 (R u116 Z3106 116) 124),Z6564,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4224 u84 84),Z7292,(R (R Z188 u76 76) u84 84)⟩,⟨Z1256,(R (R Z5051 u76 76) u120 120),Z1256,Z1256⟩,⟨Z2212,Z5828,Z2212,Z2212⟩,⟨(R u63 Z3267 63),Z6733,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z471,Z4540,(R Z7613 u104 104),Z471⟩,⟨Z1366,Z5186,Z1366,Z1366⟩,⟨(R Z2396 u106 106),(R Z6098 u70 70),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3510,Z6872,Z3510,Z3510⟩⟩,⟨⟨Z710,(R Z4776 u84 84),(R Z7781 u104 104),Z710⟩,⟨Z1606,Z5431,Z1606,Z1606⟩,⟨Z2764,Z6270,Z2764,Z2764⟩,⟨Z3730,(R Z7030 u70 70),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4080 u76 76),(R Z7181 u104 104),(R u65 Z29 65)⟩,⟨Z973,(R (R Z4963 u76 76) u120 120),Z973,Z973⟩,⟨(R Z2027 u104 104),Z5659,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3153 127),Z6611,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z300,(R Z4334 u38 38),Z7356,Z300⟩,⟨Z1286,Z5090,Z1286,Z1286⟩,⟨(R u100 Z2273 100),(R Z5956 u70 70),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3324,Z6760,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z524 15),Z4636,Z7650,(R u15 Z524 15)⟩,⟨Z1396,(R Z5229 u84 84),Z1396,Z1396⟩,⟨Z2472,Z6139,Z2472,Z2472⟩,⟨Z3575,(R Z6901 u70 70),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z743 79),Z4825,(R Z7828 u104 104),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5510,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2847 127),Z6402,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3765,Z7064,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4134,Z7228,(R u65 Z63 65)⟩,⟨(R u86 Z1057 86),(R (R Z4988 u76 76) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2128,(R Z5717 u38 38),Z2128,Z2128⟩,⟨Z3209,(R Z6652 u104 104),Z3209,Z3209⟩⟩,⟨⟨Z354,(R Z4412 u120 120),Z7397,Z354⟩,⟨Z1302,(R Z5118 u38 38),Z1302,Z1302⟩,⟨Z2338,Z6012,Z2338,Z2338⟩,⟨Z3392,(R Z6811 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z586,Z4718,Z7674,Z586⟩,⟨Z1447,(R Z5254 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z6168,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3633,(R Z6936 u70 70),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z760 15),(R Z4856 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5537,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u113 Z2940 113),Z6456,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3842,Z7102,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4180 u120 120),Z7260,(R u65 Z127 65)⟩,⟨(R u88 Z1158 88),(R (R Z5023 u38 38) u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u42 Z2147 42),Z5746,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u127 Z3249 127),Z6687,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4482,(R Z7470 u104 104),(R u1 Z423 1)⟩,⟨Z1334,(R Z5157 u38 38),Z1334,Z1334⟩,⟨(R u42 Z2360 42),(R Z6055 u70 70),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3460,Z6843,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z647 79),(R Z4750 u76 76),(R Z7749 u104 104),(R u79 Z647 79)⟩,⟨(R u30 Z1512 30),(R (R Z5289 u84 84) u120 120),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u49 Z2706 49),Z6212,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3680,(R Z6997 u70 70),Z3680,Z3680⟩⟩,⟨⟨Z811,Z4900,Z811,Z811⟩,⟨Z1900,Z5577,Z1900,Z1900⟩,⟨Z2998,Z6492,Z2998,Z2998⟩,⟨(R Z3976 u76 76),Z7131,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4046,Z7162,(R u1 Z12 1)⟩,⟨Z917,(R (R Z4931 u76 76) u84 84),Z917,Z917⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R Z5622 u38 38) u120 120),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u124 (R u116 Z3112 116) 124),(R Z6575 u104 104),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4240 u84 84),(R Z7300 u104 104),(R u1 Z201 1)⟩,⟨Z1262,(R Z5059 u84 84),Z1262,Z1262⟩,⟨Z2230,Z5853,Z2230,Z2230⟩,⟨(R u63 Z3274 63),(R Z6741 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z480,Z4552,Z7622,Z480⟩,⟨Z1375,(R Z5208 u84 84),Z1375,Z1375⟩,⟨(R Z2400 u106 106),Z6106,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3521,Z6877,Z3521,Z3521⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4799,(R Z7799 u104 104),(R (R Z721 u70 70) u94 94)⟩,⟨(R u88 Z1649 88),Z5460,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6290,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3738,Z7041,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4100 u76 76),Z7187,(R u65 Z34 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R (R Z4970 u38 38) u76 76),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2039,(R (R Z5677 u38 38) u120 120),Z2039,Z2039⟩,⟨(R u127 Z3164 127),Z6627,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4366,Z7361,(R u15 Z309 15)⟩,⟨Z1290,Z5102,Z1290,Z1290⟩,⟨Z2295,Z5967,Z2295,Z2295⟩,⟨Z3351,(R Z6772 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z551 79),Z4678,Z7656,(R u79 Z551 79)⟩,⟨Z1402,(R Z5234 u84 84),Z1402,Z1402⟩,⟨Z2478,Z6146,Z2478,Z2478⟩,⟨Z3587,(R Z6912 u70 70),Z3587,Z3587⟩⟩,⟨⟨(R u79 Z747 79),Z4834,Z7835,(R u79 Z747 79)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5517,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2873,Z6412,Z2873,Z2873⟩,⟨Z3813,Z7072,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4140,Z7232,(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4996 u76 76),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2134 u106 106),(R Z5724 u38 38),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3220,Z6659,Z3220,Z3220⟩⟩,⟨⟨Z366,Z4424,Z7424,Z366⟩,⟨(R u30 Z1306 30),Z5127,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨Z2342,Z6027,Z2342,Z2342⟩,⟨Z3399,Z6819,Z3399,Z3399⟩⟩,⟨⟨Z590,(R Z4733 u76 76),Z7680,Z590⟩,⟨Z1491,(R Z5260 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2536 113),Z6184,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3641,(R Z6961 u70 70),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z764 15),(R Z4871 u38 38),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5551 u38 38),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u113 Z2952 113),Z6464,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3849,Z7108,Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z139,(R Z4196 u84 84),(R Z7272 u104 104),Z139⟩,⟨(R u88 Z1165 88),(R (R Z5028 u38 38) u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u42 Z2151 42),(R Z5791 u38 38),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3253 127),Z6700,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4510,Z7482,(R u65 Z437 65)⟩,⟨Z1338,(R (R Z5162 u38 38) u120 120),Z1338,Z1338⟩,⟨(R Z2372 u38 38),(R Z6064 u70 70),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3465,Z6855,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z658 79),Z4756,Z7754,(R u79 Z658 79)⟩,⟨(R u30 (R Z1521 u22 22) 30),(R Z5303 u84 84),(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R u49 Z2719 49),Z6226,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3689,(R Z7008 u70 70),Z3689,Z3689⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4907 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1907,Z5583,Z1907,Z1907⟩,⟨(R u63 Z3036 63),Z6538,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨(R Z3984 u84 84),Z7136,(R Z3984 u84 84),(R Z3984 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4054 u76 76) u84 84),Z7168,(R u65 Z21 65)⟩,⟨Z940,(R Z4952 u76 76),Z940,Z940⟩,⟨Z1977,(R Z5640 u120 120),Z1977,Z1977⟩,⟨(R u124 (R u116 Z3117 116) 124),Z6584,(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4252 u84 84),(R Z7325 u104 104),(R u65 Z238 65)⟩,⟨Z1268,(R (R Z5064 u38 38) u84 84),Z1268,Z1268⟩,⟨Z2240,(R Z5863 u120 120),Z2240,Z2240⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6746,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4604 u38 38),Z7629,(R (R Z507 u76 76) u106 106)⟩,⟨Z1387,(R Z5214 u84 84),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6122,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3539,(R Z6886 u70 70),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z727 15),Z4814,Z7808,(R u15 Z727 15)⟩,⟨Z1659,(R Z5477 u38 38),Z1659,Z1659⟩,⟨(R u86 Z2799 86),Z6310,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3756,Z7048,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4110 u76 76) u120 120),Z7197,(R u1 Z38 1)⟩,⟨Z1038,(R Z4975 u76 76),Z1038,Z1038⟩,⟨Z2083,Z5686,Z2083,Z2083⟩,⟨Z3177,(R Z6634 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z334 79),Z4378,(R Z7379 u104 104),(R u79 Z334 79)⟩,⟨(R u30 Z1294 30),Z5107,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2318,Z5991,Z2318,Z2318⟩,⟨Z3357,Z6781,Z3357,Z3357⟩⟩,⟨⟨(R Z562 u76 76),Z4694,Z7663,(R Z562 u76 76)⟩,⟨Z1411,(R Z5239 u84 84),Z1411,Z1411⟩,⟨Z2503,Z6150,Z2503,Z2503⟩,⟨Z3614,(R Z6919 u70 70),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z751 79),Z4845,Z7845,(R u79 Z751 79)⟩,⟨(R Z1787 u36 36),(R Z5523 u38 38),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2884 u24 24) u52 52),Z6430,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,⟨Z3823,Z7078,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4154 u38 38),Z7249,(R u1 Z91 1)⟩,⟨(R (R u86 (R Z1127 u70 70) 86) u94 94),(R (R Z5003 u38 38) u76 76),(R (R u86 (R Z1127 u70 70) 86) u94 94),(R (R u86 (R Z1127 u70 70) 86) u94 94)⟩,⟨(R u42 Z2139 42),(R Z5729 u120 120),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R Z3227 u94 94),Z6671,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z379 u24 24),Z4456,Z7430,(R Z379 u24 24)⟩,⟨Z1317,(R Z5135 u120 120),Z1317,Z1317⟩,⟨Z2347,(R Z6032 u70 70),Z2347,Z2347⟩,⟨Z3432,Z6823,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z622 15),(R Z4739 u76 76),Z7687,(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),(R (R Z5265 u84 84) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2546 49),Z6196,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3647,(R Z6972 u70 70),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z768 15),Z4877,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5556 u38 38) u120 120),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2958 113),Z6472,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3868,Z7112,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z162,(R Z4206 u84 84),(R Z7277 u104 104),Z162⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5033 u76 76) u120 120),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u42 Z2155 42),(R Z5802 u38 38),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3257 127),(R Z6719 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4520 u38 38),(R Z7590 u104 104),(R u65 Z447 65)⟩,⟨Z1343,Z5168,Z1343,Z1343⟩,⟨Z2382,(R Z6079 u70 70),Z2382,Z2382⟩,⟨Z3491,Z6862,Z3491,Z3491⟩⟩,⟨⟨Z671,Z4764,Z7759,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5309 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2733 113),Z6232,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3696,(R (R Z7017 u70 70) u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4912 u38 38) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1917,Z5590,Z1917,Z1917⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6547,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,⟨Z3998,Z7144,Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4066 u76 76),Z7175,(R u65 Z25 65)⟩,⟨(R (R Z965 u84 84) u115 115),(R (R Z4957 u38 38) u76 76),(R (R Z965 u84 84) u115 115),(R (R Z965 u84 84) u115 115)⟩,⟨Z2015,(R Z5651 u120 120),Z2015,Z2015⟩,⟨(R u63 Z3128 63),Z6600,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4322,Z7338,(R (R Z270 u22 22) u38 38)⟩,⟨Z1280,(R (R Z5070 u84 84) u120 120),Z1280,Z1280⟩,⟨(R u42 Z2246 42),Z5883,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3318,Z6754,Z3318,Z3318⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4612 u38 38) u120 120),(R Z7645 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1392,(R Z5223 u84 84),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6131,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3553,(R (R Z6894 u70 70) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z732 15),Z4820,(R Z7822 u104 104),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5495,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2815 63),Z6330,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3761,Z7058,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4124 u84 84),(R Z7220 u104 104),(R u1 Z42 1)⟩,⟨(R Z1048 u22 22),(R Z4980 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2109,Z5701,Z2109,Z2109⟩,⟨(R u30 Z3195 30),(R Z6640 u104 104),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u79 Z343 79),Z4404,Z7388,(R u79 Z343 79)⟩,⟨Z1298,(R Z5112 u120 120),Z1298,Z1298⟩,⟨Z2327,(R Z6004 u104 104),Z2327,Z2327⟩,⟨Z3375,Z6789,Z3375,Z3375⟩⟩,⟨⟨Z579,Z4706,(R Z7669 u104 104),Z579⟩,⟨(R u124 Z1424 124),(R Z5246 u84 84),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u49 Z2510 49),Z6156,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3618,(R (R Z6925 u70 70) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z755 79),Z4851,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1798 100),Z5531,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2921 49),Z6447,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3829,Z7097,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4172,Z7253,(R u65 Z116 65)⟩,⟨(R Z1151 u24 24),(R Z5008 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2143 42),(R Z5740 u120 120),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3237 63),Z6676,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z406,Z4468,(R Z7454 u104 104),Z406⟩,⟨Z1324,Z5143,Z1324,Z1324⟩,⟨Z2352,(R Z6042 u70 70),Z2352,Z2352⟩,⟨Z3439,Z6828,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z633 15),(R Z4745 u76 76),(R Z7741 u104 104),(R u15 Z633 15)⟩,⟨(R u30 Z1504 30),(R (R Z5281 u38 38) u84 84),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2550 49),Z6204,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3663,(R Z6978 u70 70),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z792 79),(R Z4891 u120 120),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1893 u38 38),Z5565,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u42 Z2984 42),Z6486,(R u42 Z2984 42),(R u42 Z2984 42)⟩,⟨Z3881,Z7117,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4211 u84 84),Z7283,(R Z166 u36 36)⟩,⟨Z1235,(R (R Z5044 u76 76) u120 120),Z1235,Z1235⟩,⟨Z2191,(R (R Z5811 u38 38) u120 120),Z2191,Z2191⟩,⟨(R u127 Z3261 127),(R Z6726 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z455,Z4532,(R Z7598 u104 104),Z455⟩,⟨Z1356,Z5179,Z1356,Z1356⟩,⟨Z2389,(R Z6084 u70 70),Z2389,Z2389⟩,⟨Z3498,(R Z6867 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u30 Z690 30),(R Z4771 u84 84),Z7768,(R u30 Z690 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5422 u38 38),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2744 113),Z6246,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3716,(R Z7022 u70 70),Z3716,Z3716⟩⟩,⟨⟨Z880,(R Z4920 u76 76),Z880,Z880⟩,⟨Z1922,(R Z5599 u38 38),Z1922,Z1922⟩,⟨(R u124 (R u116 Z3099 116) 124),Z6552,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩,⟨Z4008,(R Z7152 u104 104),Z4008,Z4008⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4036,Z7158,(R u1 Z6 1)⟩,⟨(R Z889 u22 22),(R (R Z4926 u76 76) u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1967,(R Z5617 u38 38),Z1967,Z1967⟩,⟨(R u124 (R u116 Z3108 116) 124),Z6566,(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨Z194,(R Z4232 u84 84),Z7294,Z194⟩,⟨Z1257,(R Z5053 u76 76),Z1257,Z1257⟩,⟨Z2214,Z5831,Z2214,Z2214⟩,⟨(R u63 Z3268 63),Z6735,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4542 u120 120),(R Z7614 u104 104),(R u42 Z472 42)⟩,⟨Z1369,(R Z5187 u120 120),Z1369,Z1369⟩,⟨(R Z2397 u106 106),(R Z6099 u70 70),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3512,Z6873,Z3512,Z3512⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4780 u84 84),Z7787,(R (R Z718 u70 70) u94 94)⟩,⟨(R u30 Z1618 30),Z5443,(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6276,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3733,(R Z7036 u70 70),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4086 u38 38) u76 76),Z7182,(R u65 Z30 65)⟩,⟨Z978,(R Z4966 u76 76),Z978,Z978⟩,⟨(R Z2028 u104 104),(R Z5660 u120 120),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3154 127),Z6612,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4336 u38 38),Z7357,(R u15 Z302 15)⟩,⟨Z1287,Z5091,Z1287,Z1287⟩,⟨(R u124 Z2274 124),Z5959,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3325,Z6763,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z529 15),(R Z4638 u120 120),Z7651,(R u15 Z529 15)⟩,⟨Z1397,(R Z5230 u84 84),Z1397,Z1397⟩,⟨Z2475,Z6140,Z2475,Z2475⟩,⟨Z3577,(R Z6905 u70 70),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z744 79),Z4826,(R Z7829 u104 104),(R u79 Z744 79)⟩,⟨Z1712,(R Z5512 u38 38),Z1712,Z1712⟩,⟨(R u127 Z2852 127),Z6404,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3773,Z7067,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4135,Z7229,(R u65 Z64 65)⟩,⟨(R u86 Z1058 86),(R Z4990 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2130 u106 106),(R Z5719 u38 38),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3211,Z6654,Z3211,Z3211⟩⟩,⟨⟨Z357,Z4418,Z7413,Z357⟩,⟨Z1303,Z5123,Z1303,Z1303⟩,⟨Z2339,Z6015,Z2339,Z2339⟩,⟨Z3394,Z6813,Z3394,Z3394⟩⟩,⟨⟨Z587,Z4720,Z7676,Z587⟩,⟨(R u30 Z1452 30),(R (R Z5255 u84 84) u120 120),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u49 Z2524 49),Z6170,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3635,(R (R Z6939 u70 70) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z761 15),Z4858,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5538,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u113 Z2943 113),Z6458,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3845,Z7103,Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4186,(R Z7265 u104 104),(R u65 Z128 65)⟩,⟨(R u88 Z1159 88),(R (R Z5024 u38 38) u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2148 42),(R Z5747 u120 120),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u127 Z3250 127),Z6688,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4494,(R Z7472 u104 104),(R u1 Z424 1)⟩,⟨(R Z1335 u94 94),(R Z5159 u38 38),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u42 Z2361 42),(R Z6056 u70 70),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3462,Z6844,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z648 79),(R Z4751 u84 84),(R Z7750 u104 104),(R u79 Z648 79)⟩,⟨(R u30 Z1513 30),(R Z5291 u84 84),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u49 Z2707 49),Z6214,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3684,(R Z6999 u70 70),Z3684,Z3684⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4902 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1901,(R Z5578 u120 120),Z1901,Z1901⟩,⟨(R u124 Z3004 124),Z6534,(R u124 Z3004 124),(R u124 Z3004 124)⟩,⟨Z3978,Z7132,Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4050 u76 76),Z7163,(R u1 Z18 1)⟩,⟨Z922,(R (R Z4933 u76 76) u84 84),Z922,Z922⟩,⟨(R (R Z1974 u70 70) u104 104),Z5628,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u124 Z3113 124),(R Z6576 u104 104),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4242 u84 84) u120 120),Z7303,(R u1 Z213 1)⟩,⟨Z1264,(R Z5060 u84 84),Z1264,Z1264⟩,⟨Z2236,Z5856,Z2236,Z2236⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6742,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨Z491,(R Z4590 u38 38),Z7623,Z491⟩,⟨Z1376,(R Z5210 u84 84),Z1376,Z1376⟩,⟨Z2401,Z6108,Z2401,Z2401⟩,⟨Z3522,Z6880,Z3522,Z3522⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4802,(R Z7801 u104 104),(R (R Z722 u70 70) u94 94)⟩,⟨(R u88 Z1650 88),(R Z5461 u120 120),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2787,Z6292,Z2787,Z2787⟩,⟨Z3739,Z7043,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z35,(R Z4102 u76 76),Z7190,Z35⟩,⟨(R (R Z996 u24 24) u52 52),(R Z4971 u76 76),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z2040,(R Z5679 u38 38),Z2040,Z2040⟩,⟨(R u127 Z3165 127),Z6628,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4370,(R Z7363 u104 104),(R u15 Z320 15)⟩,⟨Z1291,Z5103,Z1291,Z1291⟩,⟨Z2300,Z5980,Z2300,Z2300⟩,⟨Z3352,Z6774,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z555 79),Z4680,Z7659,(R u79 Z555 79)⟩,⟨Z1405,(R Z5235 u84 84),Z1405,Z1405⟩,⟨Z2479,Z6147,Z2479,Z2479⟩,⟨Z3598,(R Z6913 u70 70),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z748 79),Z4838,Z7836,(R u79 Z748 79)⟩,⟨Z1765,(R Z5518 u120 120),Z1765,Z1765⟩,⟨(R (R Z2881 u24 24) u52 52),Z6416,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3814,Z7074,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4142,Z7233,(R u65 Z71 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4998 u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2135,Z5726,Z2135,Z2135⟩,⟨Z3224,Z6660,Z3224,Z3224⟩⟩,⟨⟨(R Z376 u24 24),Z4426,(R Z7427 u104 104),(R Z376 u24 24)⟩,⟨(R u30 Z1307 30),(R Z5129 u38 38),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2343,Z6028,Z2343,Z2343⟩,⟨Z3417,Z6820,Z3417,Z3417⟩⟩,⟨⟨Z591,(R (R Z4734 u76 76) u84 84),Z7681,Z591⟩,⟨(R Z1494 u94 94),(R Z5262 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2537 113),Z6186,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3642,(R (R Z6964 u70 70) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z765 15),(R Z4872 u38 38),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1859 100),(R Z5553 u38 38),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2953 113),(R Z6466 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3854,Z7109,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,(R Z4198 u84 84),(R Z7273 u104 104),Z141⟩,⟨Z1168,(R Z5030 u76 76),Z1168,Z1168⟩,⟨(R u42 Z2152 42),(R Z5792 u38 38),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3254 127),Z6711,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4517 u38 38),(R Z7571 u104 104),(R u65 Z440 65)⟩,⟨(R Z1339 u94 94),(R Z5164 u38 38),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2376,(R Z6070 u70 70),Z2376,Z2376⟩,⟨Z3467,(R Z6856 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z659 79),Z4757,Z7755,(R u79 Z659 79)⟩,⟨(R u30 (R Z1522 u22 22) 30),(R (R Z5304 u84 84) u120 120),(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨(R u113 Z2727 113),Z6228,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3690,(R (R Z7009 u70 70) u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4908 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1911,(R Z5585 u120 120),Z1911,Z1911⟩,⟨(R u63 Z3037 63),(R Z6543 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3990,(R Z7138 u104 104),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4056 u76 76) u84 84),Z7169,(R u65 Z22 65)⟩,⟨Z941,(R Z4953 u76 76),Z941,Z941⟩,⟨Z1978,Z5643,Z1978,Z1978⟩,⟨(R u124 Z3120 124),Z6587,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4314,Z7331,(R u65 Z239 65)⟩,⟨Z1271,(R Z5065 u84 84),Z1271,Z1271⟩,⟨Z2241,Z5865,Z2241,Z2241⟩,⟨(R u127 (R u124 Z3297 124) 127),Z6747,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4606 u38 38),Z7632,(R (R Z508 u76 76) u106 106)⟩,⟨Z1388,(R (R Z5219 u84 84) u120 120),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6123,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3540,(R Z6888 u70 70),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z728 15),Z4815,Z7811,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5478 u38 38) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2800 u114 114) u120 120),Z6312,(R (R Z2800 u114 114) u120 120),(R (R Z2800 u114 114) u120 120)⟩,⟨Z3758,Z7049,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4112 u76 76) u120 120),Z7201,(R u1 Z39 1)⟩,⟨(R Z1044 u22 22),(R (R Z4976 u76 76) u120 120),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u42 Z2084 42),Z5694,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3182,(R Z6635 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z335 79),(R Z4386 u38 38),(R Z7381 u104 104),(R u79 Z335 79)⟩,⟨(R u30 Z1295 30),Z5109,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2319,Z5992,Z2319,Z2319⟩,⟨Z3359,Z6783,Z3359,Z3359⟩⟩,⟨⟨Z567,Z4696,Z7666,Z567⟩,⟨(R Z1416 u60 60),(R Z5241 u84 84),(R Z1416 u60 60),(R Z1416 u60 60)⟩,⟨(R Z2504 u104 104),Z6151,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3615,(R Z6920 u70 70),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z752 79),(R Z4846 u120 120),Z7848,(R u79 Z752 79)⟩,⟨(R Z1788 u36 36),Z5526,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2885 u24 24) u52 52),Z6432,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,⟨Z3826,Z7080,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4156 u38 38),(R Z7250 u104 104),(R u1 Z92 1)⟩,⟨Z1129,(R Z5004 u76 76),Z1129,Z1129⟩,⟨(R u42 Z2140 42),Z5731,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R Z3228 u94 94),Z6672,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4458 u120 120),(R Z7446 u104 104),(R u88 Z385 88)⟩,⟨Z1318,Z5137,Z1318,Z1318⟩,⟨Z2348,(R Z6034 u70 70),Z2348,Z2348⟩,⟨Z3434,Z6824,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z630 15),(R Z4740 u76 76),Z7736,(R u15 Z630 15)⟩,⟨Z1499,(R Z5267 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z6198,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3649,(R (R Z6975 u70 70) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z786 79),Z4879,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,(R Z5558 u38 38),Z1871,Z1871⟩,⟨Z2961,Z6474,Z2961,Z2961⟩,⟨Z3873,Z7113,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4208 u84 84),Z7278,(R Z163 u36 36)⟩,⟨(R u88 Z1216 88),(R Z5035 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u42 Z2156 42),(R Z5803 u38 38),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3258 127),(R Z6721 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4522,Z7592,(R u65 Z449 65)⟩,⟨Z1349,(R Z5169 u120 120),Z1349,Z1349⟩,⟨Z2383,(R Z6080 u70 70),Z2383,Z2383⟩,⟨Z3493,(R Z6863 u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u30 Z685 30),(R Z4765 u120 120),Z7761,(R u30 Z685 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5311 u84 84) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),Z6234,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3697,(R (R Z7018 u70 70) u104 104),Z3697,Z3697⟩⟩,⟨⟨Z864,(R Z4916 u76 76),Z864,Z864⟩,⟨Z1918,Z5594,Z1918,Z1918⟩,⟨(R u127 Z3056 127),Z6548,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4000,Z7147,Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4068 u76 76),Z7176,(R u65 Z26 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z4958 u76 76),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z2022,(R Z5654 u38 38),Z2022,Z2022⟩,⟨(R u63 Z3140 63),(R Z6603 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4324,Z7339,(R (R Z271 u22 22) u38 38)⟩,⟨Z1282,(R Z5072 u84 84),Z1282,Z1282⟩,⟨Z2249,Z5915,Z2249,Z2249⟩,⟨Z3319,(R Z6757 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z512,(R Z4618 u38 38),Z7646,Z512⟩,⟨Z1393,(R Z5224 u84 84),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6132,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3557,(R Z6896 u70 70),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z735 15),Z4821,(R Z7823 u104 104),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5499,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2821 63),Z6336,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3762,(R Z7061 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4130,Z7222,(R u1 Z43 1)⟩,⟨(R u86 Z1051 86),(R (R Z4982 u38 38) u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2121,(R Z5702 u120 120),Z2121,Z2121⟩,⟨(R u30 Z3196 30),(R Z6645 u104 104),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u79 Z344 79),Z4406,Z7390,(R u79 Z344 79)⟩,⟨(R u30 Z1299 30),Z5114,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2328,Z6007,Z2328,Z2328⟩,⟨Z3376,Z6792,Z3376,Z3376⟩⟩,⟨⟨Z580,Z4708,(R Z7671 u104 104),Z580⟩,⟨(R u124 Z1427 124),(R Z5247 u84 84),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u49 Z2511 49),Z6164,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3619,(R Z6927 u70 70),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z757 79),Z4853,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1800 100),(R Z5533 u38 38),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2927 49),Z6448,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3830,Z7099,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4174,Z7255,(R u65 Z117 65)⟩,⟨(R Z1153 u24 24),(R (R Z5009 u76 76) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2144 42),Z5742,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3241 63),Z6682,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4470,(R Z7461 u104 104),(R u1 Z414 1)⟩,⟨Z1328,Z5144,Z1328,Z1328⟩,⟨(R u42 Z2354 42),(R Z6050 u70 70),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3451,Z6840,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z634 15),(R Z4746 u76 76),Z7743,(R u15 Z634 15)⟩,⟨(R u30 Z1506 30),(R (R (R Z5282 u38 38) u84 84) u120 120),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u49 Z2551 49),(R Z6206 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3665,(R Z6981 u70 70),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z793 79),Z4893,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),Z5573,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2987 u60 60),Z6488,(R Z2987 u60 60),(R Z2987 u60 60)⟩,⟨Z3882,Z7128,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4212 u84 84),Z7285,(R Z167 u36 36)⟩,⟨Z1236,(R Z5046 u76 76),Z1236,Z1236⟩,⟨Z2209,(R Z5813 u38 38),Z2209,Z2209⟩,⟨(R u127 Z3263 127),(R Z6727 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z459,Z4534,Z7604,Z459⟩,⟨Z1362,(R Z5180 u120 120),Z1362,Z1362⟩,⟨Z2390,(R Z6086 u70 70),Z2390,Z2390⟩,⟨Z3505,(R Z6868 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u30 Z691 30),(R Z4772 u84 84),Z7770,(R u30 Z691 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5427,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),Z6254,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3718,(R Z7026 u70 70),Z3718,Z3718⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4922 u76 76) u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1923,Z5600,Z1923,Z1923⟩,⟨(R u124 Z3100 124),Z6555,(R u124 Z3100 124),(R u124 Z3100 124)⟩,⟨(R Z4014 u38 38),(R Z7153 u104 104),(R Z4014 u38 38),(R Z4014 u38 38)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36249 ok36249)
