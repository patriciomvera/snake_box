import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s39359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 111060070252556) (lf 57349)) (node (lf 270359) (lf 119859854393420) (lf 13288308806) (lf 270359)) (node (lf 1564735) (lf 1116978477548601372) (lf 1564735) (lf 1564735)) (node (lf 136905372803303) (lf 12818907144) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 40133315338245) (lf 3408249) (lf 111060607123476) (lf 40133315338245)) (node (lf 15637717129) (lf 783705505100316688) (lf 15637717129) (lf 15637717129)) (node (lf 128106595147913) (lf 1116992771199516724) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727597867061) (lf 11409285162) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9346855575561) (lf 1080953530968047640) (lf 103365233573926) (lf 9346855575561)) (node (lf 837769598262853778) (lf 7084252369413516525592) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1089990970954113218) (lf 1116992771199762486) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 114852675792889672658288700) (lf 16375513183) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893319) (lf 117660831105076) (lf 882806688208945208) (lf 10268893319)) (node (lf 106115288719513) (lf 981868287690965016) (lf 106115288719513) (lf 106115288719513)) (node (lf 12839352759550854397980) (lf 9298086864632337252424) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3490073) (lf 945830694713180168) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204363) (lf 3490127) (lf 738671708923527188) (lf 1204363)) (node (lf 1564815) (lf 131952334995540) (lf 134154512400466) (lf 1564815)) (node (lf 106115624304824) (lf 819750794793762862) (lf 106115624304824) (lf 106115624304824)) (node (lf 16846250155) (lf 945860934504169484) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033271307) (lf 3383707) (lf 9002776810074652622884) (lf 5033271307)) (node (lf 1053937981793255562) (lf 1134986279256490000) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 99740291233316286277107722) (lf 1135012667535654964) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8121147447) (lf 1044940129259290680) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 927831143905607708) (lf 6936804527508742930474) (lf 1204243)) (node (lf 33538930286613) (lf 819738698689445912) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 1116994970222952506) (lf 1761367) (lf 1761367)) (node (lf 1007711) (lf 7748299118475156291592) (lf 1007711) (lf 1007711))) (node (node (lf 10330428900450345598984) (lf 963877534855512118) (lf 127555697705016) (lf 10330428900450345598984)) (node (lf 94905178124558541550665770) (lf 783712102170083356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925351) (lf 1080977167783411788) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 666609716838957068) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 7231925398996240449556) (lf 4630814725)) (node (lf 1466531) (lf 1135039060579942512) (lf 1466531) (lf 1466531)) (node (lf 125357748953282) (lf 9150449847353957941294) (lf 125357748953282) (lf 125357748953282)) (node (lf 16040911023) (lf 891817739512496148) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957195) (lf 837759150552727568) (lf 846766896073637924) (lf 1140957195)) (node (lf 11142328850567594819598) (lf 9150449830861283524624) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695823) (lf 1080977167783411764) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445950943288) (lf 1044942878508122180) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1220629) (lf 837765199141748782) (lf 6936804531906789441586) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 9297978751853001097240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761433) (lf 927847081589702720) (lf 1761433) (lf 1761433)) (node (lf 8658034753) (lf 7231889363602151653384) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361547) (lf 105558217064483) (lf 9002956967253887303740) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 819740899725983772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6778560549) (lf 1080977167783460942) (lf 6778560549) (lf 6778560549)) (node (lf 3522863) (lf 91268860657676) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617434119) (lf 3309929) (lf 846758099980615700) (lf 2617434119)) (node (lf 12282290311) (lf 9150269686876188377104) (lf 12282290311) (lf 12282290311)) (node (lf 7896134315035445444742) (lf 9298086850338686091310) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852679219) (lf 90166329573412) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 1134996725959720976) (lf 8560235096289913225252) (lf 1171471)) (node (lf 1581201) (lf 8043708236831480463376) (lf 1581201) (lf 1581201)) (node (lf 16174932169) (lf 864791189114060854) (lf 16174932169) (lf 16174932169)) (node (lf 8255135803) (lf 115455097012306) (lf 8255135803) (lf 8255135803))) (node (node (lf 86321931657349) (lf 1135002774548742190) (lf 111062620389426) (lf 86321931657349)) (node (lf 1515577) (lf 900803493458673688) (lf 1515577) (lf 1515577)) (node (lf 137453652033738) (lf 8855401031261475225664) (lf 137453652033738) (lf 137453652033738)) (node (lf 3326221) (lf 101164197019656) (lf 3326221) (lf 3326221))) (node (node (lf 85835946946058649289785356) (lf 981894683016511560) (lf 8560235113882099269700) (lf 85835946946058649289785356)) (node (lf 8389140541) (lf 7600959364060951412764) (lf 8389140541) (lf 8389140541)) (node (lf 15638257831) (lf 105012756471820) (lf 15638257831) (lf 15638257831)) (node (lf 3522875) (lf 101164465455116) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155655) (lf 3162443) (lf 1044912086343974924) (lf 155655)) (node (lf 221199) (lf 136352529055820) (lf 134153707094086) (lf 221199)) (node (lf 516143) (lf 9150666010240467468316) (lf 516143) (lf 516143)) (node (lf 136905372803301) (lf 666609717040283660) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9740205143286557491204) (lf 3506553) (lf 9002956945263654748180) (lf 9740205143286557491204)) (node (lf 15637880969) (lf 8855220860888101011472) (lf 15637880969) (lf 15637880969)) (node (lf 15638012101) (lf 102259682132020) (lf 15638012101) (lf 15638012101)) (node (lf 112434528969722038816768052) (lf 882803389875388466) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1224988445433233416) (lf 1135014318682636312) (lf 9002893904764476096550) (lf 1224988445433233416)) (node (lf 8929061901273685835922) (lf 8855139800492854706200) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929206034056095482002) (lf 864793388137316410) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139105067245757) (lf 6936606350433440595976) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282159239) (lf 131954482479156) (lf 7748524324844804292664) (lf 12282159239)) (node (lf 136901614297241) (lf 8855401009271242670104) (lf 136901614297241) (lf 136901614297241)) (node (lf 778319) (lf 1117002666804412488) (lf 778319) (lf 778319)) (node (lf 3440925) (lf 9127559176) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3227987) (lf 6936723450620822208532) (lf 1597587)) (node (lf 4362346525) (lf 138551552344148) (lf 134155988795496) (lf 4362346525)) (node (lf 680003) (lf 9297978763947629002798) (lf 680003) (lf 680003)) (node (lf 7584211051) (lf 1044912086343999500) (lf 7584211051) (lf 7584211051))) (node (node (lf 9597722763) (lf 3506559) (lf 7305712384087305895972) (lf 9597722763)) (node (lf 2885984269) (lf 9150404794865009737744) (lf 2885984269) (lf 2885984269)) (node (lf 981897982089117834) (lf 981894675969933364) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130791) (lf 1098983324787834936) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 963877533110681628) (lf 9002857878166480322602) (lf 5570207763)) (node (lf 64325255864341) (lf 83567984410648) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038389123694614) (lf 1135009369000935482) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 115457138689183988937637950) (lf 9002677715489687502856) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268893333) (lf 1135014320695902262) (lf 7748515319844572790844) (lf 10268893333)) (node (lf 103916399648923) (lf 9297942725255005323292) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990891) (lf 131948912214092) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 6125057699778824273932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3178845) (lf 8560090972305744085012) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 6420151563962208682000) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125357547602052) (lf 7896107279136445759534) (lf 125357547602052) (lf 125357547602052)) (node (lf 1657395039200723048) (lf 105013293318164) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 42333143965709) (lf 900827137522073616) (lf 7305793448880598712356) (lf 42333143965709)) (node (lf 11745419407) (lf 900799095949033488) (lf 11745419407) (lf 11745419407)) (node (lf 12322848423038629232654) (lf 119852807913524) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16712130805) (lf 1098986074036666436) (lf 16712130805) (lf 16712130805))) (node (node (lf 46731190542357) (lf 95668450983982) (lf 7231970451485188653106) (lf 46731190542357)) (node (lf 135802102669491) (lf 8855274908481676066840) (lf 135802102669491) (lf 135802102669491)) (node (lf 2039961) (lf 1080969471202000960) (lf 2039961) (lf 2039961)) (node (lf 3195139) (lf 6936777487219280986120) (lf 3195139) (lf 3195139))) (node (node (lf 14698111123) (lf 927848738507571264) (lf 127555966140476) (lf 14698111123)) (node (lf 35738222026781) (lf 837755297698627612) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547845) (lf 9298276019115222040654) (lf 16443547845) (lf 16443547845)) (node (lf 3424565) (lf 6936741460621285212172) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208302727) (lf 3408241) (lf 7305793440084505690132) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 6715317483540607893520) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 1135002771931168814) (lf 1646665) (lf 1646665)) (node (lf 16443662547) (lf 12819136548) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 89620398637080) (lf 1098968476817260580) (lf 5301739535)) (node (lf 1466419) (lf 1134986279256752144) (lf 1466419) (lf 1466419)) (node (lf 1646737) (lf 9150449851752004452406) (lf 1646737) (lf 1646737)) (node (lf 16980598971) (lf 14093639762) (lf 16980598971) (lf 16980598971))) (node (node (lf 83572884127876) (lf 102265520603188) (lf 127555295051826) (lf 83572884127876)) (node (lf 35737953558553) (lf 9150485864056349065240) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126020317460381850) (lf 9298239982621621616704) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3457297) (lf 846751502910849032) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663780156267462668) (lf 1117002666804314179) (lf 13154091076) (lf 85837127663780156267462668)) (node (lf 68723570810909) (lf 9150485866255372320796) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781927) (lf 630578720997998600) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 103363488743436) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3440973) (lf 134149814779916) (lf 1138821)) (node (lf 516111) (lf 963883583041880142) (lf 1098989367538188362) (lf 516111)) (node (lf 1564847) (lf 864786790262145070) (lf 1564847) (lf 1564847)) (node (lf 16712081641) (lf 765688908842614796) (lf 16712081641) (lf 16712081641))) (node (node (lf 10268778631) (lf 3375485) (lf 127553281785876) (lf 10268778631)) (node (lf 7181033515) (lf 837748699420852240) (lf 7181033515) (lf 7181033515)) (node (lf 15638012041) (lf 900825483422728244) (lf 15638012041) (lf 15638012041)) (node (lf 1135043461982863588) (lf 1044932977064927282) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 79724190736521) (lf 819744752848519196) (lf 134151559610406) (lf 79724190736521)) (node (lf 64325255864371) (lf 6715398552731947221016) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158341) (lf 9298023806540972556346) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980590780) (lf 8559919828922833928200) (lf 16980590780) (lf 16980590780))) (node (node (lf 13745439023113) (lf 138551552344116) (lf 7748542339243313807416) (lf 13745439023113)) (node (lf 16711622809) (lf 9298140881439586730008) (lf 16711622809) (lf 16711622809)) (node (lf 942183) (lf 8855419050058031251528) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 134149546344456) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 9002758786880050085908) (lf 1409359877)) (node (lf 1335331) (lf 1135024766928781398) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 8855274920576303972398) (lf 1728707) (lf 1728707)) (node (lf 7449731119) (lf 738671709124853780) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476787339) (lf 734172510832263184) (lf 6936804524210208047140) (lf 11476787339)) (node (lf 164930771042340) (lf 9150422809263519252496) (lf 164930771042340) (lf 164930771042340)) (node (lf 51132458688581) (lf 113254932774964) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577781975) (lf 12819333180) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 1116982328255512604) (lf 8560181056392919564330) (lf 12013707411)) (node (lf 64324987297813) (lf 1134990677303001112) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650887) (lf 9298276008120105762874) (lf 16577650887) (lf 16577650887)) (node (lf 2023663) (lf 7305649318299359805448) (lf 2023663) (lf 2023663))) (node (node (lf 12416393365) (lf 107214866579514) (lf 9002893916859104002108) (lf 12416393365)) (node (lf 138001394393243) (lf 900805692213329948) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990819) (lf 1080981565829988428) (lf 1990819) (lf 1990819)) (node (lf 3326251) (lf 7231862344203410636812) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 7231952420594004721684) (lf 11074183301)) (node (lf 56628540203047) (lf 7084234350616960499728) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 9298059828740921819182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1657395039200723048) (lf 12819005460) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 86321394720907) (lf 927848735286345744) (lf 107763145932836) (lf 86321394720907)) (node (lf 131403384971431) (lf 9298059812248247402512) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040714443) (lf 1080981565829988404) (lf 16040714443) (lf 16040714443)) (node (lf 16712114409) (lf 108858027245638) (lf 16712114409) (lf 16712114409))) (node (node (lf 46732801187861) (lf 95668451049518) (lf 103366038880306) (lf 46732801187861)) (node (lf 135801968418983) (lf 864774696439644184) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 8043708263219759530048) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293443) (lf 97865662087176) (lf 3293443) (lf 3293443))) (node (node (lf 8043618171440365453450) (lf 1116999922857476160) (lf 7748524331441874059332) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 7379562406379015110684) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 1135026961187029076) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 801717705660317708) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208417415) (lf 3506545) (lf 107762072190996) (lf 11208417415)) (node (lf 1368201) (lf 702640712344371216) (lf 1368201) (lf 1368201)) (node (lf 57729259970569) (lf 9298239972726016966702) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846315731) (lf 12819152934) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892722831) (lf 900827138058944536) (lf 6936741474914936373286) (lf 13892722831)) (node (lf 32439150206995) (lf 8855419019271705673744) (lf 32439150206995) (lf 32439150206995)) (node (lf 50033618231379) (lf 9150485880549023481910) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846250171) (lf 1564764) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910035) (lf 109955995164724) (lf 7305757431078695960632) (lf 1677910035)) (node (lf 66524816023605) (lf 963853888912982040) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605901) (lf 963880277192048712) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195157) (lf 7748515291257270468616) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186381) (lf 1135017070347386952) (lf 134153572876356) (lf 103914386186381)) (node (lf 139100906021021) (lf 963856087936237596) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642343) (lf 860288693024784392) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 8560172032700990390284) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 6936714443421567451156) (lf 1138823)) (node (lf 1269903) (lf 1117005970372755534) (lf 14093615186) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 1080959575597154350) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181262891) (lf 882810539720867852) (lf 7181262891) (lf 7181262891))) (node (node (lf 13490069641) (lf 3473789) (lf 91270471270436) (lf 13490069641)) (node (lf 102816082649227) (lf 79170474770448) (lf 102816082649227) (lf 102816082649227)) (node (lf 58829174317131) (lf 963875879145439284) (lf 58829174317131) (lf 58829174317131)) (node (lf 138554908754148) (lf 882806688410271800) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731940489) (lf 878307490923020316) (lf 7305712387385840779306) (lf 9731940489)) (node (lf 29140480991253) (lf 7600842268271616311320) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995510293) (lf 9150485882748046737466) (lf 51132995510293) (lf 51132995510293)) (node (lf 1056879) (lf 6789068426640514777096) (lf 1056879) (lf 1056879))) (node (node (lf 31338296188937) (lf 100066497495094) (lf 115461069619256) (lf 31338296188937)) (node (lf 33539064422427) (lf 783712100559470620) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925349) (lf 9298276015816687157320) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 6789068428839538032652) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3473751) (lf 93468420816916) (lf 2483134469)) (node (lf 417827) (lf 1135026963804553306) (lf 417827) (lf 417827)) (node (lf 97926681079912863791333380) (lf 864786791067549742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175194287) (lf 801722103908155412) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624500363) (lf 89619861766160) (lf 8560118002699601379364) (lf 13624500363)) (node (lf 1433647) (lf 7600923328666862616592) (lf 1433647) (lf 1433647)) (node (lf 12249052438445024641036) (lf 131948912148532) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2039929) (lf 909834883244310596) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 95668450787374) (lf 11409260586) (lf 12013756563)) (node (lf 31339772796967) (lf 7600878297068635340824) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 8043681241621995257920) (lf 135804116066455) (lf 135804116066455)) (node (lf 8658067577) (lf 9002749773083725561864) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 1080971125435793466) (lf 9002902924058358759484) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 1116978477548339228) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047258181) (lf 1135026961187029068) (lf 7047258181) (lf 7047258181)) (node (lf 3408175) (lf 90169349013516) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3309923) (lf 101165002326036) (lf 1105927)) (node (lf 10847144912192639614982) (lf 684626313834856464) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023109831) (lf 1080959575597350958) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974511) (lf 860290893927120932) (lf 1974511) (lf 1974511))) (node (node (lf 79174300680324) (lf 981891930814890000) (lf 108862657576996) (lf 79174300680324)) (node (lf 1433745) (lf 981863889644388368) (lf 1433745) (lf 1433745)) (node (lf 16040714383) (lf 1117024657037197364) (lf 16040714383) (lf 16040714383)) (node (lf 2056315) (lf 1044946171204460618) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840614172431630340) (lf 981891932828155950) (lf 107764085456946) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 8043645190834743672856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 981890277923520576) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211529) (lf 7305739390291907379208) (lf 3211529) (lf 3211529))) (node (node (lf 33537050976269) (lf 927851487487967304) (lf 9002902928456405270596) (lf 33537050976269)) (node (lf 4362575925) (lf 8855301932278463594524) (lf 4362575925) (lf 4362575925)) (node (lf 6912794663) (lf 9150666042126304673878) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 7305739392490930634764) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3309941) (lf 8560181044298291658772) (lf 1122313)) (node (lf 1515685) (lf 783705503489703952) (lf 1515685) (lf 1515685)) (node (lf 1646791) (lf 900819985864507444) (lf 1646791) (lf 1646791)) (node (lf 2007157) (lf 882810541734133802) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 107212584943640) (lf 6936777503711955402790) (lf 13892706439)) (node (lf 92487031319405306755432466) (lf 9298275985030361579536) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438002440724053245970) (lf 963870381587398710) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727732084829) (lf 15570821224) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3691175955) (lf 113262784528436) (lf 103366441533496) (lf 3691175955)) (node (lf 11511308769138242404404) (lf 1134990677303197720) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 51132995575837) (lf 1135017065582264392) (lf 51132995575837) (lf 51132995575837)) (node (lf 3375385) (lf 891787499184635912) (lf 3375385) (lf 3375385))) (node (node (lf 103364630364308) (lf 13086916684) (lf 8560235114981610897478) (lf 103364630364308)) (node (lf 1135012671898730652) (lf 1134992876326453276) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282160193960349040712) (lf 105012488011784) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293509) (lf 7748524300655548481548) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 945832893736435724) (lf 155653)) (node (lf 270351) (lf 131952334995532) (lf 1098987168514932806) (lf 270351)) (node (lf 532543) (lf 1134992876326518812) (lf 532543) (lf 532543)) (node (lf 16175145191) (lf 9127583752) (lf 16175145191) (lf 16175145191))) (node (node (lf 40133852274697) (lf 3424633) (lf 945837291782946836) (lf 40133852274697)) (node (lf 1515657) (lf 783705505637187600) (lf 1515657) (lf 1515657)) (node (lf 1646789) (lf 1135007169977434164) (lf 1646789) (lf 1646789)) (node (lf 66528306045013) (lf 860288695843356722) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 18143082815497) (lf 1080971123154092056) (lf 9002857875967457067046) (lf 18143082815497)) (node (lf 1089973376620322978) (lf 7379400274593406222360) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 981902380672499858) (lf 9150666024534118629430) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 14020102025499227422780) (lf 5460866824533992112136) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12282175639) (lf 119857706909748) (lf 8560172056890246201400) (lf 12282175639)) (node (lf 136902151184567) (lf 1080947480969510936) (lf 136902151184567) (lf 136902151184567)) (node (lf 105181121517887267174711324) (lf 963880277192114248) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3522841) (lf 115457848393736) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335435) (lf 3539279) (lf 8560027921910960783380) (lf 1335435)) (node (lf 104463940632718) (lf 131954482479188) (lf 15570108508) (lf 104463940632718)) (node (lf 565315) (lf 819750795330633774) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 945832893937762316) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885804043) (lf 3408255) (lf 6789203550022498926628) (lf 2885804043)) (node (lf 1053944578863022218) (lf 7084369458605781860368) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99740291233317385788735498) (lf 109956263641140) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896951) (lf 1044936275599810616) (lf 7986896951) (lf 7986896951))) (node (node (lf 1543675923) (lf 927848736091652124) (lf 101166478721066) (lf 1543675923)) (node (lf 64325524332597) (lf 837753097467363352) (lf 64325524332597) (lf 64325524332597)) (node (lf 12617996332616565440534) (lf 1135009369000869946) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 974959) (lf 666607517815701512) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345582600) (lf 981891933365026870) (lf 134152767569976) (lf 10330428900450345582600)) (node (lf 94905178124558541550665754) (lf 783712102706954268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 1117005965339246668) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 8559955859918876213260) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 7305712375291212873748) (lf 9463472261)) (node (lf 1351717) (lf 1135043456478969976) (lf 1351717) (lf 1351717)) (node (lf 109964384813188) (lf 900815588086579246) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040714415) (lf 891794096455729172) (lf 16040714415) (lf 16040714415))) (node (node (lf 42333143932939) (lf 878304191582781456) (lf 8560136017098110894116) (lf 42333143932939)) (node (lf 11745452199) (lf 9298023783451228373008) (lf 11745452199) (lf 11745452199)) (node (lf 61028197556295) (lf 1117005965339246644) (lf 61028197556295) (lf 61028197556295)) (node (lf 13872528070710259515448) (lf 1044942872669577284) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 29138736029715) (lf 878304193596047406) (lf 8560118010396182773810) (lf 29138736029715)) (node (lf 93696104730988573316399126) (lf 7084387477402337886232) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711868617) (lf 105558754033728) (lf 16711868617) (lf 16711868617)) (node (lf 8657969217) (lf 7305676339897124077576) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550643867) (lf 105558217089088) (lf 1044938474623041596) (lf 12550643867)) (node (lf 1548349) (lf 9150404801462079504412) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 8043744299713359953998) (lf 16443580645) (lf 16443580645)) (node (lf 3162419) (lf 9002758782482003574796) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3342697) (lf 8560136008302017871892) (lf 4765048839)) (node (lf 15503646887) (lf 9297843639466133225488) (lf 15503646887) (lf 15503646887)) (node (lf 8486430125394151096454) (lf 963865983540953134) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7718199347) (lf 1044940127917113380) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973579) (lf 1135014318145765392) (lf 115459727441956) (lf 1140973579)) (node (lf 1974465) (lf 9298086833846011674640) (lf 1974465) (lf 1974465)) (node (lf 1974479) (lf 7600923349557583544374) (lf 1974479) (lf 1974479)) (node (lf 16980599027) (lf 1044950575089516626) (lf 16980599027) (lf 16980599027))) (node (node (lf 702645114753925252) (lf 1135014320159031342) (lf 945853784457363506) (lf 702645114753925252)) (node (lf 35737953558581) (lf 7600959361861928157208) (lf 35737953558581) (lf 35737953558581)) (node (lf 120410617757850) (lf 9150548936441364922432) (lf 120410617757850) (lf 120410617757850)) (node (lf 3375377) (lf 9002839845076273135624) (lf 3375377) (lf 3375377))) (node (node (lf 85837127537679366701088780) (lf 1080973872671359048) (lf 115461874925636) (lf 85837127537679366701088780)) (node (lf 68723839311901) (lf 900805693018800156) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 107764958093380) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 9002839847275296391180) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3244363) (lf 9395994636) (lf 155659)) (node (lf 778267) (lf 138549404860492) (lf 945866978596896842) (lf 778267)) (node (lf 1581247) (lf 9298239962830412316700) (lf 1581247) (lf 1581247)) (node (lf 16175145189) (lf 860277698176778252) (lf 16175145189) (lf 16175145189))) (node (node (lf 9740205143287027277830) (lf 3539321) (lf 1044916484390486036) (lf 9740205143287027277830)) (node (lf 1044936279761125512) (lf 9150368766067990708240) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13490495625) (lf 102260219002932) (lf 13490495625) (lf 13490495625)) (node (lf 112434676543674628493180980) (lf 105015306584114) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1224996691971784716) (lf 783715955829489692) (lf 108862791794726) (lf 1224996691971784716)) (node (lf 33538930286643) (lf 9150287705672744402968) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995625029) (lf 7600923351756606799930) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980590836) (lf 7231754255613330292744) (lf 16980590836) (lf 16980590836))) (node (node (lf 14429905047) (lf 136347495333923) (lf 8560181064089500958776) (lf 14429905047)) (node (lf 12953526425) (lf 9298122867041077215256) (lf 12953526425) (lf 12953526425)) (node (lf 843877) (lf 1135017065582329928) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 1098953083654471688) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 7231871355800711905300) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 981902379597906006) (lf 2214797329) (lf 2214797329)) (node (lf 1614019) (lf 7084387489496965791790) (lf 1614019) (lf 1614019)) (node (lf 7584211047) (lf 12818939916) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 3539327) (lf 8560090981101837107236) (lf 10403029131)) (node (lf 4093992973) (lf 9297978747454954586128) (lf 4093992973) (lf 4093992973)) (node (lf 1053955576127045770) (lf 1080973869248479284) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712130775) (lf 882808887433527356) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570453523) (lf 981874339434151964) (lf 7305793452179133595690) (lf 5570453523)) (node (lf 33538661720085) (lf 83568521281560) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134471) (lf 9150566947541339553850) (lf 14430134471) (lf 14430134471)) (node (lf 2056439) (lf 6567779555349635563528) (lf 2056439) (lf 2056439))) (node (node (lf 10268893321) (lf 864793393975787578) (lf 882808887232200764) (lf 10268893321)) (node (lf 138001394393267) (lf 819740897712701468) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925315) (lf 136347495596108) (lf 1925315) (lf 1925315)) (node (lf 3309863) (lf 6567779557548658819084) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3244381) (lf 97866467393556) (lf 10000375941)) (node (lf 125355399856260) (lf 684626311687372816) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630279) (lf 8043681231726390607918) (lf 1630279) (lf 1630279)) (node (lf 1657395039200723048) (lf 81370236551188) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5167521805) (lf 89619861962768) (lf 7748515306650433257508) (lf 5167521805)) (node (lf 16040452263) (lf 8043681215233716191248) (lf 16040452263) (lf 16040452263)) (node (lf 12322920488879339945998) (lf 131948912214068) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136905775554745) (lf 945864778902454335) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 46730922074117) (lf 107214061273134) (lf 7305757427780161077298) (lf 46730922074117)) (node (lf 101717107859607) (lf 9150422813661565763608) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711753881) (lf 1116998268757835840) (lf 16711753881) (lf 16711753881)) (node (lf 3219847) (lf 7231925392399170682888) (lf 3219847) (lf 3219847))) (node (node (lf 12550627467) (lf 981890282822516800) (lf 9003056046445689634876) (lf 12550627467)) (node (lf 68723839311931) (lf 837755298235498524) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547813) (lf 1080981565829988436) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 93467883945996) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 3441009) (lf 7748515297854340235284) (lf 13355786375)) (node (lf 1368229) (lf 7084252365015470014480) (lf 1368229) (lf 1368229)) (node (lf 57729259987013) (lf 8855401021365870575662) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443662515) (lf 11006631972) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 107212584681496) (lf 127554355527716) (lf 5301985295)) (node (lf 32439284441139) (lf 8043744265628499492880) (lf 32439284441139) (lf 32439284441139)) (node (lf 1974417) (lf 9298023804341949300790) (lf 1974417) (lf 1974417)) (node (lf 16846315739) (lf 1098993770618060882) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771907383428) (lf 107214866432052) (lf 9003056040948131495986) (lf 85771907383428)) (node (lf 66524816023607) (lf 9298059816646293913624) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294605) (lf 9298276011418640646208) (lf 51133398294605) (lf 51133398294605)) (node (lf 3490065) (lf 8560136001704948105224) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736230924) (lf 1117002671837872200) (lf 1098986069003305028) (lf 85837127663781805736230924)) (node (lf 8389107741) (lf 9298059818845317169180) (lf 8389107741) (lf 8389107741)) (node (lf 15503777959) (lf 860268901815189512) (lf 15503777959) (lf 15503777959)) (node (lf 3473729) (lf 7305793435686459179020) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 6272631656766815633428) (lf 1204357)) (node (lf 778255) (lf 981897981551394894) (lf 127556905664586) (lf 778255)) (node (lf 1581121) (lf 900815587817979950) (lf 1581121) (lf 1581121)) (node (lf 16175145161) (lf 860285394758287372) (lf 16175145161) (lf 16175145161))) (node (node (lf 84122371432581) (lf 3391869) (lf 9003056024455457079316) (lf 84122371432581)) (node (lf 32438747488267) (lf 864770297587728400) (lf 32438747488267) (lf 32438747488267)) (node (lf 15638012041) (lf 105558217064500) (lf 15638012041) (lf 15638012041)) (node (lf 1135043461982863588) (lf 12819251250) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956877) (lf 878301993364799516) (lf 6789203553321033809962) (lf 9731956877)) (node (lf 33538661834789) (lf 7084333434206809341976) (lf 33538661834789) (lf 33538661834789)) (node (lf 46734814781461) (lf 900822185156345914) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980541628) (lf 76974940848136) (lf 16980541628) (lf 16980541628))) (node (node (lf 31337759301641) (lf 837769597188259894) (lf 111063023042616) (lf 31337759301641)) (node (lf 1116998273120780440) (lf 9150666008041444212760) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 942187) (lf 9298140907827865796680) (lf 942187) (lf 942187)) (node (lf 3408159) (lf 6051198665889813790732) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 6567806583544469602324) (lf 2483101701)) (node (lf 303139) (lf 1080983768276009050) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 9150422825756193669166) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 747678908379611156) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624270987) (lf 878287698908119056) (lf 7231952429390097743908) (lf 13624270987)) (node (lf 164929563033612) (lf 9297996761853464100880) (lf 164929563033612) (lf 164929563033612)) (node (lf 42336231399437) (lf 5637767220) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781943) (lf 12617244732) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 1116999920441557020) (lf 108863060230186) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 7084369463003828371480) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430036119) (lf 900825483691229248) (lf 14430036119) (lf 14430036119)) (node (lf 2023615) (lf 7748371176069194350600) (lf 2023615) (lf 2023615))) (node (node (lf 12416393353) (lf 927848738104918074) (lf 891816086486958140) (lf 12416393353)) (node (lf 102816351084699) (lf 85767007666204) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 1117010363385823308) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 7305649320498383061004) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 7748461254658811691028) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 7379382255796850196496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 927837185985052718) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 202318730371176) (lf 9932890132) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 86321394720901) (lf 107212048072720) (lf 9002893903664964468772) (lf 86321394720901)) (node (lf 131403384971407) (lf 927820693310636048) (lf 131403384971407) (lf 131403384971407)) (node (lf 13893197967) (lf 1117010363385823284) (lf 13893197967) (lf 13893197967)) (node (lf 16712114361) (lf 13289119814) (lf 16712114361) (lf 16712114361))) (node (node (lf 83417800140907063963435012) (lf 107214061338670) (lf 9002857882564526833714) (lf 83417800140907063963435012)) (node (lf 135801968418967) (lf 7600923333064909127704) (lf 135801968418967) (lf 135801968418967)) (node (lf 67626206978123) (lf 9150512907644345892928) (lf 67626206978123) (lf 67626206978123)) (node (lf 3326211) (lf 9002812823478508863496) (lf 3326211) (lf 3326211))) (node (node (lf 1286173) (lf 1135012670153392192) (lf 891820484533469252) (lf 1286173)) (node (lf 4094124061) (lf 864776895462899740) (lf 4094124061) (lf 4094124061)) (node (lf 7047274567) (lf 1117024657037197396) (lf 7047274567) (lf 7047274567)) (node (lf 3178809) (lf 97865930522636) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 9002893894868871446548) (lf 13355901063)) (node (lf 1908903) (lf 8855139796094808195088) (lf 1908903) (lf 1908903)) (node (lf 1477220814650114056) (lf 9298276001523035996206) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16846315699) (lf 11140849702) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 89620398833688) (lf 7231889380094826070054) (lf 11745222795)) (node (lf 32439284424723) (lf 9298140877041540218896) (lf 32439284424723) (lf 32439284424723)) (node (lf 47834460741651) (lf 9298059833138968330294) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846119099) (lf 778332) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677910023) (lf 109964249595956) (lf 7453331383668640809016) (lf 1677910023)) (node (lf 66524279119897) (lf 981868287690899480) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398229021) (lf 981894675969966152) (lf 51133398229021) (lf 51133398229021)) (node (lf 3277077) (lf 882780299929878536) (lf 3277077) (lf 3277077))) (node (node (lf 103914386137229) (lf 113260637044812) (lf 7748542346939895201862) (lf 103914386137229)) (node (lf 139101174472861) (lf 981870486714155036) (lf 139101174472861) (lf 139101174472861)) (node (lf 66528037642341) (lf 860290892048072712) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178821) (lf 107761535320076) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 7231862348601457147924) (lf 1204359)) (node (lf 1564827) (lf 1135020368882270286) (lf 1098993765584699474) (lf 1564827)) (node (lf 11806492703664705601568) (lf 1116988373152989230) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943819) (lf 891817738975625228) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379382255801213173892) (lf 3506557) (lf 6567806592340562624548) (lf 7379382255801213173892)) (node (lf 129205167055019) (lf 981863889644191760) (lf 129205167055019) (lf 129205167055019)) (node (lf 58829979623499) (lf 981890277923356724) (lf 58829979623499) (lf 58829979623499)) (node (lf 138555110105316) (lf 909828286174543928) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 9731940489) (lf 900827138327379996) (lf 801734198334734378) (lf 9731940489)) (node (lf 64324987412517) (lf 783709903683698712) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045589) (lf 9298059835337991585850) (lf 64327672045589) (lf 64327672045589)) (node (lf 1056863) (lf 6936642379230459625480) (lf 1056863) (lf 1056863))) (node (node (lf 10330320810210796666888) (lf 107214598144054) (lf 9002956965054864048184) (lf 10330320810210796666888)) (node (lf 32439015923739) (lf 6862972507520915324956) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 113255335444556) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 7231790286609372577804) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 9002776801278559600660) (lf 4630618117)) (node (lf 1351843) (lf 1135026965952036954) (lf 1351843) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 7600923345159537033262) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943823) (lf 860288693830090772) (lf 16040943823) (lf 16040943823))) (node (node (lf 7453250302387237781643) (lf 107212047810576) (lf 101166076067876) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 864770298930003984) (lf 25841409253391) (lf 25841409253391)) (node (lf 1495237412451287052) (lf 136347495530548) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 66528440393833) (lf 945863686705791044) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161240211) (lf 107214061076526) (lf 1098971775352143914) (lf 14161240211)) (node (lf 31339772796951) (lf 819738700702728216) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108003719927611542) (lf 8855337980866691924032) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8658067569) (lf 6272640657369000624136) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 1116994973108994106) (lf 111063291478076) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 1134992876326256668) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258149) (lf 1117024657037197388) (lf 7047258149) (lf 7047258149)) (node (lf 3440943) (lf 9002749775282748817420) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 9002839851673342902292) (lf 2617319431)) (node (lf 12282355879) (lf 7895891089861657165840) (lf 12282355879) (lf 12282355879)) (node (lf 118211393151111) (lf 1116988373153185838) (lf 118211393151111) (lf 118211393151111)) (node (lf 1974505) (lf 882810541331480612) (lf 1974505) (lf 1974505))) (node (node (lf 85771571798154) (lf 1080953530431176720) (lf 9002902910864219226148) (lf 85771571798154)) (node (lf 1974447) (lf 1116971880478769168) (lf 1974447) (lf 1974447)) (node (lf 131405532717255) (lf 1135039055815114804) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389615731) (lf 13557555274) (lf 8389615731) (lf 8389615731))) (node (node (lf 83418980840616371454885892) (lf 1080959579020197934) (lf 9002893911361545863218) (lf 83418980840616371454885892)) (node (lf 9076653869361651925142) (lf 8855301930079440338968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 1080969471202066496) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 7748461248061741924360) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 109962102210632) (lf 909834883042984004) (lf 51129237020685)) (node (lf 35738221977629) (lf 9150449837458353291292) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040927463) (lf 9150666044325327929434) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 7748461250260765179916) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13745036271623) (lf 3342709) (lf 108861583835156) (lf 13745036271623)) (node (lf 1351817) (lf 6862972500923845558288) (lf 1351817) (lf 1351817)) (node (lf 13490512009) (lf 100060658843700) (lf 13490512009) (lf 13490512009)) (node (lf 68727597867123) (lf 882798991828877354) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892968591) (lf 963859940656201752) (lf 97867675353126) (lf 13892968591)) (node (lf 102816619585683) (lf 6420169582758764707864) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020455122562727954) (lf 1116992771199696950) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329235005) (lf 15570108511) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691175943) (lf 5637570595) (lf 9002857885863061717048) (lf 3691175943)) (node (lf 11511308765289750364184) (lf 8855364980474223640600) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 68725718556701) (lf 927851480038883400) (lf 68725718556701) (lf 68725718556701)) (node (lf 3408153) (lf 108860778528776) (lf 3408153) (lf 3408153))) (node (node (lf 103364630364300) (lf 117658683621452) (lf 115462009143366) (lf 103364630364300)) (node (lf 1135012671898730652) (lf 927827290783072284) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282196222757368004680) (lf 74773166784520) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342661) (lf 891789698207891468) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 286725) (lf 3424585) (lf 115458116829196) (lf 286725)) (node (lf 778273) (lf 131954482479180) (lf 127556637229126) (lf 778273)) (node (lf 516155) (lf 8043744272225569259548) (lf 516155) (lf 516155)) (node (lf 136904835915977) (lf 1098983321566609416) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9739988966106397196292) (lf 3449251) (lf 8560235087493820203028) (lf 9739988966106397196292)) (node (lf 1908921) (lf 7895990169053459496976) (lf 1908921) (lf 1908921)) (node (lf 15638012101) (lf 864793387331960884) (lf 15638012101) (lf 15638012101)) (node (lf 66528305913909) (lf 860290894866645042) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10035172900632860393480) (lf 1116982327987077144) (lf 7748515307749944885286) (lf 10035172900632860393480)) (node (lf 1089971177395601554) (lf 702645109854011416) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1089988771729391762) (lf 9298276005921082507318) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 14020088513050675216444) (lf 6051162634893771505672) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14429659287) (lf 119859854393396) (lf 107764488110136) (lf 14429659287)) (node (lf 12416639129) (lf 1116976278525345816) (lf 12416639129) (lf 12416639129)) (node (lf 778331) (lf 981894675970031688) (lf 778331) (lf 778331)) (node (lf 3375389) (lf 9002956938666584981512) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3162451) (lf 90169885884436) (lf 1597579)) (node (lf 2214830105) (lf 136352529055828) (lf 1099005860212703324) (lf 2214830105)) (node (lf 581699) (lf 8855256906177794457646) (lf 581699) (lf 581699)) (node (lf 1126030764498567338) (lf 105012756447244) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5033287691) (lf 3441023) (lf 6936777502612443775012) (lf 5033287691)) (node (lf 8633913991695749628042) (lf 819734302119346192) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314800843) (lf 927851479636181044) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986667575) (lf 12819300408) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 89620667334684) (lf 9002839863767970807850) (lf 1812111379)) (node (lf 31339638464533) (lf 864774695634239512) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672278) (lf 9150512904345811009594) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974943) (lf 8559955857719852957704) (lf 974943) (lf 974943))) (node (node (lf 84122774184073) (lf 1080971125167358006) (lf 7305793462074738245692) (lf 84122774184073)) (node (lf 94905178124558541550600218) (lf 8855220867485170778140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 117653516222540) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 81373255860236) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 7453286327881157722132) (lf 10000343173)) (node (lf 3557072901) (lf 1135043458626453624) (lf 3557072901) (lf 3557072901)) (node (lf 1026930679425286276) (lf 7600959373956556062766) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8855513644349823500462) (lf 945860935041040404) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140957189) (lf 864780748316999696) (lf 103365099356196) (lf 1140957189)) (node (lf 11745452175) (lf 900799095412162576) (lf 11745452175) (lf 11745452175)) (node (lf 43435743043599) (lf 1135020364117164084) (lf 43435743043599) (lf 43435743043599)) (node (lf 13872528070710259417144) (lf 13154902084) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 46730922074131) (lf 900815593925050414) (lf 101167015591986) (lf 46730922074131)) (node (lf 101717107957927) (lf 837753098675372056) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040009) (lf 963875879145537600) (lf 2040009) (lf 2040009)) (node (lf 3162371) (lf 8560054936911655288840) (lf 3162371) (lf 3162371))) (node (node (lf 14698127515) (lf 107215269232704) (lf 12617220156) (lf 14698127515)) (node (lf 35738222026805) (lf 7084387479601361141788) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638241477) (lf 8855401038958056620110) (lf 15638241477) (lf 15638241477)) (node (lf 3309875) (lf 6567806579146423091212) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 103364025614356) (lf 9597689991)) (node (lf 15503515783) (lf 6420169578360718196752) (lf 15503515783) (lf 15503515783)) (node (lf 8486466154191170060422) (lf 1080959575597416494) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577896691) (lf 1044925280483532836) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973575) (lf 878287699444989976) (lf 9002956954059747770404) (lf 1140973575)) (node (lf 1974417) (lf 1080943082922999824) (lf 1974417) (lf 1974417)) (node (lf 1695889) (lf 864791189650931766) (lf 1695889) (lf 1695889)) (node (lf 16980599019) (lf 1044950569250971730) (lf 16980599019) (lf 16980599019))) (node (node (lf 702645114753925252) (lf 100066497314868) (lf 115460666966066) (lf 702645114753925252)) (node (lf 31339772813337) (lf 900803493995544600) (lf 31339772813337) (lf 31339772813337)) (node (lf 137453652033690) (lf 8855419045659984740416) (lf 137453652033690) (lf 137453652033690)) (node (lf 3408145) (lf 7231970428395444469768) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736280084) (lf 1080973874818842696) (lf 9002956971651933814852) (lf 85837127663781805736280084)) (node (lf 4094074909) (lf 8043681221830785957916) (lf 4094074909) (lf 4094074909)) (node (lf 16040911015) (lf 127556167467103) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 7231970430594467725324) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 1098955282677727244) (lf 77978150488493595035746308)) (node (lf 188431) (lf 138551552344140) (lf 115462277578826) (lf 188431)) (node (lf 1564859) (lf 9298275991627431346204) (lf 1564859) (lf 1564859)) (node (lf 136904835899593) (lf 738667311078342668) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9740205143287027277828) (lf 3187075) (lf 9932865556) (lf 9740205143287027277828)) (node (lf 1400875) (lf 9297942718657935556624) (lf 1400875) (lf 1400875)) (node (lf 1908937) (lf 1116994970222805044) (lf 1908937) (lf 1908937)) (node (lf 139104933028083) (lf 97862910967858) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224996691971784712) (lf 89620667072540) (lf 9002956955159259398182) (lf 1224996691971784712)) (node (lf 31339638579237) (lf 9297861658262689251352) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045651) (lf 864793388674187322) (lf 64327672045651) (lf 64327672045651)) (node (lf 139105000128700) (lf 7305541231908302716936) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 7896026202252887867526) (lf 136347495456820) (lf 108863999754296) (lf 7896026202252887867526)) (node (lf 16711688377) (lf 8855419023669752184856) (lf 16711688377) (lf 16711688377)) (node (lf 876645) (lf 8855401035659521736776) (lf 876645) (lf 876645)) (node (lf 3490077) (lf 127552476479496) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3293523) (lf 7748380189865518874644) (lf 1089541)) (node (lf 4362346521) (lf 1080981571400237142) (lf 4362346521) (lf 4362346521)) (node (lf 1630403) (lf 837765193303277614) (lf 1630403) (lf 1630403)) (node (lf 7584211023) (lf 9396019212) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 131952334995523) (lf 97867541135396) (lf 11476770955)) (node (lf 4093943821) (lf 837748700628860944) (lf 4093943821) (lf 4093943821)) (node (lf 1053962173196812426) (lf 1117002666804314164) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130743) (lf 1044940129527726140) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 981891931620196380) (lf 8560172049193664806954) (lf 10134659219)) (node (lf 64325524299813) (lf 1080947480969248792) (lf 64325524299813) (lf 64325524299813)) (node (lf 16577650899) (lf 9150666026733141884986) (lf 16577650899) (lf 16577650899)) (node (lf 2056431) (lf 6789140484234552836104) (lf 2056431) (lf 2056431))) (node (node (lf 12416393367) (lf 900827140340645946) (lf 8560172059089269456956) (lf 12416393367)) (node (lf 103916399583387) (lf 837755296490618908) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925283) (lf 138546787287116) (lf 1925283) (lf 1925283)) (node (lf 3326247) (lf 6789140486433576091660) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3277149) (lf 9002812830075578630164) (lf 11074117765)) (node (lf 1368103) (lf 6715299469142098378768) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 8855337970971087274030) (lf 47834058006599) (lf 47834058006599)) (node (lf 202317723713640) (lf 1044940126843371540) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 5167620109) (lf 107212048007184) (lf 882795693092667428) (lf 5167620109)) (node (lf 16040452239) (lf 8855337954478412857360) (lf 16040452239) (lf 16040452239)) (node (lf 12322920488879339913230) (lf 136347495596084) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130793) (lf 945864786217418822) (lf 16712130793) (lf 16712130793))) (node (node (lf 46732801155093) (lf 927837191689322542) (lf 846774592655032370) (lf 46732801155093)) (node (lf 135802102669463) (lf 9297996766251510611992) (lf 135802102669463) (lf 135802102669463)) (node (lf 136353804779672) (lf 1135012667535753280) (lf 136353804779672) (lf 136353804779672)) (node (lf 3227907) (lf 7305712368694143107080) (lf 3227907) (lf 3227907))) (node (node (lf 14698111115) (lf 981891934036115520) (lf 134153036005436) (lf 14698111115)) (node (lf 4094124085) (lf 8855274910680699322396) (lf 4094124085) (lf 4094124085)) (node (lf 15369543845) (lf 1080983764853276756) (lf 15369543845) (lf 15369543845)) (node (lf 3408183) (lf 6789203536828359393292) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 882786896999645204) (lf 11208351879)) (node (lf 11208532105) (lf 7379400270195359711248) (lf 11208532105) (lf 11208532105)) (node (lf 40136939708425) (lf 9298122879135705120814) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577880275) (lf 1044926379995160614) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 837759151089598488) (lf 9003056033251550101540) (lf 9731956875)) (node (lf 30240126951443) (lf 8855401004873196158992) (lf 30240126951443) (lf 30240126951443)) (node (lf 131955221397648) (lf 900819986133090358) (lf 131955221397648) (lf 131955221397648)) (node (lf 16846315707) (lf 127556167467100) (lf 16846315707) (lf 16846315707))) (node (node (lf 85772108734596) (lf 105564055535668) (lf 134152364916786) (lf 85772108734596)) (node (lf 66524279136281) (lf 927825091357147160) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605909) (lf 927851479636213832) (lf 68725718605909) (lf 68725718605909)) (node (lf 3522833) (lf 103363220307976) (lf 3522833) (lf 3522833))) (node (node (lf 86322065875085) (lf 1135017065582231587) (lf 127556503011396) (lf 86322065875085)) (node (lf 106115557187741) (lf 927827290380402716) (lf 106115557187741) (lf 106115557187741)) (node (lf 9076870068535266164902) (lf 738665112055087112) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506497) (lf 7748515293456293724172) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 6567779561946705330196) (lf 1335429)) (node (lf 86441664369572614215221262) (lf 1080977171206242382) (lf 134153975529546) (lf 86441664369572614215221262)) (node (lf 11806208975238779568160) (lf 95662612316206) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9150666052579048063176) (lf 860288693293219852) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10268778629) (lf 3416479) (lf 134150351650836) (lf 10268778629)) (node (lf 58827831894059) (lf 900799095143563280) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663051) (lf 927847081589604404) (lf 1663051) (lf 1663051)) (node (lf 138555110105330) (lf 860290895269298232) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 9731956877) (lf 837759151358033948) (lf 6936777505910978658346) (lf 9731956877)) (node (lf 33538661834773) (lf 7379481339386699038744) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158293) (lf 900822185693216826) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056891) (lf 6051198663690790535176) (lf 1056891) (lf 1056891))) (node (node (lf 18143619751945) (lf 878304194132918326) (lf 945857082992246840) (lf 18143619751945)) (node (lf 1531963) (lf 9298239960631389061144) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 9150666034429723279432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 6124985642184786214924) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 6789167512429386874900) (lf 4630585349)) (node (lf 319523) (lf 1080983770423492698) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 9297996778346138517550) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175194343) (lf 860280997248581652) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 783715955024183312) (lf 7305739405685070168100) (lf 11476885643)) (node (lf 164930771042316) (lf 7379562399781945344016) (lf 164930771042316) (lf 164930771042316)) (node (lf 51132458688525) (lf 117653516156980) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577650871) (lf 1098983325056270396) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 1134996726765027356) (lf 111062083518506) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 7379517368183718068248) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16577650839) (lf 7600959383852160712768) (lf 16577650839) (lf 16577650839)) (node (lf 1958079) (lf 8560027915313891016712) (lf 1958079) (lf 1958079))) (node (node (lf 828746454143238280) (lf 963877535123947578) (lf 8560181066288524214332) (lf 828746454143238280)) (node (lf 138001260109995) (lf 85767544537116) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 1135024762163740748) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 738667310877016076) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 828743701471100948) (lf 13221798021)) (node (lf 10847144912193109418018) (lf 684626313297985552) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 98531217821732469624815622) (lf 95663149383726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194345) (lf 1098983322371915796) (lf 16175194345) (lf 16175194345))) (node (node (lf 702640716170477700) (lf 963877532305375248) (lf 7748524313849688014884) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 79170474967056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040714439) (lf 1135024762163740724) (lf 16040714439) (lf 16040714439)) (node (lf 16712016057) (lf 13288333382) (lf 16712016057) (lf 16712016057))) (node (node (lf 83418980732527781374738436) (lf 963865988708352046) (lf 7305793456577180106802) (lf 83418980732527781374738436)) (node (lf 135801968320663) (lf 864774696976515096) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961242) (lf 9298086860234290741312) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 6936804508817045258248) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 109962102145096) (lf 8560181070686570725444) (lf 15944730714125)) (node (lf 8389107771) (lf 7600923335263932383260) (lf 8389107771) (lf 8389107771)) (node (lf 7047274535) (lf 1135039055815114836) (lf 7047274535) (lf 7047274535)) (node (lf 3211577) (lf 9002812825677532119052) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 7748524305053594992660) (lf 13356032135)) (node (lf 12416508041) (lf 9150287701274697891856) (lf 12416508041) (lf 12416508041)) (node (lf 13490512069) (lf 837769590141796404) (lf 13490512069) (lf 13490512069)) (node (lf 16309182643) (lf 860285396771553322) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 107212584878104) (lf 7305676356389798494246) (lf 13892706443)) (node (lf 63225878470707) (lf 9150666003643397701648) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020456222141603906) (lf 927841584031563830) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9298289549712696230074) (lf 134148203970623) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691192343) (lf 10939367476) (lf 7748479288848530505784) (lf 3691192343)) (node (lf 66524816023577) (lf 1080947480969445400) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605853) (lf 1080973869248512072) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293461) (lf 107761266884616) (lf 3293461) (lf 3293461))) (node (node (lf 846763051944411276) (lf 113262784528460) (lf 111063962566726) (lf 846763051944411276)) (node (lf 105565801365660) (lf 1080949679992700956) (lf 105565801365660) (lf 105565801365660)) (node (lf 66528037642313) (lf 882810539452432392) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195205) (lf 9002893890470824935436) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 7305649324896429572116) (lf 1335431)) (node (lf 1237135) (lf 117660831105108) (lf 127557442535506) (lf 1237135)) (node (lf 11806492703664705568800) (lf 1135002771930906670) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943787) (lf 891789698409218060) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 3539325) (lf 6936741473815424745508) (lf 1138699)) (node (lf 837765199679471754) (lf 1080943082922737680) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99740291233317385855918146) (lf 1080969471201902644) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2023543) (lf 945860937456959544) (lf 2023543) (lf 2023543))) (node (node (lf 1187981) (lf 89620667269148) (lf 97867943788586) (lf 1187981)) (node (lf 64324987412501) (lf 9150368770466037219352) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 102260219150394) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007735) (lf 7231790284410349322248) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345598996) (lf 927848737836482614) (lf 12348784696) (lf 10330428900450345598996)) (node (lf 67623924883483) (lf 7084333436405832597532) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876163) (lf 963883575726948428) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 7305577262904345001996) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3539287) (lf 6789203541226405904404) (lf 2483200005)) (node (lf 1368227) (lf 1117024659922944112) (lf 1368227) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 864786791604420654) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943791) (lf 882810540257738772) (lf 16040943791) (lf 16040943791))) (node (node (lf 1155085) (lf 819744752043212816) (lf 9002839860469435924516) (lf 1155085)) (node (lf 11142112669538808283150) (lf 8043645186436697161744) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1495245658989871116) (lf 138546787221556) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 66528306077753) (lf 945863680263340100) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 819750800632234030) (lf 127554758180906) (lf 14161436819)) (node (lf 30239992635415) (lf 8855256894083166552088) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761481) (lf 9150485886046581620800) (lf 1761481) (lf 1761481)) (node (lf 8658067521) (lf 91268592222216) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 1135009371618508858) (lf 945859282015502396) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 7084369465202851627036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564549) (lf 1135039055815114828) (lf 7852564549) (lf 7852564549)) (node (lf 3457327) (lf 6789149493632830849036) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3178857) (lf 7231970434992514236436) (lf 4764803079)) (node (lf 11745419399) (lf 8043465042451602014224) (lf 11745419399) (lf 11745419399)) (node (lf 127007486173319) (lf 1135002771931103278) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990771) (lf 882795693293994020) (lf 1990771) (lf 1990771))) (node (node (lf 85771370446980) (lf 1080971122617221136) (lf 111061680865316) (lf 85771370446980)) (node (lf 16174817455) (lf 1134986279256686608) (lf 16174817455) (lf 16174817455)) (node (lf 1071970524325265550) (lf 1135043453861691444) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389615707) (lf 13556768842) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980840616371656237060) (lf 1080971124630487086) (lf 8560181060790966075442) (lf 83418980840616371656237060)) (node (lf 9076653869361651826838) (lf 9150449835259330035736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 1116998268757901376) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326217) (lf 828737104401334280) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569877) (lf 109964249694280) (lf 111063828348996) (lf 51131384569877)) (node (lf 68723839311925) (lf 9298023790048298139676) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577798375) (lf 9298276025712291807322) (lf 16577798375) (lf 16577798375)) (node (lf 3440955) (lf 828739303424589836) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40133852209159) (lf 3252619) (lf 9002902902068126203924) (lf 40133852209159)) (node (lf 1908901) (lf 7084333429808762830864) (lf 1908901) (lf 1908901)) (node (lf 15638012103) (lf 100061195714612) (lf 15638012103) (lf 15638012103)) (node (lf 66528306159701) (lf 1044940128319766570) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7600842263877932630150) (lf 963877532842246168) (lf 6936804525309719674918) (lf 7600842263877932630150)) (node (lf 133603213631667) (lf 702645108243398680) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020456222074355730) (lf 9150512902146787754038) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 14020102025499227619420) (lf 1099005865245966440) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838921751) (lf 10939433012) (lf 7305793459875714990136) (lf 5838921751)) (node (lf 11511308769138242387992) (lf 9150512885654113337368) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 68725718491165) (lf 7896134315027861192776) (lf 68725718491165) (lf 68725718491165)) (node (lf 3424537) (lf 9002902895471056437256) (lf 3424537) (lf 3424537))) (node (node (lf 103364630315148) (lf 117660831105100) (lf 9002956972751445442630) (lf 103364630315148)) (node (lf 138551150198940) (lf 981870486714220572) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282196226605860044872) (lf 1044940126038065160) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3162439) (lf 8560181039900245147660) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3457353) (lf 9002956940865608237068) (lf 90119)) (node (lf 221207) (lf 136350381572172) (lf 9003056051943247773766) (lf 221207)) (node (lf 516151) (lf 9298140883638609985564) (lf 516151) (lf 516151)) (node (lf 16712016103) (lf 860268902083624972) (lf 16712016103) (lf 16712016103))) (node (node (lf 9740205138888510980100) (lf 3473785) (lf 115458653700116) (lf 9740205138888510980100)) (node (lf 1908873) (lf 8043564121643404345360) (lf 1908873) (lf 1908873)) (node (lf 13490495625) (lf 900822184887795764) (lf 13490495625) (lf 13490495625)) (node (lf 68727329169461) (lf 882810542271004722) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035172900632860393480) (lf 1134996726496591896) (lf 107763280150566) (lf 10035172900632860393480)) (node (lf 1089973376418857106) (lf 702645110390882328) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1089990970752647314) (lf 7379562422871689527354) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 14020102025498824769596) (lf 6789032397843495747592) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12282159251) (lf 131952334995508) (lf 9002893914660080746552) (lf 12282159251)) (node (lf 16711622839) (lf 1134990677303263256) (lf 16711622839) (lf 16711622839)) (node (lf 778327) (lf 1080973869248577608) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 1044909887320719368) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3195219) (lf 9002749779680795328532) (lf 1335443)) (node (lf 2214830097) (lf 138549404860500) (lf 16375513180) (lf 2214830097)) (node (lf 614467) (lf 9150404811357684154414) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 1044940126306500620) (lf 1957999) (lf 1957999))) (node (node (lf 5033517067) (lf 3473791) (lf 7231925407792333471780) (lf 5033517067)) (node (lf 4093992997) (lf 819734302656217104) (lf 4093992997) (lf 4093992997)) (node (lf 1053962173398212802) (lf 109956800512052) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712130803) (lf 12348809272) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 107212853379100) (lf 103365502009386) (lf 3422724115)) (node (lf 64325255864357) (lf 900803493190074392) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248573974) (lf 1080966172667183162) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 909407) (lf 81372987424776) (lf 909407) (lf 909407))) (node (node (lf 101715094462613) (lf 1135007172595253302) (lf 7453367414664683094076) (lf 101715094462613)) (node (lf 103916399648939) (lf 9150368772665060474908) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892515) (lf 119852807913548) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 9002677717688710758412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 7748434233061047418900) (lf 11074084997)) (node (lf 6778429477) (lf 5756068777307456864272) (lf 6778429477) (lf 6778429477)) (node (lf 1026930679425286276) (lf 900815588623450158) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1974385) (lf 945837291984273428) (lf 1974385) (lf 1974385))) (node (node (lf 1946296333) (lf 878307490117713936) (lf 9002857874867945439268) (lf 1946296333)) (node (lf 16040452267) (lf 7600959357463881646096) (lf 16040452267) (lf 16040452267)) (node (lf 12322920488879339946054) (lf 117653516222516) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 136905775554793) (lf 13154115652) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29139004497941) (lf 900827139535339566) (lf 9002839868166017318962) (lf 29139004497941)) (node (lf 101717107957911) (lf 837753099212242968) (lf 101717107957911) (lf 101717107957911)) (node (lf 1646745) (lf 981890277923455040) (lf 1646745) (lf 1646745)) (node (lf 3187075) (lf 93467615510536) (lf 3187075) (lf 3187075))) (node (node (lf 12550627475) (lf 927847087293972544) (lf 1098981670956793916) (lf 12550627475)) (node (lf 4362575931) (lf 7379535384781250838556) (lf 4362575931) (lf 4362575931)) (node (lf 15638241445) (lf 9150666037728258162766) (lf 15638241445) (lf 15638241445)) (node (lf 3391797) (lf 6789167508031340363788) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134560903) (lf 3375473) (lf 9002857866071852417044) (lf 10134560903)) (node (lf 127005875364007) (lf 702640710196887568) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 1116988373153251374) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846332147) (lf 11006369828) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 783715955561054232) (lf 11006607396) (lf 3154255887)) (node (lf 131954281660560) (lf 1116971880478834704) (lf 131954281660560) (lf 131954281660560)) (node (lf 1974473) (lf 8855301946572114755638) (lf 1974473) (lf 1974473)) (node (lf 16980599003) (lf 14094426194) (lf 16980599003) (lf 16980599003))) (node (node (lf 85772108734610) (lf 107214597963828) (lf 9002956961756329164850) (lf 85772108734610)) (node (lf 66524279136309) (lf 8855337958876459368472) (lf 66524279136309) (lf 66524279136309)) (node (lf 137453651968154) (lf 9150666030031676768320) (lf 137453651968154) (lf 137453651968154)) (node (lf 3440913) (lf 7305757404690416893960) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736280076) (lf 1117002666804314147) (lf 1044942872669552708) (lf 85837127663781805736280076)) (node (lf 8389107765) (lf 8855337961075482624028) (lf 8389107765) (lf 8389107765)) (node (lf 16577781959) (lf 860264503768612872) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 8560136003903971360780) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 127552744914956) (lf 1106053)) (node (lf 778263) (lf 113262784577614) (lf 13556744266) (lf 778263)) (node (lf 1564855) (lf 819750793317351470) (lf 1564855) (lf 1564855)) (node (lf 16712016101) (lf 860280996711710732) (lf 16712016101) (lf 16712016101))) (node (node (lf 84122371432583) (lf 3219847) (lf 1098959680724238356) (lf 84122371432583)) (node (lf 3959808043) (lf 819734300642934800) (lf 3959808043) (lf 3959808043)) (node (lf 1646729) (lf 1135009369000722484) (lf 1646729) (lf 1646729)) (node (lf 139104933028069) (lf 1044940128856637490) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971768328) (lf 107212853116956) (lf 127554489745446) (lf 1224996691971768328)) (node (lf 31339638579221) (lf 783709901536215064) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995624981) (lf 9150449853951027707962) (lf 51132995624981) (lf 51132995624981)) (node (lf 139105000128700) (lf 630578720796672008) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1253401) (lf 138549404860468) (lf 9002902921859335503928) (lf 1253401)) (node (lf 136902151184537) (lf 9150566928849641881624) (lf 136902151184537) (lf 136902151184537)) (node (lf 942181) (lf 9298122893429356281928) (lf 942181) (lf 942181)) (node (lf 3522845) (lf 9003056017858387312648) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3342675) (lf 91269397528596) (lf 872488965)) (node (lf 4362346513) (lf 1117010368419266646) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 837765193840148526) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 1098983321835044876) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 878285499884830736) (lf 9002812838871671652388) (lf 13624254603)) (node (lf 1351112876378849292) (lf 837748701165731856) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 8634058124478159274122) (lf 1135017065582231604) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880247) (lf 12616982588) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 1080953531236483100) (lf 107763548586026) (lf 10403094675)) (node (lf 64325524299797) (lf 1116976278525083672) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430134423) (lf 9298239979323086733370) (lf 14430134423) (lf 14430134423)) (node (lf 2056383) (lf 7231862342004387381256) (lf 2056383) (lf 2056383))) (node (node (lf 10268876937) (lf 102265520750650) (lf 107764756545596) (lf 10268876937)) (node (lf 138001394393259) (lf 864776894657495068) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990851) (lf 981902372551442508) (lf 1990851) (lf 1990851)) (node (lf 3162411) (lf 6936714439023520940044) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3342685) (lf 6936804515414115024916) (lf 13221601413)) (node (lf 30239724199943) (lf 6862873421732043227152) (lf 30239724199943) (lf 30239724199943)) (node (lf 98531217821735768226848834) (lf 9150485876150976970798) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 202318730371182) (lf 1044916484390510612) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 81000833945388945089052676) (lf 927831143100301328) (lf 8560172045895129923620) (lf 81000833945388945089052676)) (node (lf 96218744414351) (lf 9150485859658302554128) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893198023) (lf 138546787287092) (lf 13893198023) (lf 13893198023)) (node (lf 16712130745) (lf 108864469696582) (lf 16712130745) (lf 16712130745))) (node (node (lf 29139004465157) (lf 927848737299611694) (lf 8560136024794692288562) (lf 29139004465157)) (node (lf 100617327796375) (lf 7379562404179991855128) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 927847081992372288) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 8560090965708674318344) (lf 3285391) (lf 3285391))) (node (node (lf 14698373275) (lf 1080971125838446656) (lf 7453376426261984362564) (lf 14698373275)) (node (lf 33539064504349) (lf 9297996768450533867548) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099005867796758692) (lf 1117012562409111636) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3424567) (lf 6936777489418304241676) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 8560172037099036901396) (lf 13355835527)) (node (lf 1515687) (lf 702640711807500304) (lf 1515687) (lf 1515687)) (node (lf 57729259986953) (lf 9150666020136072118318) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577880243) (lf 11140587558) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956871) (lf 878307490654584856) (lf 134151425392676) (lf 9731956871)) (node (lf 63225610018867) (lf 9150548910053085855760) (lf 63225610018867) (lf 63225610018867)) (node (lf 1728595) (lf 8855337975369133785142) (lf 1728595) (lf 1728595)) (node (lf 16846250203) (lf 127550328922204) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 109955995041827) (lf 7231970454783723536440) (lf 1237015)) (node (lf 35737953542169) (lf 83568521478168) (lf 35737953542169) (lf 35737953542169)) (node (lf 51133398294557) (lf 109956800544840) (lf 51133398294557) (lf 51133398294557)) (node (lf 3178773) (lf 9002857859474782650376) (lf 3178773) (lf 3178773))) (node (node (lf 103914386186389) (lf 1135017065582231619) (lf 9003056050843736145988) (lf 103914386186389)) (node (lf 139101174472891) (lf 85767544733724) (lf 139101174472891) (lf 139101174472891)) (node (lf 1908841) (lf 860280996443275272) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 882782498953134092) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3539277) (lf 6789140490831622602772) (lf 1597573)) (node (lf 1269911) (lf 1080977173353726030) (lf 1044950569250947154) (lf 1269911)) (node (lf 11806492703664705601592) (lf 95663149187118) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925227) (lf 860290892316508172) (lf 1925227) (lf 1925227))) (node (node (lf 10268844169) (lf 3441021) (lf 6936723459416915230756) (lf 10268844169)) (node (lf 90068884532267569981440010) (lf 79169937899536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033081294923) (lf 105558753935412) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355885498596) (lf 882810542673657912) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1187983) (lf 864780749122306076) (lf 7231925411090868355114) (lf 1187983)) (node (lf 64325524299827) (lf 783709903146827800) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045637) (lf 8855337977568157040698) (lf 64327672045637) (lf 64327672045637)) (node (lf 1056887) (lf 6567707497755597504520) (lf 1056887) (lf 1056887))) (node (node (lf 31337759285257) (lf 900827140072210486) (lf 8560235107285029503032) (lf 31337759285257)) (node (lf 33539064487979) (lf 9298275989428408090648) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 9298239987019668127816) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 6567707499954620760076) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 6936741465019331723284) (lf 1409392645)) (node (lf 352291) (lf 1117012567442522202) (lf 352291) (lf 352291)) (node (lf 97926090784102505085681668) (lf 7379562416274619760686) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175194319) (lf 860285395295158292) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 878297594512916496) (lf 7748461263454904713252) (lf 13624369291)) (node (lf 164930770993164) (lf 864770298393133072) (lf 164930770993164) (lf 164930770993164)) (node (lf 51132458639373) (lf 119852807847988) (lf 51132458639373) (lf 51132458639373)) (node (lf 9150697582724241866934) (lf 891820491177246788) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 1135014318951071772) (lf 115460130095146) (lf 14161207443)) (node (lf 1499191) (lf 819738700165857304) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 900825484228100160) (lf 135804116164807) (lf 135804116164807)) (node (lf 137455464202430) (lf 90169080578056) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 1269787) (lf 1080966176089964602) (lf 108864268189756) (lf 1269787)) (node (lf 138001260044443) (lf 1080949679992504348) (lf 138001260044443) (lf 138001260044443)) (node (lf 7852597349) (lf 1117012562409111628) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 8560027917512914272268) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7231862348606289805445) (lf 3195235) (lf 8560117993903508357140) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 7600743184681767469072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768159698950) (lf 963865983540887598) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194345) (lf 860288694903832612) (lf 16175194345) (lf 16175194345))) (node (node (lf 702640716170477700) (lf 981874338628845584) (lf 8560181053094384680996) (lf 702640716170477700)) (node (lf 1581231) (lf 963849490866470928) (lf 1581231) (lf 1581231)) (node (lf 13893165199) (lf 1117012562409111604) (lf 13893165199) (lf 13893165199)) (node (lf 1121531563521933496) (lf 111057050501194) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 83418980840616371656237074) (lf 981880387217866798) (lf 8560172053591711318066) (lf 83418980840616371656237074)) (node (lf 7010591510958326464662) (lf 7896071238244798824472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 963875879145603136) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 7231952413996934955016) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 109964249628744) (lf 108864805060676) (lf 18143888187405)) (node (lf 68723570860061) (lf 864776895999770652) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449927719) (lf 1135043453861691476) (lf 7449927719) (lf 7449927719)) (node (lf 3277113) (lf 7231952416195958210572) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7305658333200028598407) (lf 3277173) (lf 891794096254402580) (lf 7305658333200028598407)) (node (lf 15637733513) (lf 9297861653864642740240) (lf 15637733513) (lf 15637733513)) (node (lf 13490512069) (lf 864791188308672564) (lf 13490512069) (lf 13490512069)) (node (lf 9224480056519836713138) (lf 860288695306485802) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 927848735823216664) (lf 93469628776486) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 9298239956233342550032) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102157552558725185994768402) (lf 100061195894838) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2072701) (lf 134153237332060) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 13086851124) (lf 846777891189915704) (lf 5838675991)) (node (lf 11511056563710617616408) (lf 1116976278525280280) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 68725718556749) (lf 1117002666804346952) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326229) (lf 9002893888271801679880) (lf 3326229) (lf 3326229))) (node (node (lf 86321998758028) (lf 10939433036) (lf 945864779573641286) (lf 86321998758028)) (node (lf 138551351550138) (lf 1116978477548535836) (lf 138551351550138) (lf 138551351550138)) (node (lf 13282196226605860044900) (lf 945860934235734024) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260741) (lf 7453376395475658784780) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 7748371182666264117268) (lf 1597575)) (node (lf 1564823) (lf 119859854393428) (lf 9003056058540317540434) (lf 1564823)) (node (lf 12953559225) (lf 7379517380278345973806) (lf 12953559225) (lf 12953559225)) (node (lf 16846250187) (lf 909832137485139980) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885787659) (lf 3359103) (lf 93469494558756) (lf 2885787659)) (node (lf 1053944579064422562) (lf 1116971880478572560) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99739700883462732043010058) (lf 1116998268757737524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147479) (lf 105015709237304) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187977) (lf 107212853313564) (lf 9002812842170206535722) (lf 1187977)) (node (lf 33538930286629) (lf 9297942723055982067736) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308438262509879364) (lf 963872580610654266) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007727) (lf 7305577260705321746440) (lf 1007727) (lf 1007727))) (node (node (lf 10330428896601853558792) (lf 107214598209590) (lf 1098979471933538360) (lf 10330428896601853558792)) (node (lf 94902964506261946789871642) (lf 7379481341585722294300) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876131) (lf 981897974504865868) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 7748299120674179547148) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 6936777493816350752788) (lf 4630683653)) (node (lf 1400995) (lf 1135039058432458864) (lf 1400995) (lf 1400995)) (node (lf 125907571875973) (lf 8043645202929371578414) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911055) (lf 882786897200971796) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559947) (lf 878301992559493136) (lf 7231970443788607258660) (lf 15944059559947)) (node (lf 11142328850567594852366) (lf 8855301925681393827856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1495245658989821964) (lf 113255335444532) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 13872528070710259515496) (lf 107758515617860) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 7748434236364146507923) (lf 878301994572759086) (lf 134151828045866) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 9150404799263056248856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2040023) (lf 9298059838636526469184) (lf 2040023) (lf 2040023)) (node (lf 8658034801) (lf 6567806576947399835656) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 900825483422728227) (lf 8560235109484052758588) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 819740899189112860) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852564517) (lf 1135043453861691468) (lf 7852564517) (lf 7852564517)) (node (lf 3506479) (lf 6936723446222775697420) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 7748479269057321205780) (lf 2617368583)) (node (lf 15503581351) (lf 8855121781696298680336) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489772093634) (lf 927837186387722286) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852679251) (lf 945846088077295652) (lf 7852679251) (lf 7852679251))) (node (node (lf 85771571798148) (lf 1116999919636250640) (lf 945846087875969060) (lf 85771571798148)) (node (lf 16174669969) (lf 927820693713305616) (lf 16174669969) (lf 16174669969)) (node (lf 1695945) (lf 7379562420672666271798) (lf 1695945) (lf 1695945)) (node (lf 8389615675) (lf 115461539463250) (lf 8389615675) (lf 8389615675))) (node (node (lf 86321931657363) (lf 1116988376039227438) (lf 9002902918560800620594) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 9298023787849274884120) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407790235) (lf 1135012667535818816) (lf 138003407790235) (lf 138003407790235)) (node (lf 3293453) (lf 8560117987306438590472) (lf 3293453) (lf 3293453))) (node (node (lf 51131384569869) (lf 963880284506996808) (lf 945863680062013508) (lf 51131384569869)) (node (lf 4362575901) (lf 900805692481929244) (lf 4362575901) (lf 4362575901)) (node (lf 15638257863) (lf 9298276037806919712880) (lf 15638257863) (lf 15638257863)) (node (lf 3506491) (lf 8560117989505461846028) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13745036271621) (lf 3375481) (lf 7748542319452104507412) (lf 13745036271621)) (node (lf 15637880997) (lf 7379481334988652527632) (lf 15637880997) (lf 15637880997)) (node (lf 13490512009) (lf 1080963973643681844) (lf 13490512009) (lf 13490512009)) (node (lf 68727597867093) (lf 12819185706) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187857) (lf 981891931351760920) (lf 101166210285606) (lf 1187857)) (node (lf 133602945163411) (lf 6715317487938654404632) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605361344659) (lf 1080963973643927606) (lf 133605361344659) (lf 133605361344659)) (node (lf 14020102025499227619388) (lf 16376127604) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10268893331) (lf 13086916660) (lf 7748515317645549535288) (lf 10268893331)) (node (lf 12953526455) (lf 9298086838244058185752) (lf 12953526455) (lf 12953526455)) (node (lf 12839492372788973043788) (lf 9150512912042392404040) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3473689) (lf 111059801817096) (lf 3473689) (lf 3473689))) (node (node (lf 270363) (lf 119857706909772) (lf 1044943972181180486) (lf 270363)) (node (lf 138551351550108) (lf 1080949679992766492) (lf 138551351550108) (lf 138551351550108)) (node (lf 13282196226605860028488) (lf 1044909887320743944) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3211591) (lf 108861046964236) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p39359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x904182450988621422281c4310a051196216846486af103c1ab435b881e0d6a184c24106110c0e1208302860f090418342a5847e0a92233c42d08cd118e216846288bf10b422f4461885a1182255c42f095512b621784ac8a0f10c4283523f885e48fa984c23f26114ace12092b2a51f103c947535580a6496a9a9c5c30d251df6442877c8f271e4c10a535183de088a9a7c03f08754d362d186929077214c41d47cf910a1f3a9a5c06d044544260e181f4a05740ac8845349858a02c415053478eea21e29a2c5e90bc21b5a9a1c2410dd21b8c184510581ee03cc015443b884610ea816c6e70e1d14162188504a05740ac816851d220940ae28a851120554d0611483c9267f06e40f2533d8a2a477a99dc51d0a2a478299cc1cd01da088a3c7c7f10f1d4cde0de86e109e2155299ac6e907754cce06392c103c54c5e98b90cb2036143c86644478092111a998c6350c6616ca997c40f03060d5a441c885110535966ad8d6109e2359278dcf1b265e07740ef8f02a65f3c8c0ec8f0e9e373c6c78481db1ed14cb684791eb0a26486a995c72b0e154436211803f02b24bc421d45058cea1412884d031221a144c8844505827a1412994c04b24e90ef620683bca64f085c0da47b18fc61ec2992c1b52647085c0fc53218266141a98fc5e90bca1cda17bc23905ed4c7621881330a094c6e28991bca6331ba41de5317a62e407c2859020a62f146428990dea62b10c428253138ba601742fd931181122186430875b90a21d6a937c42d08fa177c23147b7a4de1eda987c0e705810efe20683bea61b103437483bea617070c0fd53098c4602e415153078e721a04380424b8476172c12553058b7217ea981c6410c7a16ca21bc423086d4c0656280c717bd4006805900109623fca97fc4710b7210ea97ecb3325fa4bfc63b837519014bfe1b4836d193d4bf65998b2f16420dac59252fb80a2058a97cc40d0cce19ac1e052f7896a12cc8f452f384764bca3fcc8510ff11dd64288774a5eb195c39b52f3809a092a978c7fb0eef1f8c3bb52ef9f023e2c2888f72a5db12dc78952eb8b42168c37a52e98b32166c37a52e782a20792133c72f0e5a1cac133835f043a0b52210c40b08414b962c38819103e228443787631072042c1008526a5c718bc20480e7057d4b8639d86dd0ae21c0c32792df9126225443452dd8c5e193a96dc73d08314b669638736a5af0b5405980fb09551f0e44687c2a5ab43442df91f0867f101c19f52d38eb21fd2968c03508710bfe015924d05fe0d6a967c0af09514b360e281c109514b2e45087b68f0f22543c352c9a4de2062963c6e50dc616ca06fc61b0c89036e06d801101bd4b1605784aaa587187c25584a700461bac2d952c18412042a95fc6e70e214af60dd8556a57702bc25652b98dc206f41d152b78c661cda95ac40d0de61cda222c05308894ace33a813d06094ac633285b30d521a5a957c31d0a3a049c0ad52ad8b760922955c5d900c61152954c087254f1e7c3acc88f0eb14a96021811b01ad4a8e02581f302d54a8608e80d8a53f08cc3ce87f310ba092421d86850bf54a763748736a53720cc4508778a5331d1c3f9529180864a4294bc0d5252b07b41115293875a088a948c11901b14a3e35a818b06b54a1e05592869013202444687f2a51b0474276528b901222343ce5289804a0044223528780320044054811b0136069411152858b7a00fc28e843ca50719cc3798306a5031454094815aa4ff10a432f812909f51dce3d088650ee51b1e3638736a4fb013c222527b82ee1a7c0d092798d8a49de3c08853111105b6373856482cf05b40098166a4eb02b406a52698d9a1cda92ec42f0c4602e4255485f825e04b4111482b8102039c934882b006a00cc868482b90be497401a823b005a092c13c85b50b9647c48c286bd105600162ea800524d717ec3d3d26b0f4d490e32184dc8f5b090492147558eaa1eb2939c7ab1003214440044438856110a938c7290ca2227c937c8a110cd1ff644688088e8f1d1c3fe4005800a00042ea8256a4db1ff4935c88d10b9204e43788128f5f22343d75269885600b4221c4830885499e0c28222905709ac883474f8e9e20aa932c5d308a5217e01692608e971d2c42f47ff8e961ffa931c42b088549862e69252a4bf10ac2234449885611223d4c88f0f5112162e28484a4bb00d492e802d24a549762e385cd23d9121621584850889496e21585c908914966098816aa4af1cfc3615255911a1e9a929c23b049549462ea85faa49f04cc0b5476990de1da2926c189030e00aa925c18102fe00aa924c6e719d307142b24b3f81ce0432108c21104121b7c1d287030fb22284448441b8806106a34dc1310609041606381048d2b1a6c2cd869496672cfc674837306ce2cca674cb3f19d20d945ae4b3f86e20d8c1b78b3ea48f08f4167829ca48b0f346865243826219ac1825241842e07ea91fc1c1038a12b291ed1930966461291dc21903f548e628b850b233548d67f484b7238948ce11e85a305fa09a2918d233246248d4863830d22a548ce919832306160c7c857523789e227f291ac311064e4292918d231246748cc18b832d214548ce85e8313228d48c68589141063645ea917c06d00e2088a916c04b02d548ae915922d005e00cc7c9522da4563c5401c8f02a45700c401b803d1e09) (ReplayFast.packedGroup 6 0xbce1798a9f19b20f0c4c58c9f0e861394661862d0c9e21c443988210fde4ddc101822d165e26362a08cd309d21394656936b1985262e17982e1153d0bce65d8cd9277e0f0c4c6898b26be0fcc1f88c9f191a1d0c11780cb26ee4f3c9d587ed0fca1f9c3f58c1b01c2082407280e301d21dac3ec87b310da330c08782b5056e193c326864310560a34428871f05aa1e741d1825b0e8a0bcc640535f997633641e18cdd0e764f7c64f822f26bd4f7e66c93df19b94f8e041810ca7bf4efc1e183ed191a4d749ecc2d718354efe9ef8cd905ca2a7c16d8c1b01ce2ee41718c9f04524efc1fa80c707864ebc08587190ec6206465d93d909c6330a9ecc6e927b14f7e5dc83c327be2a7c16c82e11836327c9f0c62f27514f7e5dc822707864f7c64f93790fda1dac3c68cbb01924d9c9ca53dfa77e2ee416b83ef183632349eec0c7279d4f6e0279262a7531d0c9d453d98996125424b93a319ad4f5e3be8766a7ab08249d553d384924f463d287faa79f039c147810b25c64f369658762a79708740da53c98dc24f1e24b8556a78b10643c081a0a78749341ae53c181d613329c9d3790fda1e341148cbb01924e4a9dfcbb919ba0ffc17082d705c62a7c60d8cd9277b089c06393bb81ce18bc39d92bca7734adc08553b78de615a29dac6a502fa149a9b8c62d26e14ece07484cd08de19429d8c59b06094ebe07393aaa75b012c06b53ab88364dcc08553a9a6f24e9e9b4864ea74b1cec2be81bb0dba125c38193850aad4e8e0e785668f271e1c3c953a18e064e7e3c7889ca73b06f437083a4a737079c3c5810aa73306f42ab539783060d729cad2c103cd4e4e9b381e6a7234dcc20d538f82ee06829c6c73d08354e2e0e28566a71318b426553878bd611929afc41b0fce1fac43b886d0c9e1c7c9af8702a70b1f8c44d53838c5a330a9aec6df114218bc147886725961f649ae82bea7034b2c15f537f839e1bcc2b3537d82920792329c783108d193632987190c994dee25f843519994de611493778e86106a9bac7030e3e193a9b9c76b0fd91ed620d82b70f6a1faa9b8c0e909954dbe4368650a6db1b9c2b3536b8c5a113426653698fde21ca9b3c57919994d9606682b6a6c71e1c3bd5361828207da3c0c7810fd94d7e2bb8ccca6bb08241d2535b83761b749acc4f10aa94cde95b810ca66720643b153138c620b02987c10f0f171da43c552ff8e9e1fda96dc6dd0aa94b5e96f8702a5a301940338222a587085442d52bd8216193c95bc76d10e54abe074810ca55b0a341d2529f827a19d41835297801e006c0b552658b7a4a7a455c227266522a6025929685ff103c17f48a788de4c4a452c42f25ad228639d92dc820b089c08248958b0a4cda449c03525fd223e37292b6911b1024987488588064b6a43ec42325a121be2c292bc90a71094932485184664ab2422c42f25851fc601f92ae883b100c20e42bf88120afa14bc237052d128e21384a288ab08bc59f444f884a113a1d0c42508a90d06203834084b308d412c4255846a095212bc23504ad094e11a82528583102416042bd88120af21a1c40706850be620283a0849308cc124423984720be220cc4030831105e2018416882b100c20a4439884610e221ec423087913e621484f888a310942284453884a114a22bc42508ad13d621484f489fb10a427e44f7885213da2abc5850aad132e2c484ca8f2b1fc43ca47ef8fe21fba3f0c7f10fc11f463f887d08f831fc43e047838fe21e0a3b6c7f10ed9085642982148f1b214c3c6481590a62052410c85310411f8e42988448ed7214c3b5478190a61e02006c7e300191e963f187a48ec31f8c3b0475d8fc61d723a8c8510ea11d7e428875e905b2144416486d90de21b240fc86f103d201e43788068f7b21bc3de47b590de1ed2418c88510611f2644287c8906f221441b4805910a201243bc8951125210644a8840901f225440747db912a1f6a3e3c8950f8d1ece44a87b290af228442b475391421d4a41fc8a1107d20ce45088329033228440c47d991421f623e5c8a10f9521964328876909b219442647d790ca1f5a425c87d1095202e43e880a8fab223c3ea4855911a21523a2c88d0e89209644688248e53229c39448a391561ca244fc8a30e51216e454872890b322943944857913e1ca22cac8570b29215642a85948f37216c2ca479990b2165210ac79904291e5e3cb82148f2b1e6c10a47918f2a08523a9c791042900363a9800c8ea31d44006474d8e9a00323a4c74900191d163a2800c873f10141cf43a3880a0e8a1d2c405074915562c285548a4b161c29245298b0e14a2291c5870a45149e2c385268993162426444c78b12131a266c5890999127e213849e8943109c250449d884e127227dc42909f54d2611f9348a66b103499a44478856111a98cc40d26314c862189320a59b10bc96652cf885e4b3a95dc42f25754a162119284a507090494152b9880a4ae2962c42f25894aae21292aa888b10ac222527d885649f29abc04f0891110e029844285ab104416a429d847e0a72150c23f05410a7e11f829e888310ac22044af885e12ba254c42f0951129e21784a68d37090434d4359881e0d621aec40f06b90d7e207835e8a0310c428043c1881a0f021ddc40d07750ee620683b884d308f413442a3847e0a8a923c0b1248d0c061208300860b)) (q (ReplayFast.packedGroup 6 0x2142a66c6b90725532e23785d3299301741d054c7807a05643b98248a98b11ac2e99304a987104420582e6a98314ac98e54bf8a5611f4a5ec5df08c952ee099816889171724223c48b088d52e663c8b2706d23242a5bc11f013552d63349320a9670f7444254b1a96232441e58c86a9630f441ee8d06a95f1d0c9d5c22f275552b627884970ad6482aa01c673280552ae36f8702a953032411381e6a94f172493e54a58d3e1afaa03c0eb280d4a9e04492a70491528e0e786f30ac9024e07680ef0055023e0e081bf0126023c01554a1a6e61072a4fc1b90dbe0e8aa4ec6b306bd526e352817d06814fd61f5828f27e952660bb869f0a491f763e787dca74315f41eb93a0a92f18b43275495831614ea907c69f0d8504ee80092f7241d04de09d81370445121e2439382a92701140b2549182ea05dc67c548f845a0f7439e836f08315236103819aa9171cf436e857127d9522620681c30445521e0e183bea84b020c6405233a4665092a3dc28f28f5521612d82d4a87b05f4a1e5483878e4e76147939ca9031854145547fa88e48c2a3ec05302d151ee1759114a8f30e94a3bc41b0fb61f9aa06d40d087150561f89414a8eb1c6420d547383864c62a38c66b0d2d51be96587e5083951b60dd856f25cd51ae3709440a8d3089c39d946781925002a32c85728394e56113876b0f1a4e52a31d4210215518602180d4a8bf089c0a38083282e068a987d30f03c1514ea2981c90601517602d8258a8b7020c0d05453a566514c18154598c420a8aa2bc147044a0792a2ac6dd0e054a0e18392830cea1592a29c6730ac95146022809aa89f061c1ab544d81ce4cdc450544b85d64ae2a24c2eb0745511e0988300a88b0cfc3e888a2a88710c42178562a8830a3c9719429074950fe14792e2a87b1a9419f543b839a159aa1cc01b02c550de3438151211d4d8e9b181e0a86b1ceca19c227018e4af24c5c98b103950c63ca8822a85f0724111542da6660432695c6df0dba34aaa15d39f03cd50a63ed87b8a84f093444653a183721b7c9d081e6a8371df43c854138362059aa06c5fb27e31d2c3fa53d98e5e1c429d1c04525a200aa9c1c04924c54d9e3be87e9083933762f3846499b306bc0b34cd78b3216a434b4ccd85420a7431193a299874b5c4504cbb8b861a5a0f1c14903c532b63f18556993f106c0f38bb98f1a1fb2597c0e902152a7e2e58696931b4f4421d481181d24af2179c81109d6204466c84e5198618b454f8c9f0e860bcc4c6881928390bce408811d19b22a7c64f874309ca330c31682f30c9e21cc3f7937707be0f1ca068bb8931b2a7c64f822d165e080c66c898d102132360df81c1005532060ba81a0953f0b84408ca9f26ce20442718cbb198632041179412990303a417980cb02161d8c40c82e3193e503c66e871127e21ba438c8c8d078e4fa260dc1c503f5205e3b6881690232a7c179941b19b22a7c4088743193e4f649b38cd910221cec66e8743193e1c6465d8a9f0196042c3b1881927e2330c26f8c80902332ec66c9367153e0bcc065940118364e0c10680e91986137c65682d7193e509c4088ccd165e020c08787670ed21df43f5819b26ee05041e381f903863232666c2f30a8233342b58cd726f70714924902d03f2334e334931c902320440878765101e4dea408c083165e15046698ccd086a12fc408880f106e21a4326864f08de1c8c2935427953e336465d80cb2802306c9c180e91986137c65682d7193e4d9c1798cdd07c2106c8e287ed0fd615c43b5886d19ae043c32681c508e207e422191aea7072a7c66c8cbb0196500460d938308224d9c17992bd284e189c66e82d7193e4fa41e38c8d03864c6437481f904461c3c39b83530f59509e54f8cd91976032ca008c1b281e0b5c64f5425869e0c12a11c223069e0b52a10c7690f2d507e420881aa83b219c3274c81995a0b5c640541b845e08ac64f8b2f28330e2c2104c81953e0bcc173842107160d841bf8b2f1902020c0ba81a1282f4f5c086541583864c32a09c2e3193d50463958710a81f1cf41f093e8a81b4c2c646540b9032132a9c1c0e101f64e0c95e5409892e501e31884caa80719bc39b53ff8c620afa9fcc05124a54f962fd93938e961e7a9b3ca9f177232ec9b384e319864f9411380c901d2042c3b487eb0ec6206417986310996125c66b82e3193e4e3495f8cdca6cf2ee465d936719b22a7c5dc8cbb0192089c9fc82d7193e1d0c1ef93ab04124e4a9fcd40319ba2a7c5dc8cbb0192089c1798c1b01ce042c3b2878727f2327c9ff8c8d280b1ba438853f99836336454f8bb9044e32ec06480e702161d8c96592e3051a1d9c3e7940319ba0bcc2108361279e0e2c1bf9401191a2cbc6408717266a05d49fc540399762a7c5dc80c905e6036c1f58fe8a803039c31792bca7ff06e41e481e6a71b0f8c9c653fda666042a9ecc0e727b14fee073810aa7f30ba419f53f78e620b529fac1b90dbe0e929afc5c924bd0bce17982e526bd4fce39e93eca6bf4d7c54f53ed88361c0c9dfc8770fcd4d7e9af8c9f045e0bcc9df84e31976330c07493ed0e321cf466e80cb02161d8c40c93f18996125424b8cd727df1b9c9c553ed87864d7c64f82f31976138c66193eb81d24fa611780cb27554f9e0b0815f00554f9616d8c1aa7bf0a3c1d2535f85c60bca4c5c8370a4d) (q (ReplayFast.packedGroup 6 0x37de02094f1050a38f419882490f461dd43fc843b08d2036c0e9928102ba3a740c781971bee010c04d927b8032036271ec04124f638f412487a30eea056c0e980daa9d7010ca7f4ec180263aa601080d69c7b10342078325060619ac7544e058042004c06c4de7aa9e379c08e8e069bcf0e8471e80ff0802010424d94f1064a09243d187a10eea1d6c43280851bce3b047028513023237da702c3a1008203fc19282490f461d6c04287751c0949ee09095389c0b0c94020811929e210342078df71c0a04a4335815b0612074caaa4ec1a9e2147408c8df70252197c75dc1590d12103c205836d06ea33926f3c3a1008203fc19282490f461d6c0428e27050e379a71ec4010082553c24d94f1023a37847108e07014a37d66f18e2e814b0cc40524de3881a103ca704401aa9e126ca7882e91d82378c75d8e3d007a5544a7595531bea0296124865f0a2a04a421483a1046a10043ce87a30f4220943ba886509f213ec94081590d121a2c34f81770dba15d40dd82250e721b1493d888900b61f8c10a8745014a155a6fac0ff007a38646fa83a0aaa70ba47434df584921e8c3ad8085023237d2042c05b032e0212aa8c3311d0d553e206840f288d0a56128829510a954fea7c887a9d9b103420895249c830e84126828a9c77196c30a4e1f80b6022224dc40d081e511c24d486f8e7e5002329c6bd0d11126e76294f1081a103c24d8e451c0e194c288886e9bd70e842f7824d00f20a2a329c04108460e842ea840f0816194c6f5805b08e2224c3f987fb0fea49543ae87a50e9609640448851260a0d9c0c786b9072638ea329c40d081e194c437d4e11ca9194ea788e4500820e842ea840d081e197c437953f0602006c329843b0fea1d2caa785f88ca7010c234811b0ca521be021804110a21e8c3d087f910ca10ec344846908d61af47208e3b023601ac329c1b30135126e762804108460e842ea94f1046a1034207955310a21e743d187a10eea1fe443295510a3a4a14449843b08d211ac70f849b1bee3b34021811b00d6026c0c781b302b23a7409086bd06121974344449b904a04a432f928102b2215427c84fb0d121a2c112817709361b742b9886f0d7a194c0d04e1f904a0e8411a8e211bce386c094865f00d6215427c84fb0a42126c23084cf1c3d554602088510f461fe43ba842329e2103420795511c4238bc09485130cd6224c21d81590612379c234818f2aaf004c00d94b6aaa3010442894f1081a103caa894e11dd555463d18775081a103c094851302b6074caa883092aab004c010811d01ad554e206840f06620c0caa8c66b1dfd553e323841108160464173554d823a530aaa5c7a510a155262379392aa8f021c43085f8aa43383ca908e1eaa8b174c2fc554380d254aaaa0c669262954fe19383311c7539c612493d108710e867388273074154f666f836d1a7954ee3688614aa7304a4206840f29e20c243358eeaaa6f0c9c1245535806a10ec9698086874339c413583a0aa6700d43fd87f50eba1d2c044836d260954a6a948efeaa33103420784112a030a7ca80829c9cc71d6c9c943a1aa320e8472dce630b7616e472d4e639d82170473143a1aa320e8473855318f9e1e4240fc81f107154be206840f02620c22a96c11b2a5701140d79505891e026aa66c177241e49de93b819ca98b0104a628248a72701740444ec98d7a0bca75bc03d032e4a9a74bc5a90d253a0e0c794cc90a7003c00d816887430e844298e691d920c6c193826f1d05214e1d0950510a63adc7608e5b0ba609c46fa846f006609243cf874b0bf61af41378e968bef4e4c2fb4853874254147698ef91cd201044298e0104ea3a9412486bd298b1e7c3a594c490a701042358853087654a628b8ef0931b2634124552780ba065c0444ec9881a103c20883030602168c00d82689d0f10342078ec929c23a1a1d0c3a11df1549605682a487430e841388e008743541477f8ed31cd23b14429846f074221f2429c0330ba611bc02e841108161fec3fa875d0e96021c2fc80ff0c8e0b9a1d0c0330ba611bc02e84250742224c3f987fb0fea1d1c3ae874b10a6022404385f90bf608ac07480cb0e7e548e31692bc8743174c237805d2a461d1c1d085211de214642858e5119a63b9aa91c0330ba611bc02e840f08161d5c3ce885d011221442fd818f06e61ae41c98ea4aa431034208951f8c4602e4152551989065462a8ed50709f1546e019831b10a1546673894f70822103c2cb82692a2f003c931551596ee543ea878cfaaa271d143ce8248aa231684255550f86d20db46a553e58b764f94428550d8ffe1d22a85ca4d06d62942a67c1270632533aa84c79d0f461d143ba80c302b5541e41687a2aa0b103c20885eb00ea09a2a81c03d064a065ca6755018b42006413454ff813653f600c80d6a9f7047417354f98f4a0922227c5d3089d53de2418440a9eb01ac23244a1814e186425053578b924d5a244c48929e7171422054f1881a103ca77c13d0cea0c22242c053090953b66b3836d19cd53ae208840b29d3196c17354e7881a1044a6954e584fa1b5a9a3c159268e1a22a71d2f30b961c2aa70c66b0605535e206821b0816535aa6fc40d08160fd2a6ec0510495536e207840b036253663698392a9af07dc1fa54d5975e2eb41e58bbaa9a702b414e54d18bea0bcaa67c1590ee6) (ReplayFast.packedGroup 6 0x220c0d0852708de1b12724c6f3039e0efa4bdc73d0dba4fb243dc075270d21e61c2835c905b4fc42fc47c5826e4c523b8c06304ad1dbe3ed83a28eab0aa47a346bb8d760c6c18e8f148d773c5c1988f2a8a9f177c23144f9860e12662d482a2887f0e9c9844341883e0fda11cc6e70ac1075e2a88da680bf188c2564049809e012402a80530b9210fc2e2805f03ae14542879226846706b41114211838a15a20ebd0950a1a42320acc2c30541017e01680130022003c3b7805f1e4e05647d241d58baa016c12b41598b3616642da859708524254812865f0466056483d846f00ba35bc0ea87570196021a0eac5d30e8e21540618499098212ac840415988ca14840ea81592095075632f812b2a3a546a0acc2ad0552419481c807d874e0c1a02fc599005a004c008800f1d16017c79b833100fa552c417407d8cbe04a427d854f095a3dfc2a88f8880bf197c094859b0b3216d42cb8e9f00fa39242da859700bd030e2e9846f00ba114a02fc65f025210a47358e67215a0c7406182f7047213e443c868b0d121ce436f86b90d761dc44178777250205640ec81d703aa076c0c88703112e226c3e782150422017c35e834089f31dd494081db21cd030e32f87c50f8620b443a86890d721dc203ec5970b6a3b7c32f81290b36166403e8329060a030c401882f09f213ec290854f08ca12b486c85d308de01742298d6f092e4372061c3370eaa3b3c84c8345217501f60948429018621e443d877500f9030e2cb85b51dbe197c09484290d121ae43b8882f0eee01f694081591fee01f4659897b018600327fbc0cd1add1dc632f812909f21484232854d031e05643b887592a92436277bc46f1add3b7e32f81291c930cc47244e9f8cbe04a474f8ecd1dbe3926124879d0f461e84412877510ca392276fcecd1dbe197c094882f09f214842328fb308de329a76fcecd02521ddc3aa8159032e3eb41828337068a3ea4767c5d528b93b361988fb89d3f3a7c18e83311f553a7e32f8129194e11bc74f84f909f614842a78465095a3fdc2a88ffa9d3f20bc3d288511f713a2e74590109d3b174c23785fa9d1704a42cd85b5005a004c21490ef1f2208cca8191a31d3a45b4745832b060a0c1c8e68337068a0e9c888913f0baa016c04f82590f531ea43a44e8ba1de08cc7c88e8b04913a76094802d063209243d1877502b6076c9134e8b8f461dd40ac8ca7196601f4a84476fa12248a42cc85b50b2e00b48758f8d201e0cc4745865f025200b4008800f09f213ec290854f08ca12b4902921300ba02843b74e8ba9f220ba3b7c3310466197c09484290e8a00343b78875105e39260ac868909f2063c7244e75905e39563bb81589c93148435c854c9c4b1ad4a4a4e218b32165c26784631c3700642554e0f87e24c2a6f5c03900663c2a051ce1301460c346f5424fa5fe10f2051ce250b8201041d080a32a42093c710866929b6530470a8e1b06721764031824904b2381e3d4879e849f142c095824e81473894397821b092a159ca5a8e210a16028a6f5d4db1c290bd62e0804104910a5674b86c2813b027476242518b7e198412482f70f861e7204ec2511cd2029414a8e071bd602947098e491c1e049c18c85c10082108c206840f082231f46458c1705ea09243ce87a50139392609383191bd6093a722c7530fc9093e1d0840d081e104463e8c8b049e305a6f5c5191c490a5614a8e8b052a37ac72485190a2e142c7268e551bf23912724c2951bd63924289851d1dee3bb476f8df98b8619a436886969bd739442e08041081e102c18c81270a321474124879d0f4649543ba94df03a6054c77b818f29b20e842ea8e9f1bd60ce46fc8259008601640318ecf023211fc04d4e358452327a6f7c11d01b50a56a7385c10082108c14a8e751c6a0c640938e9d299e09240c787a30eea1fe40ad843b1126074c234849b1bdd3a76a738e751cfa3a7473b94e7050a39f274ec1270632170402082490f461dd41438159032e37ba127c293049d39e62e0804127a5093e2e08041084608d41279512852b394474985c100820c641248423052938de19c8ea4872f04ac1cb4295852a1e721cbc66309f509461288eb0852b0e8411a840d081e104463e8c8b182e0bd414a4251872e38aa04ec3a1046a10342088251049e1e6c3a28617013a0a921cbce69014a0e5c15394e71cf10e5e2068ecd29e238dc1898c8b072e3a72a78c40d08160cac64583c7192d3b367668e8a9dc711c40444e8b9c6e14647454ecd87421034207840b06260a9c74e85130a3a3b3463ac33918e93b3677f8ea51dce39fc33486d31dc63b32775c6d30d2d3b8e2cc86969d771b4c34a4e9da9ce38d274bc7ef11153a1e35c85fa9c7b1d04361888b0fde10726fec7410839028e2a88cc880bf08d4051805f001931d663a83c718ed37de2cc8e969beb1d543fd449b823653aa052c0a5093639a26f3c7450edd379626784ec9bc31cbc385449b881a103c18083030803004c2cd9252814b0ba405285c10b7e3a1a052c49b2a9e10046f38de51bea1004aa7849b1bce379470394f11c42144c0948de100820cc432f8249014a1e8c3d0877510ca3aea6f2d4f11ca237dc7718e3d0662144c0948de50082092405287a30eea1fe40ac815b0876063c0cb81d308d253ac6fe4e3d9bc63bf26fbd4f11bee144c28e8de31dd5)))) (q (q (ReplayFast.packedGroup 6 0x1b5a70cce19215259bc8764f3980ba532caad80868d771aec79c56718dfe1c74361566f863a0cc4855566d87de0c1ab35c8010ee159a60c781472b0d262e4c584ccaccf15ac24b91daaccb13c429253c783764f1ab31c7172bc559861ba83691a05597e3c381a2ab971cfcae5565d886a15e47f7558f80420704ac7565b842e0d7ab2cc1752b3d1d263ac8748acaf0ba4acf56558ace15840e49314a6c7051c9b156538f0223f2b28c69f0a4d220643b8880a1533864811507da0fa42a29b1c22526c60672b27c20d0999593644293bf28a9592e1f28bd8a19311c423790c8ac93174c9f25647808210f2b22c05d2bb65512b21c85f03194e9665193a519515906350836d0d8958fe2bb8706a837506c0ce563d8272088a91ed23d1fc158ee2ec8456ac73051c7d24e078ee2381c124563783160d72b1ac01b013558ce89e912f08d644cab18d00f1fe611ac7ff562f806600e4789562da01e3c4c2378ffeac5711b489856299f1a47b42369204ac4f0fc438847718bb21dc2b12d213201e12cc8f643a982720ea2afac6d52be93d4e0dd942b28a91aee12186bb1e520c647a941ebac02159a0f4c151034707a40ff81ea833f068c100819eac47081c0f2562186363f4ab0fc7cf2b3d58765b08d3306ea35dab0dcd3b19de0da45b34a4dac3658745258367149958761b68373151d586e55482f306ca2982b0cd61905e631fc1b68b2cac3358641b983671679586668183651725585e5ad83731acd58568758f3708e24342b09d1a11ec211c48c253c5845a4f1286dc31d202542a686d901d063a42a2955c0ab255558468688fb909664372b07c0670a7558360e783c0ac17437486884b121cd4b4e969808ca4f31a8493c9424ac13016cae856078baa0754b02c7a70bf13ce635d8f38ac0715142a38392aa97106474b86c49f1f1a04aa54f7d9efa3e3c2358f76ac03073c0e283fcabff01cc299846487530ea418355fd8efa1f3c441959f033a0c74361516ba0de45ac84951f5889a125c8fa55fb829a2aeaafcc7390d021b0aafbc6a102ea4b0aafac6d30b9d53f600794fcabd742ccaf58f2cabe743ac86c846b21a14aae0f880d49d53012c75448018f56200495555f18a82117aae0c0112b8157be79c846d21b557b602e9534abd711b485a55e980623cbaaf3c3ad0545579623790d8abc7113429355e1833a081c0f055df90be058aaeed36f110d475e237847123ad576e43080869d5307cc7548162abb304dc28455d784b60d72aeac25b10f1574e35086c4aba300d404395cfa5a621f2ae6c1c30779572e32486c52b93220c43555c78ff25472168c2d10c8957162598fe8ab8702b406c4de79bce056aae0c019013556fe8f8921509664042adec3bf290e072c06e55bb806a11c4adcc05b03aa56deab28086ab6b134496255b380d6118a416c82d087156c605a82a0a4cb108c9324cad8e7a32b217fc5af05fd194e2db86528147029405145838a16160a128c31b04a153162dc94c49d6f0c9475b523380e248caad7c73b0e0d50961159424a6bb0f549ae53af845e4ebaa1bc57b286d229620888a4ab1b04e4ac6556f807a55baa7fc03b29fd55de2dc9576a53b103494e53ed80764fb2a04c0eb28114f260de93c8ab5b08bc9fd535b8ade4d6aad4c5c12b5156460c49590ab570f7c9bc4879830621e26f5c0411bd5527e1eb949ea71b08a49c648938846224aad4c0410871569e1fb83ff03860f02a8ec5b92a39569642f816aab4701140d78168ab43176c2ee8736ab3f1a8419f559d864a0ca479c559b8b4a167430a559980e61182acbc21703ed56562f18462ab2701bc111559184c20d72ac7c16903ed45ae28b851d2115457e2ea8256a0fb457c18d831920f9457e821833122bd386670c916b0662412270cc31b0632424a051c0a31c31563610d958ba8060c1aac4c0f1044523f6116819c91f708f421685eb258d212e47d88fd0b6520a6114822f045a291a2c1c4b10aa20e5c2c1884b1051561e585814d18015616ac29587192e051c5aa558782a20524592558596022ebc0a68bd6ab0713c42b7908286670bac19953b38c5a03a43f687eb0ed6208443693b30219560631d85b2aaff1cec327557d81d218b4266557b815a0a8aabcc72d0e1532b62b886dd28aa522c44d81ff195955de235934eaaeb04a4a6355738cd61a4aab8c83310fd55be1928248aadb0e9c1fe4eeb8b963baaa93c0312a4d55ae02a9260aad307cc9d64e9f807a3a7aab3c1f302cd559692a8756aac704c4ab0c04b02d12636020898caabf016c2fd87a704ad557605682a0aab71d7440141d78a1612c40eb52a78066016c95353b182624ec49fc5559860a0f02aa9c36f2aa306743c08418a7e34fc4982554b8d0a3752a9cc65f0d1154ce0108162aa430b9c13782d4aa3b11c443e551b88e254caa10d421021950c6a1884ca872f15441cb551382620c1a023c5cb008e494aa84c88310b1540e03185d908a553fe259843ca9f3107c1ff4e559caa1feaa78c13129bf19ac18354d98b964bcaa67c3a707ed53061d383f4a92b537438553ed896e10f29eac13102d14f4e3358698a70f03ac9ff4ff78e86105a7bfd36f0fd53cae09892fa9dbf04cc2814e9f86620922408c22b10213a2e0358460993f15f406482270e760f8c9ea8c9e9ccf1a7c0bb874106ea10743f4877d106e) (q (ReplayFast.packedGroup 6 0x58de35a9636ab6b186cada547387e251caa18c5892861508e20894229fb33f7c7ec846b1fad583e035960eab2b1354aca5785945a28d42788a22aecf43acbb3900eaf0702d41d9813903a15e060d08781082939c62e080411ce15dfe28a8fecaefb350c1ef8beea127487c2899092aef7076c0ad800b019d5de600a8448aeef08a49b4d3692e890b462f282d0aeeb0ab47e552a98b7611bc02e92a8aee742ec7f082a922455dc62f184d50c895dbe9b493769e233c1c2388fd69e1b3c342358f10a40f11c423692069ccf08b47335369a6d25cea7c2c5170a163e12810d0df20421454874576da49606d2876c5bd21d9414e828905b0a22414abb5c5b921d55da62dd85c123d9466ebb4851d0a26466abb4d1870a2a45fa794d7691e3a3c842888f28aed35da428e85131f095da67bb85151ee11a2e32f868a96730dac59c5767855244f23aacf130eaa3cdabb2c05b255300cc954824889b7136c06f5763a1a244bc15391aea5a721f401a92d28ceb017402d910a827b19d409e5761807a3c725e3cbc717a20f4c683575f8fb2520abaec7431efe4de2badc48d05152f1e1ef83c7178d338e1b68ce2ae7305245b9527786da49dab8ed71d2e715d667f49757a24e0aa4862575587a63422ba9c7352ea304dc281571d86ea5c72ba7c01500460372ba6c28f270d5d2e2fa8650ae9308b41148b02ae8f420c288906cac131704b0457458e861072ba1c36b06ea2cdaba0c3df08293ff62368ffcae7f08f411d828a83c708940f153e58baa4f92b9ed36926ed5cee3a1864ead0f1b7c0dc96870e055ce65e1836916155cde5cb83691a095cd626c80fcae67085c10e80bb2495567e30d84d1094d1dbe3b7959eae0b1cd430e82a52e0a02c411152f7ab3e400610383a28277400409d92f7096e4772b98cac307d22a4ab97c06304b14df62bd937cae5b1a7c961476f8ede1f32b95c3cf07a22f729cfc3e9273d37462be85730af23742b94d3072d7e1a5a74bce97241d5c9e116822514d55c96650836719d55c2e8279141063242c29a5c7352e164d2c134571fae3e2d3a09ec13d0a0d5c8e7b1846d230d58eeb1d972315820dcc528572386de0dc4530563b85e62a4c1ba8a4aaa17018cb1d4aa98086026a551caa92a160dd41b68aa295532b04530836915515c86b9083dd07c6299ab90ca7707b62a82af0c225028e5782aa5c2292a952ee61038bb8aa970f6caa5571f86e63242b8ecb0106d62bfab8dc18b0a995c1605a9704ae33169c2d68644ae2f1d0420c571582660592b89c6970e155c462599070ae1f409418e90acacd319ac1825587acd2561ab86c31b2095552e3a0954a81df03bc03b5661967a0dac5ad54edacc253b2b85c0712ddd5c2669d8d9506ea2d9ab83c3e91ad55c1630e82a4ae071714b56570180420c1ab0bd61719395bfe2f1845ead7f165cb5f56fd803a00640078261249a01dab34d66902a22e12b7dc3751afd0bfeac882fe979f0f141ed83dd179d55460bb9550adf30dd41b88b26adef0dc467856f58e821d0c6ca56f38e6a1cb4ad096ad2d7f16643224bb984520f6cb5f8bb903c15bc61ed83dd18195bbe39a872d2dad5bb630d84aaadd747ac912846b24055ba68ff846d23cd5b9e05580a904455b9602780d4adc71cd4b66969325255b86007801101f95b7e0378462ac9f1a7c226964f0a4d5b7630e82a0adb70baca1e56d9816a088ab6bd31f04d15b560f680dcada7003c00c80dcada3012ca9980dcad870db4b6156bb86ea5aeab67c01908c54e7e36e857503764e7a607c36d181d5b3630e829eac470f7c0a485792c455b2e41d87ecad930f7c0a4856f2c455b1e0bb869f2d8b0dccb525679819a59e2b61c7392d852f060a3814d17815b0e11281490cfe49da93ac04d24e957f60ba86a12bf920161ed946c8a47020c2268177278220743be8805106e066c23985130a455b0600e8462ad7f08a41ed8418ad7b08a41f188851d2e5aaa983c5a30b52191214ac22d0e8252cc2bb83dd052a1f9c38e8877260d227e2c493c90dc2227ab11c2252c461062b5dc149045a0f8c2bd88852c471fa43f6877d0f1a588a9cfc1e5273e4c1a93bc1750d4249dab5cc36f05e556c61dd95b10779587eb0f8790ad675acc1af429586ea523c3408294ad1315ecb4456b78e7e1a04aee86c0ad6b06e41e792e6ad67085c1e056b1847a09041ac56af8c3a5572b11d6230339227e420889ead5b176c30a55818c7e5602b55c7390cfe1b0aae2d1bb2b8a46bab54c017004a0372b53c36f2aa308b4aa856a5829a1a1493b56a384b60e1cb1b5551828e0f6caa856a180960592b4fc82126d5435e86b846d219d5a763348696ad37003c1345699838a07dab4bc67f0e015a5607e8222ad2702c41505691a62a15a2b47cd991b161a14657568d9b7e1a1465e541fa792507ca044b99829a05245cc498b81d605f44c5568b8cfe1a0459556898e025a1e9cf81e4ad075a0c63396858d0e0bcab41c6810cfe305a17cc6df05f159c644188772ce15a062bb86870e0d59c6340967093171134352898aac7f1ce433f963eacff15dc21a84beacfb1c7437e5277a4ee1b0ab3dc3a7053d59e61f287390d0215f40d1939f0e0d59de010801b01f959d60c5835eace7386483e846f0d7559be0be8524aab759bcaad8bb6acdf051c0a48ccaaab705345ff50a98706) (ReplayFast.packedGroup 6 0x61361708a5905c62e0ca0e8b070e7e031c113940105ae2c6ac25c73b295561262cb85a30d31507616b941ca5ef0f4497b565785c62e0aa0ecb6f163650745c382e105c629645c180cb0e764d7496e9401168e21ac433820103860fb43e792cb25c61084146836106fe0e341dc8b3b2cae2e12a0ed41d05c22962a0ec2e328395fc60e293ef03f260140fd541d87e610845c1941d071a2e12a0ec73f05ae2c6c31797f125c64b2ca0e57f1851a0a3ca0a8b46adb30a749eec0b12db1466e11393dc9f333e642898fd6a0a7466c829568dafe25a14b465847827a389247ac8f511e600aac22c2712c6d610ec2196b916ed610e1b88375165161062789498b07f067c9b3c22d26cd60f636b854cb077403c35e9010b0732d4467083651925382e303860f0b65028e0518e0aac87590c11158379f720a9c7e558358b4e167c30a4d2387c20f1c691515b8486429c8ad831920e560ce2dc85bd245143b62dc90ecb06316842534cad892e32b2c17c5a10b321852be6c23f2f9960b6356835ab05732340fa57d5a25e43441548ff28f531ea412b498b82322aa23e1c63113150bde2ea83390bf6217492a87c304b2002417b553f846e027c3a245cd80aa1732345c5bf2a7e1a2ab38c73d2faa4e9a442c73d06e222143f496710fcd13ee09485150cbe13ea8b3d167209a144482351678a3a144c8b352f786ce0bac35086df25ee21fcafc476f86ce0bac3b752f78f961f6497b58298dfe609e38f864ab04b07140fc58238ada2252c10c0830335558ea3981c32616558c0fc531981ce518a420c3ef263115562aa88411069607e20886410e6d5ab62ef845e839b0734b565815b02a1bfaa15d42b0e01607623b980eb0370e0c21044a5b01a16cc2528566ad7b0dacb5e58198b0e2fc2c0bc38f0841605644e87ef0835604e2ef94f4b0230b84537580f8b921102b56c1c9005549e61b69278a76f073c9db46578cae5ab2c06c6eb0dde16caa99c0112a65602e17280da8c33013406a40a78b12161405386190945602623f9807808a06bc04d528ba516128ac02c0af00960362c01c3312f0d127e2c48585093d60062c285870cbe13d2bffc01b2629113e2c48587089d127e050849ea5ff4bfcbfd57fd83b61602bfdc5850b0e04a427b57f9893e1ff442457b7826600aab0fc05d08a1546e0178086a8bb175402d87f32a364954a2e412581d65eda091c1250246049cb0f562b8d1a1a3cac0512d881e1ab439b405f8172017a79ac0751e6944ae35586d6a1af005401180d8a19348bc13450a7a14e0cc418d90409fa311c4b154f41a25644b42378f409f6b3ed418d8fd09e633cc486490d69e6b17ac2314f319e6a3cbc2358f30a8b30ebca2c50a7a0360c74853568fad1e5fdeb428ca70d023622bfad08d20e212c484056858cfe5a12336c6710cda1cda865c50d21955fce28890deafe336b465986811b555fbe33386650e6d3a5e11787411d2e1072bf6c22707d6031c0f357eb8b961a62bf4c6e907815f9e36e856d0df95f9611797e387c2106abf0c22f078e106a989c0eb26255f7e39186c4a53705240ce929b0a495f763c387e708295f6e35486a70b655f6620e820d0fd21df43c057d7845e0da49b39424afab1c7c37f54a1845e5282be9c69f0d890e261c49396a943528408642ed85da0cfab28c1770d3e1d0420e87e90efa20dc44188fd29321454361545b82ee59423c0c22b28b518363c097448c0b181430652c1a5820782306c60d258d436e3918650a1373e4c18e8faa89ff436c84d408d83ee02f404e408b89fe15a2000c08d0002022a2e2c5c524bd5f4622f96ff2f9f179c39b55a1ab4218528b5c5990b5245aabded4b12f795c8e316862f1889463eb91918e8b9b173492f5713a4921b9c669870aa43f142c28b921ea67705840af8411220a088c0e093e6a2d71b94b895093a1264cec8b557cd847a0b52be5d30905a95f260fb81c307ed18261378608af8f08bcbb753f7a7ee0d7abe2c06f08c15f0e317974aaf830f441ee8d0caf7f08bc20d55dd8bea18bcaee94a4af7b34fc1e28d1aaf7708bc3a193b308355ee631782c10f6e5d2e39f974aaf6f18c4a03860b0581486e2b684f124355e96316873f0bea19444358871106e5e92bdac8830ecd5ecea50810aaf2717d4bc9488191021bfabd8c1830369054e01e82490ee6054abd7d07523ee14648e857ad850e0a140da57aba3ce143c8f05481847a5202bd4d3f9051552062d3859f04765202bd3c5c30c2a168c65d57a59042593abd1c6690a015e862d18614a48b49141ec83c7191549169228c96af3f17d43625093a12647bab60c5a72d815e76bcd8c9107c232babcdc3d907ce34fabccc62d2edd4e469c8810eaf2f18b49d3579581d252babc9d5c90ca15e4611383eb018e3d4abc7c05324c55e3630f84a68edf08040ff876ea0031fa43f287cf0fb2400419f460984e206d2300c6090c024b1aa3cc3c7051e1d0c317978d057e080c1049478af1b1ee496587db0fca0e940ff9376aaeb4e1ca03860b90421efa301c6030c164b1a9d3c743274e105a0aec5c10a2655d20abc15d0006055abc5c5190a26400aa9dc5db2a755e26268925c98170f2c60555c9ab921afa042c031010948ce09a923285a31874168576b8b825daab93c22b2e4d5a8e35696a2acb30db4b2c53c18c624f02bc3c03310a1))) (q (ReplayFast.packedGroup 6 0x10c45228577243247a4288922693a328942d7859d13d6566cc578691148a476c51b989f126615ec014842b002e10b421896eb316605940d792ef314611c423689d0a3b727ac51298a723b62862c57c9c9146e629c50c89c9146e27ac51291db94123e1e215842f0ad6125c21a91da9ef33dcc7bc846b1f0d629eacd89eb144a007c215801708621394504856b086a629c04d8541315e28bac76c997010622fac75d25305154e26074938881e310b421780f0928710142048942b1d34a8409d58db935a020c461503b8e7e5772819c42d08621a7cc6d5013a02640cc18d903aa2770fb4c65511ba2360c6c89d58e789c62622c72c41f2eb1638e04b81b4b1c3093498941078ec6041a515c5870b0a28aab54c42b085e5aa409d533f87ae4cfac6fc42d086226747128a10a37f10b421891beb1bb11bc23891d0b17710b4218817702ea62eac6dc6a13175636607493aa81e303c426e58d78e7a5282c49c0e13125635622693c0b1a71d0c32858c181d2039cc605389892e4e22c68c62f142d449685e912505523f8a71ac4030812231c49d4397818e38d2127c0410b8212c41278396b19f1ab41ac58cd918e254ac65c1c3077163264fe844d13e913f62c3858509f9631ea2e951cb18b07cc06a58c38c5e18b4c60c94b316a27d2ae7d5cf01115cbe2ec972eb17f1b5c395870cb17b032c08458bb9352389451858b985c62712c4cc2e1138b271408e9899138962de30886d6898b1314a0d52e787ca4b9a463c2d9118d2716215842f027627128ffd03f22a547e60ba84070f26515a7a9c991130a1cec1f58f52a3ab38944cd51bf917e389446a4fb590da5d2a4e8c42b085a10c48ff91d50a1647e24e7c3f30841231e16b88c6939b3ed480649c9885e10c411c48b3924e22cc48d48c785b6231a48cc1510d0e5a22477d1bf2386142c8d648c7b16a13b44e298b51392273c31688c713a223bc48c88710c9d2466074876b1042042c9c480c9092e273448c48ef8456151c47749cdb13e27324e8c73f0a8a2742c5ac643085a10bc07d84dcb16710ac218907723be14548365077885a10c4c58846b23ee144c83b58b1a42e144c84557af885a10bc31b84dc91cb439c153913891672394234801f0856005c459809b2f5d248ec4d8029003e10ac00b84eb236622cc273891b124624a42a0809b11ca0594bd7c0831e42473c7b985131e45473e287850b1e39248e273891b09d600942158017085a10bc271891f01ae248c21a844d1fd6474c25a91ce9e4310ac2188f211f0214647b851b389d6009400b80d92365599e21584312f5e10d4c569667142628442b598af89e2477ab33c435085610bc2269667145562b6215842d0862474c8e8850f20d15ebe215842d086228044fa89fd09e21134bd758ab8da232eac54c54102d1627e0e29442a367139c27184eb003e10ac217924103fa306c985952b313e04ec8d958a7886a628ac52c5770ad628eac51c42b085a479c7b998a188de474a8d9ca01141a275c4d8856d07aa10ac21691ab236611b47b4589f885610b421784310276504450089f513ae14ec4fe84f1089a47eac4dd89b085610bc09d89f8b13b4f349c3589b823a6266012801701b1624e216842f01ce03a4c495897885a10c40ba81773129490e07d9242b12b267c7128a1cb127283c9218952b123537c94f813902d919c63388500b11f4f6cbc781f6aae31a7c1ba94992ae21b0a857d065218a0cc48e64317862e0cb48a94317a15e409c18b9014a15f0c5419790aeb11b1cdc2ac986eb11758041d892eab113060c1c0835d310b179c35a94f4a9570e04997515b870258da1e5c3cb29553b6e2598edaa14f179c35594f49a5f429c8ad4c0badce5a52584d55b161205445964bcd98162f341f18d2e98170f2460550aba15662141b4836519395dae3348506aed35da4bb590d0b10f1a3434785b2b10b2cb41b18b5a984f0d946135883882203cc05b8222a15731fc59e836f19cd408e81183152155620601f843881db03c407684aab0ff00ecc3ec5b90baa20b25aad41d16a926362e0898c8093498c0248440903f1a7c0bb862d01d2132c40f85248c974b7c32542f78cc20c4417b56758d6a59d29f8c47127e254728add15b21a561ee1e882eb28961f74a1e587980320044a5b587790c217eac3ac0c324e60752c39c4cf1e6961c605c8623054161be3368506b0db02cc26984a8b0d7166471d58698b46166c30a58678b8638ea710ce21099e497c00780112a22118a731ce630f4561963a380c2a07f0c6c1968331207d454ec3283190656454ac32d067062641321c4c6ad07114e4611783df018e4e42c31d37302115e7e34f979eaa6305d4a989658a8cf089ca33586187d21a04383585f87924de2c2ec36926d1079e0dc83d703cd3d4e2ba8f52b0b716642d48698ae570da464054d5815e4a825e7d4d5179e5cac5e24c8f991e0f1c65058598a2e4fb2c2bd40306115ad62bc96b4b0ab033471a585383161ad412d835ea68f197c0949346b0a32e5c2be8b0ab09f217c0b4816b26a306a49a857b7a9da2e4a087c0452f6d04260848203021d436e39f87e90fd6220c43690db0d89595e20381750f2950b611780e9285a55f2a0ed41d2cad613638e83a2a83b0b5c58d82e114b2507458380c7309a2e14113838d0842466c9fd8b470ed60fbc43888a1170d) (q (ReplayFast.packedGroup 6 0x243c4c28981044a06ec9ad88470f1e10841e1937c913f16bc1b084c50b3a1a64014818f002e0594463801f08561694218830504d240ac44f83650672243c8b381492081227e2d78029060a0d84262859d0d32063c00b81651352244c4b38687029241341869253204d131626289c48e1f1a142a9c3711d2d14ee1c084c587de1082261c0352b9d08461f782e681e33e1c014801f004a005c2a9854111ea154c078853d098903c621684310aa638942618f870422237c2ce89b113f2254c4cd86e90e1e161420386a102ea0db448f8225029215bc0dd819d28361de43bd87cb0f0e0cfc0f282e907860ef410b853b0e6203c44fa80eb1296231c3a096c8898b3e1c4eb85530a82007c00b809b098a130c7c382110052167421589b113f22334387808302ca227c8e781491e45227e014801702ca22ca262c5530a8210b42188e2509863e1c10888df0052007c2ce8025002e26c44fc8953133623d4203817506da1c3c48f84c50ade227c8ed95088e1f1ba41f8870f28e513164a98585003e005c7c38029004a23d44fc842d085e10c448f8165037608940a4907f098a41d22a9cf8711be10ac2188553129e27e44fa89fd316a138c26f894b140a566c4eb873f0bea57748f08517242d154e2a9894f9f0e27e491b89528aa7130c7c38211004a005c2a989b113ae13a444f891f01b2383a44fcf8713f2254c2b781d30052007c01280170862151c47a81650292420a2a9cf870aa611344fe45538982130c4e48a2b1f0e237c216842f086247cc76591f713f2254c2b78553295a46ca261cf87141a254cc4d88df0cfe1ce44a785890b5e16743488f87085a10c42b686dd2fce227c4ac8ef51122130c509885692b310b490149539f0e0844217843113624edc500494f929e11a4c4d85af0b3a1a447c3821111be10ac216842f086226c450689f5276e19fc2718a012b3615b4b75494f9f0e27d426f89d69247100c20498cc921310bc218920a913f10bc908485b8d420dac361470fa8e21c3a421c42d086226d471289948fdf46ac28891bc8e0306ec2b983df30a908463f7821110861c044f588df0e72249cc4f8a1f0ae21b7c42d9399107e22441ea945490b7249cc4f8a1f0b0a1b7c2028497141e62d42718953144618bca3248438fde08442bb88df0cfe16bc2ce89590d22489a3f7c8df042216bc2ce89590d2210b42188843313e27e4500867f0fde389490d89fc90871c0448f47ef91be08444cd92f712ed1f864e898d1129d0b7e4c4862d12f108464ac8a0d12b210b421882111c4a28c4380893711be28a416f87e1147622542788843106e52643f789088fc32564380989f126d0b7ec4f98a484231c044ac89371452627c50698a512b21c0449b989f1476237c2028a29042226a43f08a1b141a0b7c1e1903310b6248c520485b880a1cfc44f47e18b0a40ccc5a84e312c6290451b873f1146216c3c1883b141228c42a0890909be1394c5d836d13e21e0447142df92b21c0449b989f12b226a438089371452237c51d82df0ad6283216fca3b05be1cfc3a08a41118e138c4b18a0d283e286a16fc2df12c61f8451bc6310c5e286c2718a408fc306f42c282112066101445187e127bd0b7e8198405316a231c50d836b146e1f9420c822f11c60b7c520889f141928de41f93c91419084621784310db21b841088a3a913b0f2420d47ef945228ec2a08547146e27c2380c9590e021b7c89b8a0c8e03256438087ef0afa15e451447ef941a15ec4fc470192b2237c89b8a0d13f21ce41eb867f0e02224444e87d90fde4e3446393f5129528668dd91af096247124acc9c912b11d263a4808892b3101446f89590b0a1b847c391df295a49e43708585080a237c4fc856f2c9e139c5028a190fc6225429e89fcac9f27e42b7842d0862275ca84854113fa13c422691f6aa13275c46689f903a600a400f8025002e026c47a81650292020c79154ad8052007c0128017085a10c427584e9140a275c39f98c3143217d441d88212c9e27f47128541133623d435095092c8149e68ef84c11f0e25643708405236549c639f85f524f146ce46f8029003e009400b89f9119a247cc60927109ce46cc4eb83f312ee27141b886850e82528474b808313fa150447a52718b0a00a400f8025002e28142768a190a8e14f441d88f5308227f28efcf8712b21b842c2840511be10b421889f5316a138c26f894b140a275c317873f0bea284c93851db89ca27d28eac541013544de0e996a89f0f00942158017085e63a2522c22d2e8928de46f842b086210d47c391df09e2284427197852b3617d48f34a358a6a1ada4f5c8df085a10c44f54a198e7e10b421898c310b6284e34f86a123aa27f244fc62d113d256650c8395004a16ac50082a3146a0a3c4ac8a13118d28d6215842f086244bc89a913703ae44e2509ca35143e237c2158a132b36278421a85f523d9284e26f854709d2284c47f88d9144b18b4115837526d12866012842b002e10bc27580d902762802504c4f12cdd27ae34f86a131292746316863112b924ce7f790030a22403246fca0913a213ac4e884e31432289427389eb11be627c7c38a3691bf28944e884e713d6237c012842b002e24cc06b8a2f819259724e8ca250b5e16744e884df1432282429e8a2f23b628dc4e486911489476e2178431295929165048a250856) (ReplayFast.packedGroup 6 0x10c471288d502ee161c271889f116e2344318879711a60664464852309e2510c46c416582ca10b42188e250332064c014801f004a10ac00b842d085e138c06c923d11ea275cc6480831eb1059600f80172a09026624982df01e210b42188e25003e005c4818165013224a20b2c78f11ba10b42188e25145a0b7c0c980290856005c27484e513ca288c50b8523089a5e140b2917c813328b40bb822d032610b4217843100f202640d089e50ef220cc2728a17089a578c8c487172f0a4f149db989f13922f323c7c2df120610b42188e25032603c4014842b002e15144f28a230a46020cbc28f5702cb627c289850b02ca4152328cf5908d63d7a2b4c193085a131623684712315124e24980f1138a0b7c0c982e105c6240c46e8f61010615144f2449381e2271416f86ad0b5e00a400f801705c2026c24986d7098a0c1c13898ce898b16bc2ce84c50d31148e0c9842b085a10c48c4917f08da3d6a1ccc6a514110de6bb7887104065a7a0c9c0f1032600a400f8025002e15247c388f485bf152407841938326139407884e90a7e0b7c1b085af00520c1c1bc98cf049a62641b7898112e625e412d893b01d613ac4c4936b0c164c4a1bcc19305c219444e24193832606662a280f083270b7c1b080f1004a16ac21784310332231c1b48379032663b412d82db0f26633c10b821d05d20a8c16a872d0ad2636c463822d073223743a183c711b251dc95c4399918e08b420198b5010627644f289090b1203a43a182150fda5f821bcc8c7045a100cc5a842d08620de41cc91bf0f1e210cc6f8e250a451e3e46398b5136a284416d8a2d0e864eccbf0439986f2231cc5a8399118626cc16d844d285a26e21ccc8c7045a100cc5a8399133a22fc291c0e90a4604321ccc0f10b5e00a412d88b286f3231c1168403316a10b421889ad132e23244ec8e250b1203a44ef89090731066616f842d0862250c3c78e2503320de44d688c9128e277c484822b01ce161c1ccc17728410de63c7836101e20de413998cf0b5e0b7c014830686f303c43c782df06c216bc0148379060e60b21bcc01f002e063c04d88e303321e3c16f894302de10b421584311c4a103c19b82df06c203c42d78029060e633c126826b1e620de44e2822d06de22ec4b5898101ce11542c387630ed24b2c3a987eb057a0b041cc947486f303c41b086b90856005c216841308425da448d83791e2e3c9478e8f1f061a53121bcc3252ade0de43eac7d50f3d246e10e984e91c70664078878f0d5a103c16f801f002e063c04d83610b5e00a4215842d060e24ec1ad98cf06de0874139826b138a3cc4192830d0842613c78b4199833222dc04189468333238c00f8017031e026c0cc8083004a0b7c2d582a511860a3c139842b085a3f447a0491388e244c20ccc8e3049a064c0cc842d08621e3c71282df128626b446489df01ce161c48482150f7e0a3c15e4909837a06e44f0989f1235238e078878f05be0d842d7802911670c1cc67478f804a0b7c2d582a5003e005c0c7809b0b5e00a421585a5085a0c24134878f11c6230c46488b7051e22cc484833921e611b487a4909885610b488c846d222d238e16f878f06ca24ec16f878f06ca007c2d28269005216bc1848017031e026c471808312e5238e01285ab054a22cc147896a91673cfc19c8f3a8f1f007c01285ab054a005c0c7809b132a63b449f828f1e8d19461b4836f12cd148e11680f10ec614fc4d0858702ee1d4c0de81b91346627c48942df8f1e0da41b789670f1e0dbc16f88bb09ca22ec16c8979085a10c47128981085e4edc45d852301e216ac2d286e9225a13ac3224523930a25dc4bf8497314a13c448442df91661e3c1b7818f06c2238c29184c101fe03c421684311c4a007c00b898105b6262416f8743124621c432885ef124e24a62a2809a924f096c2ce801731d5248e078882126d6247e2a289728a47238c3c7836f085a10c4712822d01e224ec4c086310a8a25cc291897e8f2f06dc10b87970f261ef412682c091c722cc3c7836f06c2238c218842f276e10b47128a2b045a100c49d898112f205dc49181b70ea61d8c48f4923925a03c4493821d0f26093449489230fd924b63a198e692535efc49489230f7d24a61e182bd051a4c341f08990924f10b421797af09ba2624313872d0e86248c3df87ed057e5efc14683c3077d248e3b5891f88aa020c26f897291c762d44bc48b38f1e0dbc45998b511c603a44bc48e38f1e0dbc45982d9117522ce459893b117603ac27289789167039c49d489f916e03ac468478f86c227143c784208f271ab41ae478f86c22714423878f124e10c421793b7085a231c4e28361098a211c3c7889f1c4a28ac00b8025031e00a40b183c3044a1e4c0a382e101aa247c0dd88b33176258c471840901ce031c3a9878503c1247e46c88df818e3e92459c225037615d4a2b8785312e248c46998930ea51e4e1128431085e4edc2168e251456271426288c71322261449d8e35130215d40dd81770f260b8445d479381ce1e4cbf6489f913e267c112836505c20b8c45d8989018e3d4a44fc90f06ca244a423c3ed08411e3e014818f002e05941b084c5138a10c421793b70b5e16742168699113e38943c7814d108e24dc49689290d0e13c484448478052005c0b285af0b3a1a6421894371476560c518478f9322))))) (q (q (q (ReplayFast.packedGroup 6 0x5427284e90956497c09d438392920b9445a80cb0706167c00a84e70cb6138c4a2925f2d8258c21c1c2e521ad0cfe2d8859f0a921a5a199c93907061f7449e838f11ce1e3c4af836d0e2e0cfc382894105d64bdcb2c89610f9a0fcc3e3890b028e0cca1c1c7dd127a0e3c473878f12be0db438b87051282090411d823f12720bac97b9141214a44544b083830552255c7e782e100460054bf880d48f1f0e3421087dd127a0e3c473878f06ca24e23c7c2e104760e343ee893d0e0a2504120893905d61e3c85147dd86fe0e3c4738241047a59d44aa81770e2e1c144a08027047608fc00a98cf06b2257c34e87dd12c2273c4858163127206e40a38373202e4d8c15490348fbb257c38b833f0e0a250436f873905c6256c3c48587067e1c144a08405112e224444188570d7e18b42fa894d09be25121c7c241047a0e3ca55893c871f0e3c49c47898e761bfa1c7c789071e605c382894105d6090411d82e1215a1e3e3c783250482008c11f904b223a0aa4ab48fd28f1f09048a247898e0a2504120895f071624e4175836722890cfe19f87178e0a25041e68938867f24e419f89610d02257c1c68939067e2584340895f0e0a2504120823b047a633c49e82eb228a0c9c856433f92720cfc485867907e6273c816895707071c144a0838d07160dfc4af88e7127a0baca2587dd2cb10cfe49c838311ce0cfc4af81d3004e08ec00a8373028e058c1c48717083e406238bc241083e40fa1c4c241047640f418d901687070cfc4af81d30e0a2504120823b004608f411f801512720e2c997893d06ce0bac851911305523f3417080d4867f090411d8939067e0cc418e81470652428c1c788e6867f24e40e9870512820904013823b047a00540b5833f071e0e2449e82eb202a0c9c81e433f92a224e4382894111ce0cfc11296b512910cfe3c287d90f121f3c49c8705128206e40e98027002a239c0b1871706c20e0c49e817505d6613419f4717848208f4c67893d12720d94175814720791c16120823f2276242c2d8859f12721c1499a83b912c208641f484210e2e1e3c34c8797848208ec8a990c68f1f102c00a838b2bbd1c5e485893907d20904013823b002a1a044af838f11ce058c0a3903f20311c1649c8241047e44ec485809912ae06ec1e183ef12c215d436e871711ce515c3c6889b12c224e44a886870e091c5e1f789611272090411f913b121616c4013859f002a254434c816b02a21a1c20f8241209a08f4818932f127a0ce482d4099839e026231ec63d05a91c1e1c786948c231d04a5045af8e0e1c5438245ab889a206441984cd0e46578a2d2c149029a2eca2cec3ed1c9115a632196ec8a470fcc38844eb8a5621ea249c3bd07721884aae43bf838644ec1df8673060a10c61bf8420885f1b2439b442daa5a046c943806700ca22a2215c87b310a4e5a16fc5190a2646520ccc5d50b7617ea0c9c6a90bd903c61ee8bf88133090411f86f3078100a64148414804b00947b2846f23590096236846b1ed5007e116860d11f9005e07885450052007c00b8972803f00a4078854911d5005e012801f002e063c04d80250132148c2158193005206640418f571eba142c4bf4199805222ea04cc029013203c41c8838d070e271445d88eb12ce1d0cbeb891e804b00a404c80f105c2271416c8025072223ac49d822d0c5e02640c99368804b0b6404c82e1138a1d0c32380250bde0b7c27287e11efe026401481932e8a08b447540258332167400b9253023e00942d582d90542064c7b0811d032610ac21797d5247a15a44eb40dd8b7a10ea014c2df01e21514078853f032600a400f801702d2037404d85a5085a124c27588d3312e020c3c098930456505a216c59d002e494c2d78029004a16ac2178431276e510cc4f89c9060e0a8cb0080d50c2103762728017005203c40b4853f085a10bc2d280dd2cce287c4fc8a0f23ea287206ec59d0b56005c92985af005200942178431276e627c4e4830707fa0a8c06e86118d320c5cbac45a5802e00a40b4842b085e23c44ee89d7029a5fd2275c42b029a13ac2d2808311aa13c446c45a5a39e3c8a275c42b085a10c4790907508da41aa249c0f10b5e16742d5842b0b4a10b421888f9109623fc27885231e421b5436998dd21250596237917c8133184438b809901061e5c0c780f10052005c0b2853f09c62354468816911a61e3c466416585ca1e5a04cc4eb0c22063c04c816512ce124c1e183e1078e0f7c4c8896b2ac6243a275d8b90f2d059642187970b3a005c9298611031e16bc04c8029060a064c07880250856227c275816902ca267c45f8f2101b2266c36980cb1f31227e1ec84938c2208b4249877d0fd2064c20a48438f2e18440c78199003e005c275809a8f2f02644d286110e2e064c3cb88dd0456020ca12877f0ed22cfc4ae98b5255e285a3cbc611031e1c5c0788029002e14fc2728a2d02d2288c50b8a050f1f113421a98ac8c2303c42a4859d002e494c07889030c2223ac38b85af013200a418281930b3a16ac21585a5002e10b4218853f09c6212c47b816911f2113483e86d322fa462428590768e2f005c0cc89e5004a10ac21784eb01b204ec4eb4493832632020b2c0290856005c21881691e521aec4bf409981e20e1c24982df01320b94078801f002e059449480f1080622bc11682db085a) (q (ReplayFast.packedGroup 6 0xaa2d9c0170b6523fe2fa94a491f34efc2d748f7a1363eea47ac027002a05a2478d0f705523f02476c22d2f0123ae11d823f2ee523a610d873691cf08bc20e424f8a16093a1e5c73d0795238e31798d2862f0f0c18b48dd87425fba46cc73f2f3d0bb60bc82ec91ab170ca9d48b58e8222d2451c2c711450bfe2d882fe91a716f4c2c48d18b8243b20e4c3812f61022e0e4808a919b02b4a2c48c988ea3882463c01705720ccc88248c3806e5dea45fc3d72d0d22f61b395fc9177010493248b788265c7245ac3752aa1228e30e96e2913f0dc4aa542ff8d5e0bfa14ac373052920162378f388f8f19a43e244318bca4d2a1ddc36d28490e6e1148804871f0ccc1478968867b08fc19e823b071d0e0e0de946a867b0cf411d811d07760a9c1558fb8867b0cf41e38383067a0f344b6433d848208fc19e9335070610c44d5438385c60e6c120823f067a4cd4199884b139e0e0c46089b701ce18bc1c6838b137623b439f822b135e1a4e06592bc87070f341cd833d10965fc44e78333081222e44c3898301ce18bc2c281bd0dc20e341c5837f05e623a41c1896488630f644b4439b87360904486823f067a4cd448a889f0d2610c414783328863090411d823f222a10c484e4693804e00540b5439b867a5d3c1cd8241047e4cd411d869313561f1cbac439b88260b844518241047e0cf499a8333004600541cd88c09147227c07f823f0476008c00a80d52eb10e6e06a828f0735227e120823f067a4cd444f484b86661ef615c82e68d2708fc1e9823b2eb110c618c9036877708ec11f9775213d0e6e120823f07a644547e480c7118a10c445e82eb11710cf619e823b047e0e3ebac811d21ad0cf619e839b048208fc1f083eb071e632c48b433d8736090411f89d3067a0f1c1ef89bd319624d219ec3330b62090411d859f047e263c19e89bd051e445484e82eb0636269c894884b0d250cf64c788a306c20e6c4e98241047608fc1dc81c3036e24d411484150fda1e3419e9115213a0c64bab81e0867b228c1b0839b13a60ccc120823f0772070c49a8229082a1f943f68099147216143de89a7036e0eec36c833d11c2102445a839114861d0435088570c5e0b9451f48b58736274c49a8229131e0ccc2048027047a0054483816302ea051c10a82bb2051228e199839b13a6090411f88b5051e26f404c83b90f7a070c51c81b7134e24d42c28229131e0d8c45187ed082922d61cd89d3048208f411f90f1222a448419c89a710964cbc5218375120d0cf6199839b047e274c19e89bd078e0a3c45a89a7109608ec84e8241222a16c42cf8693131e0c6c89448b586660e6c11f89d3067a26f41e3828f048222d488a433d8736274c117833301ce03fc2048241004608f411f801501320ee43de81c3147206dc4d380d5126a16141ef80c71f7e3f3c19c833d1c8a1052451c3330812090411e823f06c6450487e9121067a0aec10a484b848208f41c398ce8fa315b449247bd848208f411f83bb07721cacb2d439b85c20ccc120823f086222dc1cd87bd2276264c1ea828f224d1ef645b839b0862244411d8023047e005406a83eb2eb10e6e1cd84208f2f4d744b4439b916e0ccc204838b071a22fc317873b0f2e22e417988e901ce1a84115884b117625a436f88c304161ca445187bd0fa24b8c1cd965891870ccc31780e7045622eca20896891770ccc2048241047e02641dd83b91176260a425c8b710960fac486484b848208fc425479787160e342cf85b10d260904013823b047e00543cb831702c6212e89d884a8f2f22dc1c5838d0b3e16c43498241047e1e5c89d88c30d024732461c333048208fca3d89ba8f2f0904013823b002a058c3cb8681207e24c44828147203122fe46182e3117e236a461c2e3130d22fe19980e7048208fc1718901147a08ac97b89b7013244ec1dc8a33125e06dc2c2857507d247e245bc43111c2269c45f838b116e0b8c51f48bf916616c4120823b0b3e1a4c918898e916f241c11588b314860ccc07388bf116e26f245fc73f066618bc2048241047e02641dd83b9147222ee36c81b70b0a57da45bc9071166290c199828f25c61eec3e79659116b0bac4c748b3871a1082457c1b9123122a62bb9226913f227c1e683e51229227e4b483d31219212e425896907aa263a425c3e7079a26f2421d025061e42b23f0d7e907e91f7639e97e48f9b02f49d547c7878e0f7c48a478f845e5d121e0d6750a990e3e4e983d513550cce19983c1071d11262d684488e2f08bcbcc43c185b20f042d690d70893008c255859f002a112409d470581d2503a1c7c33305b20ccc1c782db078213b21c7c8cb06660e3c38282db14051c16382873f0a8a281a382c91d06660f044f9862d01d250ca1c7c3c1071e139c50143c181f6190cbe6438f91960904013801d004616b411e823f002a12ac4f985890c5a03a41c7967513f61c14be693f70e5a05bc10b818327160f0447a854513fe26bc1158a07080a1b840de873f2e591c16120823d2cea27ec013801d004608fc00a8219043a0d7c34e872b0d5a151c9c583c1140e23d44ff89af0e7e05dc11584050dc206f4961438f9332232c013801d0046005429e85450a8e27dc4fd8a0711ea1a940be873f06da08acb528974870708ac39f95f686670e3c199838329f50e3e199838305ce25242d6859f0046) (ReplayFast.packedGroup 6 0x187c2b246678f4a55ba332c69111b6199433392f491b75e8434848d78e725a5a1cdc22907b65f741cd48cf8716273a465c66d2bb123164c28462918361c49bf407d8cd601f245cc5bd221922c62d18696915b00cc70f484b80420a8a406c00f2871202e2e083251cf2591a3efc4790bd91f6e942803f1ca91f4617a85c127a2591a3cbc0e92a451066352836305d6400420c474db086352c5a883731925169e66b870a8aa315442878da68aaf003c93d44b9881a1ba44a143bda4c61104007859708c50e3e0dd84970972203440c883f09961c7c2ab41078456041a1c4c0e927fd0ceeb8783312e1903567668fa480c343bc80882a9227d009e1948197268d008e0e786f31c920ef4c38801da5664eda00ac01d1172018400e80270666102419e8241004608f411f801501ce263c2d3896d07de0fcc1c78969121a03540dc8227018e0e247e28e11083e08547e3816f06760d5c4b245a78b4e1d0c27189868b4f0ccc073833d07864fa44ba4449851e039c3df87ed057e1c64bf0438986660a3c19e83c30f7e1f7c04cc2bf0e3e4f7a030c0270132138c030801d130d018600e8333071211243cb833d07da0182224c01d12190e269de833281330cf41e183331196112446d862f25c2235c04c8988803b009c271801c84233eb47f1831b1f9900763a6801d067a090411d884b083e0e248a390bd0fb60c642d3821087131d34120823b0fa2169c1c4831d0662428a3edc23b047e44923e8c74d11d51ef6198903c8e9b435c120823b0e9a0c9c3c5c31121591d3600e823b0e9a1e2c15490ee8f1700741208fd5003a08ec187830d204e169c7dd474d848208ec11f911f061a42822d3c33d00460054c6244a1908e0b9a224c4e3004d00762cf85b1003a1a5a178c48f05150a4e20f82e6803b007411d823d002a151436985490da2026c1454211848208ec19e9027209a0c3420f905a829f089c9cf4061866618bc19e83c32f8e25b2013c293004e0184108833d029e0fb486b84490666282c9ae89ae829f24d439d833d07860ccc9ae88a1122a21a404c887712561f44a2a40278666053c03082110572191cb8c833d078616c4013829308160fcc1f78921122a0e0c147892b2aea1b9c24a87370ac214b498a429386660a4c030414f8422018419e83331162233c17888e107e60fc40a788c1051e51e4aba86d90dc212549c588d685e30bc419e833307da2622178c3330527191c3de421186660ae403086472e32008c00e80fd04220a4c46782f111810e9634f83732bf10bc60dc8333067a0f0c9ae828f11c255d49c384950f724b2c3ed87e5074a617c36c86e1118a235c20585610e6e1c2c29687c68527018410882930046074c00a80d5044e0ccc07380c702161d8c3b292cb0f664b8c178828f13550bc61c782f1067a0f0c120823b047e4d94c728fd3061a5dca178c333051e26ba149c33301ce0cf41e1874312ed08c62fd8e830111084603082310526089c19980990c8e0cf41e180c727f61d943c382111472263ca368a2684230cf419982b904210a4e323833d06660ae410888e08463018404c83330c5e08c4073943484631cec19e83c30666235c36e85751985079e9e693fa829f0cf41e18333138e274c1f889ab051e55d49c384950f724fbc3ed939d139501864c885a7142a247451f88db125e22b44c3878b136e01840648a0280c306e411385890666039c19e83c3081208c408594630ec61d9496587d910321e1c9c39313293e501c0f381e10526018417885750afa053c3a6880b09411e2e1138333013228cc0dd8575018e5fb43c593fa923b169c46d8991125e089c50a833d06660ae406393fb0ec64b2c9c3828f042226da2d3c991002a167c273925f003a169c231802301aa196c4ca88cb123a27540639630932b16b401184ab0275264601185ad0956435c4c8899502760b8c50149958b3e5de24c8c99121ae16b401184ab0bde0ccc15c801d0476167c2d3823f002a0b9c273925f08c604ec4ea8993ac6258cc15495f293230ccc15c823b047e435c4c882e70cb65d9a4c8d0d7067a0fb417188db066608fc50189b701960a3c7e54989a6ba2302046c21b011926160399592930715d4bc8498181924e524bfc73b0d020dc437f93bf1fed25e60e786f3294614141de4977818e4eaa4b9c93103ed25ae074822f01964fa424b896782161c64a05876292c712b430f871092c34c9c0fa495f8a2246524aed17722ea142c8b7495ba18e0c74852495987e64dea07cc0f90055255e10681a0915f1b7c457495581a2034c48049538e7a0f84b264951939e0b9a4a7c077005525361d883f8929702acb6a49498e7651524a3c7310dad041e0748177010616ac0834945829a0dbc0bb9653082920061158083266e5d2a2ffc8012e5d17f62ff858b0bf9250e2f197ce928349cc3b8493f84e60b5249ec4f12ae1005e00b9886821f005c087493b802e382a252c017094924e600b980c839b005c0e64937802e60aa498c0171919180e00b86028c0b005c3024601802e1802496c0172fb524a600b933a924f005c9e14925802e58aa491c0172ed9247e00b97329237005cb7e4919802e5602047c017011d024e00b8092922f005c9f34911802e4c0a487c0172745242e00b93309213005c96c4907802e4ac2482c017258d240e00b924c9203005c925402b802e))) (q (ReplayFast.packedGroup 6 0x2eb61e383df1759028e051809ca1671bccb4850ada14e1b5a4cfc1cd133d17de2fb8850a1530c14ad349fba5a227ea84fd7ef0d21427601f8f928d631ac42f6509b881a088a849d0771e6d41ae8359098a11f1754b028ecea11316ec4f25077a0ee3d1a478c8f1213142062dd80332c8941febac983705560ab484f50798b2e4d32013c031004d41de1538f6ca0e70d340c65071a2460a9c8bc506ba1ee0a9c8805069ac6e1532827c621053d41363108736a07f0ab47f0503d9ebe44b24f5c98513d6088a81bc9f122565f4281ad1af1eda11c48e44f6ba2f20aac8914f679ece103c7af83ad1ed53d9e207829f2db218847b35033853e0a742cc9288a063061435b502d9ebe40a4206894320520eb44624bcfa05a2f3a2eec5dd0d6d348e6918d0907aa3532816c3df07d60f4c688502b80ee24c2814c29f053a1684b6750018f4e5cba7f8cff116d22cd41b58b4e97bb0f641f283e717b93ff6355818c9fe354f41b4837519e12d8eb7d8b62933b54544ce974316a126764ce950e9fd702d4af34fd58a2e41c27b9c1970a3a146c7b94fd3832e3e2c28c8f76984f33741af4b11a64e5ec42f047db8a3a1f6a4e2c9c516220dcc6134b1196222c72312c6250b653f4610f81b49f9b02d41514fcb8752088a362c73f0d892e6660c8c7f19821f0c6684afb97322bec0a88b0e9f9316f42e090ee9f8f170c38495a09f8b171c9fc4fb7a0fa34bc35d95ed129741f4697846d0d7517862f090c88de3012c4a5415d832e0572376c6ed0de224ea7ccc72b1f31330e8c28f6108da4632047c1110086023c0688cc29f674a4cb6c4fa793c257027d1d3450dae1ab41344b1186ce2c427afc6211ebd3e663128cdc9f0f1bccb064f7f9e3e44b251dc01914753dae1118f67869a1cda7b2c1f12dce302c00780d89ebf0ebc14f4f5d8cda4c527accd3f19221a0469e4f55853a0a7c008859924a52c26aad8b0917053d4e4c284649e8b008407e4f43afde1a5c2cb86b69e83165c9fc4f3f9e6a0d7a79dc6e72f1a04ea79cd31f21913ca646d813a9e4b1a84b5e4f23acaa1402790ccdd0e6d3c7e39583ab06b53c3685e90a3063a405a785cf0b1e1a11c47fe4f1d930a118258ad0bb162a4162402c52110093c5e0c080769d973b2c7d84f0b9fd63fc42378f0a9e2314644754f0391d61474996438f8ae60e3a553cabb14b20da45534ef5995e2dac1b28cf29d9b2a4c5258369151d3b2e7d9846b1f6d28165028d6a9d6b11c423791d123b214348e94eadaaca022274fc04d2b853a165748a9915ce2a9c97b8aae8a6b153429a82229cf3005c4a34e558b42290a724d09120e211c47934e459f463c0c2388f9a9c6b144c28e90069c4319b43e24e119f363e9c2888f9e933b26747084e1fae224202708c36d19c1382e70585190a36461a705d1810a3a467a6f9c51720a933f667e906f1e4a11b483c4cfd99fa11c42358f1e99fb3c74237906899bb1acc35785b2998724041114c8d839a159a640c5a90611303e70280d9031a5b9a5e6c61f0e6d2c5618c9144948716a435b4a41976232bc65593a5194928fe3658736947b42cc85c846b216928ee010818c947305340cf4a3790be07bc4fd4a338a6a0632518c233072628b63678736945714c439b4a299fe63c4c238900e944f337c1b38d3c9447180c3884a1f87d62d7a50ecf5522de11b48b8453980e614e250dc0b101f9285e26792cc942b3b146f984711d59284e7628222942358a48eb8f7508d63dea489cf411422244c7a14a1188d611b47a24a0f819a032c5364a0d818e2f424fcc1a90445009601289f92349282e7888fde85ef1af42db82f6941317b44824a078d5a1b5a502cceb06da2d7a4ffd72113fd15468d391ab20ba15448d44a03843207e24f8c72b0dad17a62f489f117a117a61f083df17d5152e29a85e906aa06342a586b6940328041f083df180528066af83eb17ad27feb988a6a93fb013cae149fb831a088a4fcd1b508e23d9a4fbc51d066226324fad17b0662413a4f9d7ef0b6527c61f58d3e93d714cc230482d8b7220b24f2c05b0baa551a4f0c1ab0445277e19490c693bb30dc58a8375189d2766b7380d893af24c411149d5826200aa089c1130445274e0dd86dd285527464e889d31496054452349d38292053453349d194b22a640a38a7093973ee42dd900e9393070c0fb413f8432087409f49c7920a1c2a4e2c2f3181e2c3a4ded89d167d26ee1b582f2937307342b249b7843607da4dad4ed2cc25eda4d9cd5306d233f230ac79306ba177430a49b18b7e3a7a06ac0d5202126bea0183049357157c4d549ada1b23ffc15491329357187c257455d8aba23a24d4c9390acd269e1db82a4934b072c01549a38e6e1c2c20683f89343072c0e3802a8a7314e466e499780960694b73899701ae07b4968499f816e12b24cec36906ea33ea4cdc40f0306088a4add1ff12b640624ccd455270a4b6a4cbc0152dce012c48b80d6932b1cdc4c29594932315ec46b498f8cfe15ec2d749898b82591a4c3c8c705a925d6161987092db11e4275496988e226324b2c04d24c124d62db9250925f1b4c2cb869692574cbcb1b8504924316f49a747f18a3a1fc497880dc923b00840b44915a52a5692486ceb506363a12475c8eb121a422428b906a921b142c286907291d75d1c84748e18d5a42a246dc4ab0952) (q (ReplayFast.packedGroup 6 0x58dc7f844c5898a196c328846902ca138c29f846108be003c2cb98ea8ca319449bd865b05ca0a2c02692bd81b202bc8c946518cb6131417286470ca20b8c7ab82db09c6139c6b69301158a2d846998c430b1203a411584030a7e35c40bb92bd26264614c3f91a0a57b1eec3df877d042a06740db93608ca3196c26282e50c8e02f42738ac516c208ac2718d6d01d2042c3b487eb05c60a2c69987dd082a35e41e192bd29ba62fa266d4d90515131632d9613099905960b284c50ca1133632d82db05c64ef427384e326f60b943238f571a66310c5628d771ada1d04117841d01ce031431887ed0fca208496584cd058217648c2882d23414ef632d82db05160b8c17280bd009a036405784e711cf464c1728d3318862b146bb874111cd288e172801514454ece296988ca74b48ec81553a3803603f478852db8d524b6a59ad4b9166a2d3c1b28cdea73f1964896539d8cd65fac1455399a576464a9c6c6352539414e98a90529cf31c24217463585ca005431986351cf1303e06c8019181d28365068ab4a70b468c37d919ca6fb34fc5b5836919e54cd639e9814a5cb4b949e0518387c22c3237ac3b50de945c63549334a0b72f3495d5051a3065be48b882f292832504a814df39c1641446f9905aa09b539c826957a916f2b3c1ba8a5286db22dc5de8b0106da2f6a8c1d71f1a793d5e9be8fde82cb460c0b28f56a6e7196c14548e791ce4dccad640bb843a02ea9becf071fae00d47de85d51fbe20b47eb537ba30a3f8425b919ca6c71c2c37483f4a6b707f49a7d4dd0e254d3691a91aea57b46848c290ff257a61f28c9d185233a12c48c943c7878e2d7c1ea8b42a6972db49e08b1680ef086403b5311a62217e27b1d6e701ad3c667b183311e314d1e33685008fab003c232437d86fa1f541245345a68a03340658a70a68b2fbc0638ad48deb188437a53039e6a4c0a99ecf1106094cee38493379e861cda29cc53909b9446e154911a92ab07cc19e8954a66b1cac3539130a6633d7c39b532d8c86490c07d97caa63f18b4a18455d8aba088a981d63708be56642f3835ca5e316e497852f583aa56ec3d580cb2b8d4bc6a2e887ca5b3190c96c52db8d56119296cc0fb05a90f1e1f083c716994b2639b89430d6d4b1e66e835893fb04744fe52c38b72468295ec035007e3c627b5cf6b1fc14ac6b509533025e04b408993aca0e341c485d503fa2f240fc85d52479ebe5404b6692470e6e0d547d9529b9e220c222e2c0530b894a4e08e95c2a4f7525c964957c93071cec4c152798fd64996436864ca4c3273c34a525181d24ff2926c2c72db9492e33583a8a1630f9c3c492df0c9927d64fa90b0a23f3c441834005800a4f92809c319229113fe80984ff06320cc488f5237855a403a901d20308c9486ea5897bd195d484618c90faa0bb46ac82e91a98a1e46a2905c74128de4e1a504d5791411256e80896211f7107360e69116875f0ebc1fb43e382a2053458240f181e2324c5d983e319790c5e18b895a81e303c46a683e917a503c61ed80f0a18725dc861506da0da3fbc0ee8f9aa0db077c0ec906ca4074bac4a151ff842e07d28fcc1f104453e663988f98a2870c1c983958a9e2304d4b1e4f0390be05a2475cf0311d6146c78850b99b4a31546cd87c319ed428639986d689ff13fc8505057a0ae42e418c91429c3f387c7d25121979a129a2aec55d224147d6b34866b213704e409a909b060547ce5e684ac96cb2d94653814717c5479698397ee979b186c5e6514fadda453a8efc73f04565b1a8edc3752d71475e1f583df1941418e0209062a3a71c7c9f951d1899e5444ad94f21881e3c828a7c8450e6d427601d909ca0c700e401e8f9a917f08940a4857b117d25de4bb832b062641224bbd14f0632418a2a5c0710a9524f61ef8976804f145401348af8e8224f21e8c3d1115d254e2b88952885b123c21651bf845a46fa49bc33d126d46ce1169650a23308948d9508188de42025d6c3d9175928e61b98a388fe300fc3f849498ae2252242dc74110b524fe321893e91ff1cfc47f46eb8ce64462240c4813025022e375808aa1eb0e9c2cd85992e020a8a3d4c24d21e908d611a87a8a39f101ca9851bf8c5e61728dec3e12ce146ee1169552a36b0fc4ab14123880e048a8d9c17725350efe1f683be872f0f7c1cb51ad8e7261828d3c32b065a416a898c2e5002a44c232ac65511d146961ad96b112054636b838bda9e23143c78891e4924f5ac4493518b86e635728bec37106de2e128b8c36f16d1289e51383632ded459e1b8836719c13e2e8f5920308da3e2a5a0c37506d62d02675cb5f19d60d946504b35a9720d8c1b78b34a2a73bc425b8e2aa28f0cf4049513f8042072caac5137994635dc6898d7925ee33b2899c7390d021b02898c90b0c4944a605a82a49e074cb4781933d11d544966708c391a8a34cc3e18d40a24304dcc374885845a0f74442511d9e6233f41958024a2330eac1815117816e12a288ac3ff29120fda889d7ef197544363968710834305dc0d085ab0ef144163a08416a1fb266c1d4932e8fc31f841ff50f7a94614147c350f587424c7a879c1f1022543c64a18f52a1db4b3409d50d7ae36088a4a2c22d1289431e0e685628177085c05d8902a16b2f745d783e117753a561e98bae9cef0f1c1ef8bc89caf3a5473b82a71cad) (ReplayFast.packedGroup 6 0x2f962b5857917c93d1694b95a51e8a05aa8c6c337072544fe01a803f1e29433609993b2a197479434b50b3a63646aa7f7cc971a1a0f3c5eb49a9a63a3b7c2d189a8869748bc1a596949beb37d47674fed843207d207cd6f1231903d607a80f89f373c44c2b4e599aea34cc5ef93e118851ac67f78f9b0a1e3fb222cc4590d61022e0458300921b243472c491d80222472339c673290d426e5ff8bd714e21c5c5fd505386060c5a815cbb5196615cc66446718dce19c27f3cf1b1fce41b4238908b03b240227efd0db14893ebe46885bf0b7647ba7c2cf851f5e3f7a722c1dd03be39127fac66d26393f9e7b491ab08e2470a7f2d6cb28b53f5e90f8fd69fbf432c8694fd7a3c214348f74c078aee15e42b58c069f0b43a4bf990cc9eef48948f38511242d1fbe3f791c69ee33e147b8850d1eed34a6be08d5f078a34a27dec1c50ac53ebe28b850b21c93df620493189eaf03240844e35a4e65cba708d09b06092586860901903b63eba48bc61f2589240648b81b491cf4bb47ba484ba9ba0a2a284c329099b3df490391d908de47ba262c621076a212cc2b40f181e2152426240f181e2239c4e784c50cb60b9400a850902be0584266828b27f253742cb89010e1607bc39786e7035227e4c36813b0a82139c7ab93609203196c07888e70a1213349ad828a899b07cc26687128a1303c4262932703ee131407881b502fe3f4499393cb24ce5ec447389cf0cb60b9400a89610516013497994d91202166c05793ef0a1238d24b0c2e5002a131407881b502fe3f4499393cb24ce5ec447389cf26e6013497994d91d3e24042cd9415015e414c4b083c30e16464c36c8d431a3a33dc6d28dab15aa32cc11787410831258607888e7139e49148bc48e781e2258447384690cb60b8c70881ef07ee103414593f90b2e3ef47a98a109f7b2584708865b098a03c40af816105c607bc14593f90b2e0fdc20688e708d20b9400a81851eaf4f7c5084e11898a03c44b0816111ce11a432d82e5002a384414593f90b2e06a47ab84e303f648ec22f902a9eaf15042624e119c220b8c07884c512c21a540b0815f11ce196c17281ed05164bcc2cb81a91eae103c4ec4f57835211a41728015145228449ef8f07aa523b12708c65b2c26239a4b0c8e7098a03c432d82e5002a4c9c9e58fd1036a5ec4933817f1c2225840fb82e307ee0a2c0268e9f25e65364480859b015e44fc859872d119638d64758a2994524fd41b883631a01258626280f108d206d432d896105164bcc2cb95ff1421384626288e708d2196c0da8fd1264e4f2c933816509c65662473c0f1098a0b9447386951c22139cb478e3505c62a7c9fb80cb202138d60b0815f05ca07b495180d9084202a44cd8a269c2303c426288e702c20b9470892bd26f5384634a968d2345239e26297b111ce139c9ff48e785ca005426280f1036a4c9c0fb80bd0cb6139c171828b009a240416d80af11cd1c1669b8d6f1592362c3828d7a954b5c946b54845908a3842514d3f519ca0d9c6ae48459c6a5dfc7fa47df918e27e2078c2e301e2196c26287df14525ec23efc4e3098a150432d82e31e0e1f7c234980b1eae211417282db154a4f127abc54108d23c2c22f95990b2e5ea40da4a2994520a2a783c65b01e20b8c3ef8469098a05941458a2928151f7e32d828b098a1f7c07882e314525ec254fcd331aee0dc46514a6b953e0a2a3efc7df05c6289c5354e779cee5d545e947df898a0b8c078865b05161f7c51493271fa20fd4374870b0496172c34b80112fde493497c47df8cb60a2c07882e5002a504438987110b961cb43ef890494d7602c32d84c5031e0b943238a6b09ce283a535cfdf1fae3c1c7de85b9006a29a602d85d5262128a6a6e936281e3196c7f284c50a82138c2348f5730160b9417180f11452032c0668a6b14ea0dac508930314d128a62348f0b1c3604ea078c4c50cb63f942a084e305c63d5c1728a2905b60ffc9e28469154a4c0c0788024954b44941b58aa5018e2efa514c65b301628a47f2c65b30163d5c27382e5141e0b8c2f48fe707fe48d47f253c5a78a2b6a7f3c3ff1fcd3d5ec05865b05ca191c9bd8f5709ce584c5074f5794163d5aa05c54109c656640da5363a6c61c4a9ffc2e3144d4ff61118f5d0166236a9d2d3a503f54fde5678a9506e22ad29fac2f3192e0dac63e53e789ae23129efc9850446231407a802aa77b02c401553ad99da34cc1b58d7699bb33749cb53619a6635bc5628d771ae21c3c6514a27944e0bcc63c836b192148b6760922ca60306a4978d6e72759460e098958a941f283c9804a1f943e460c5804a1f87be287a013c6bd0b6e009a854cb8516aa0dc45954fe79fca3efc7f392f11e11211609d8e1b1421131632d84c5277a0a2c2718469142214fc9e1845f001e165c92944c5a77a42a4262865b05c60a2c27184e70cb214fc9b0813b1c36064c59a86ad225a1b5c2e58844a77b131432d82e3277a11a427192fd27a34c0c50853c9881a528c8904e1b88be11842d08e1aa78b031c5fb53bd85c613142739050a153196c17282e30516013474f80db1c0a036405593bd25e653640b4859b0dae27c40fc86ad265642a29e1c53f08c14ef617193bd08d2131483492fca77f31a41478d28a77b131432d84e705c60a2c8288b3529b2281a9b0cb611a660dbc65146518a9a)))) (q (q (ReplayFast.packedGroup 6 0x71c172854109ca151c2a481cb2d5a60d4c17986929e60b8416c827d04e6247c2e1935319ba430cbb997d520fe4eb48a98fc6923f151c272854105ca4d8c861907f0bd20fec72c90f7094e04ea0e5c1cb038e045c17082d905ca1524272891f29ba172c7e890ca923f0b942a3854929020a2c48f8694973302dc2554a01849a0e84bd893272191247e2a0824d07421f1c2a3980f2ed213940c780ff28f6247c4fc87552faa41fc969813b07ea43dc88b491f849a0e84bd89327123e43240b69830923f2e640da41cb85ca151c2a481c705b20b842728541022e063c48f81a92f1e38441358051293e03bc9b183ff031e0b9407f8a11140217a40e5549f8a8e3d048f34e1181fe0a2c43d8000923f15040da8fd102fe566491a891f0b9a23ac7088a01942228046bd8be31b0e34dc31693a89c231c2c38986e31c21247e0da81811fa24c9cbd8948105165b5c864872b0b2e110402b891f22424f240b683fb20fd0006bb9976700021af4030455f8abe12b2a3dc7552faa11c4bb352358f8a4c1c7ae5137988e34546c3935d1b1522c62cb88b0a253249473c4e11af624c9c70887e09ed31b9cb2a41cba35e072cc1992d31ed2145c7b74001aece1d544d6945b22c2000474e4b9980ae247a50ac7552ece26b495490e2893302d41d98499223d071e0e38279036206b4bd682d9022e51ec1c8838b070a13a42a084e503620b945cc8695216a284c99e840d1d8a285491a913697334f6438882330dca1ba4894907e94271c4c18b90b520fe497409d8b991945072e19e95c5246a073450941398cd604e20e3c38b07ea045c2068233038e072c1ff86e904f206c40d682d928f6015c137854709ca1504be880ef00560cfc385547b8716120ca3d947f8882498c2cc8011054241fa99ecf11267951ee1ff83f50dd2120cc07870a81ab0354871850d21dd51de8fc8de1222951d6bb990c3144d43f61c0932f272e19bc87e8420a8e760cc8f685b723e144be1d99272a17f0a9c89750b597ba42d2000c8610001404e80990bea8df0f641f28bd09a070d8c1b88d02937726ec63f533da67a4c1c4a6456789a2159a861c7552faa11b44d64ec986523b22489cf3112260aa4785502382ca3cc419384cc92ef25dc81190c293eb5f54bb38755135a27d4449546b90f60b5496c96fe9d2b403c8f684b724452eb65d68e94a8bb3cc478582ad0049516ebb3875508de26b290ac87b051532061d38c812cf5035615480d4a2c316ec2db90eea2373d4479b831b1f21437690a90dd06364582377d4a326120a8c3778560939b273488d90e6a3af17d486d4b9985ca0bcc8e485f51731216e42d8cf89f87070491f8e5523e50c7618e91589efb08ac7be4f95831a3d9247bc8f71f2a26c47e150b5a3ae42d2a2bd4cd2995414e1fb9052a8ab0f849f949afa6262234569494d929a26baa21c04b13b150e646d8562a86f142c8e0416383de058aa16c0a901f94f160638c0ca5db1accc0f407780ae565c0fb807712e520a64148b0096732ce45a9514d8a1e45fa860c91d0955005e00b892d303d204e3d482688e071ab49e244bf897e1c0c40988989faf4bb417942cf859e286a7bbcfd71eed04fe16a813f130d4036860914d061a45da7e7d42d201a48c4206940292c350dc4b081db1f9d4186a1b90609f9f0c647e75437a1820c648a64d1f87ae347aa18c0bb0f25338e4ef951324612c4613b8b109367338c4d947978e761e5aa16d47f13bd474623d91d0a3670dd48d9463f87da4c2a22cc63f08b14e6e39e97e2927f03ec49f42d38c3a0b4a4d5c0b71355275612089d493c7005417289e2944300541728a20a1db089c9cd5037a14240da7e9c1f121d92c467e88b109ee73dcc7e949d38aea274a48ac04b122919962e1866488330f1420c4963815e258a4bfc3dd12fd50ae20595a4a84b18a43158854a84303a4a31541fa49a4dca91dd23b1e0607f24d4c9a90b364c72806c9df0d3648c2671c37519c5400e7d0900d0a2a400aa0dc2e7178b097c16a4bad87ca2eb41e68bc4a82f575c10e9484a82b123cbad540b84b6261a9ffc26f27eb4b6417353e1a49a1cda688c3d9079a0f9c68853df82624f7a8c3d239230d4f7e34d867306014f1605d835aa74f490c1735373898a1cda986c0fb05cd04f609e85010a0e59d4164813682730c14181813926194d6e12d82e69d2b2eb474a8c84a63709bcb3a52ef8196299a169c2d32d25469e16682e6a17b012c7028168a0cf0e14bd85019aa261a6c0c19488a02f096cb1b49f5b0ca1fca4efc9f520ce405c4ef9018a02f0c8c190902693eb27d48d390bd065e405a874c323063e43a486984b71f75419e192831f064e419a7b8cf7125dd4c66b4d828aa6231cfc32452f980a25692976cbaf06ea2bf295ecc9d06ea2cb2939cf11060103e607c82f2a48b1c7c9d34ddb9bb613c46ec5225875207da6dcc56f1b7126a676f81c51351487e1e08392a19f07bc9684faf802658d2468cfaf11a2434c2db90cea40f23ac2aec52f0a5a15728f7c0a104690d261a483ab0e6d2536206830087f30fe4206894c9e3b562478e51e789ca57c27a6c46b1e992536111894d0e6d46e68d891b908da3dba8f0c22b2801476634f95caa3874b743db92e2803b0074181406f816201bc07e51ab8e7e193a5f2cbe517be35bc2b78d7297cb2f946c2857317c5) (q (ReplayFast.packedGroup 6 0x188415048f7a4824c2cb6c48d19f320d7a0fac28503e91f0e63d8cb1196a1f0c60a48a38ae237445fe46b3977246ea233c4630a7a119a26dcf5f11461cda18ec5e309b501ce039818c83eb0c740fa811d05b209e427484e50d6614fc2308985229641fa359c4e509d20c740fa811d022e09bc1708279000241fc1c988d111821acc22f48d18726230435d959906bd17ee27284e907790ec63a191ba863b07d408e82d9022e0b8413c80ff09d21394b60831d0a7e40b4230845f2b323c74be89767001e006400d8597222a0ec4373916103a2497c2fd431d89ca13a40fa82d9022e09bc1708001063a0e4a2fdc75500ae51ec7e997d512620164ae8431d8dea59d422f959921963c720fac11d05b2045c1378279063a17ec1c381f4843f47fcb6c91ff291107d617284e5267a0c5c27484e50a7e03fc10f88d103e917ee18e811d05b209bc17082790bf51aee1a386ba918359d40c586bb8932088a2fdd07f30e213a4000839305ca07f438990b50bf640cc19e937f308e59d22fdca110276396218ec27905b209bc17085fb066e0474915811701fe139437a895520fa1aec70c967300ba021c8b087570eb249543cf8ecf11ee25f427f987111823edc697831d2ba1230627284e9022e0b94460497d855242624aac4e509d20f0c172892328b62304508492380020b946488b2719563294116979891833d9cb6e96bf25111bd617283471e22450c17e8fca8bf709e408e82d9022e09bc17085fa8d231c2c1ff45b1a8b626b4bb385b10ea917ee00083930d7248ac17280ff09d2139499e85fb0d2228446488c13164e32ac8df8c788d2303fc915800107261ae417284e5267a17ec274821f8a7e110493180490b6a16642cd80110f8a0a84871945b0eaa5d9410f45fba0fa1aec70c96730b63174c02e808722c261da19fc8c11f0d0cf6000854c843f26b4bb38755255242620fac2e501fe4cf43488cc68397447c1af41118a5e1f12077d4030dea1cda076c70b26562822069d5b71d9d025e5e680ec811f576c2fd4001823a023c0778001043607ea049c2ab1cfd023e000872f011e088410f840b222a525404b83a1049a0b940d8828b282a2454000872f0442087c205870b2229023e07780010436023c0fa80bd043e638c13c8eeb0139023e00080ef011e00044db80ee811f02f4069808f0002087c110840b28ee03ba047c24b24b60272000c0ef0396034c049895501de072c06880d300020cf404789228003072c07781f1000204444f0400181de072c0f8895500020cfca7980d101a60b9407f93cb036a248c9338181047609042d89481297a1f1436888eb142625f24aac2850001245636897a6839700040e580ef04fa0b64920930b2db241fa0e5c0ef022e4d440e5433f891a00020e5c001012e03bc14289548003025c000409382be2452000c11d09d20cfcbc780ef067e05840af8093022e00040d889f90382072c425409381de0cfc0b081a90362000427482d92e7e045c17094dd13f2522414589312db209842a4947480030cfc0d481b101de057c0b084e905b25cfc0499489309e5b6427280011e6a479c7a0828a800303bc0c780ff2e7e4e941358000942b165c500433f867e2554077433f872203bc19f8955a64e07da19fc0ef03fa0e2c83382d9035a0d8427480ef0786045c13c948904463ecc939833f01de07140df80ff08820124c0785970b36141c27291e712aa2854172967309fe03545204955a3ee3e0490b90df2106458c18c92a8867f045c83380ef035a52241c59115044609e413782d901de071408b927309d20b9407f854109ca5d4419f97d10e123cec535433f8a8201dc19f9769198d24564aa89152546451a18ed5bf1c3e147418e51598e3a1b024a1c94308c929066c38a411a6d452e22f96ff0bce269a865c5a3075252724becfb712f93f46268855e91d313742afc0b70abe23a24d3c0b511d218844d34f49a2923d24236914a9f9347c47c8846d2411331e4758fb7194e331c63e8c170f8632fa077c09701dd3c1ec23928e9dd7120c9ed4e75a3ca3baa077c11d01dd384647483b72099337667b8dab06d6350a520d7971af50cee19d916d21de0c6484a4a139f924b5246ece7524fd1a4609b9234888b14648d442d1a2ea45ec288916e847b0a2c0e5c23d00ea00aa0e3c5c9088903be0e382e5022e072c077848d0a8213942a4925d30d20b44a798fd102761f148658cbb11d50b46172982f05b20a7c150840d016a27e2077c1cb09ca49742a48547038e150408b8a13088604ec07794dd03520b9416c828b049a546416888dd13f25b647d980b5076e0a8438885990d2103be17290cb05ca0b8416c8a4104d6014478381a913f25b6448f83b72fa203ba520c1a924ba0a2ca8c82d11e6a27e47fa96d91f664edc7bb8f7107661c4c75a92310bd22902509c2e1142529ae47590ca9427071c7e8854909ca072c08b82e505b2284c8f28a6b036a06047e897b114025b5ca8086e920f1284e17284e51c2249742a485470a82284c2e6813b19ba432a509c1b52f620a2ca80947f2466284a708cfd1264e5ec492e85490a8e15047af8f390516173409d90cb1c223372865cd6f1b3636a46d297a51b5541568c082df20a938462e590ca99bb06d47e888eb02fe48d24d2d15923e247b488382f72309247e0d4823f10be27e44d296d88397) (ReplayFast.packedGroup 6 0x1b8208ac3f307e2044c08a928d03ee07147e984ed0dc3344c6998d751ae61b84a3c82d91885178e17382d385920a2a08ac3f1022623d465b81f714120454661813f8086046c9688aa90356276208acf35260623144f589850b2e168c2f185e70bbe087408a80a905a6118460592f306060a2c2958043027d32de0f8821b0432085c47a84ed023e0b647d9977304fa584a47ac8f509d928ae3858cc723ed2826089872f29c6023247ac00107e60fc408988f51412085c0e281bf1fa61d3429f850311d6537c364835b196e60e2504c113141123d608983f3000223d47e98a09823a07da47acb6f19660dbc6a148d19fd607da416c91105cd1bc61728f39181606b407846d585ce0f0692192d90c8628ac43d43b19532305c6648ccb0706322a118c1110445044e089844304620004272891d095212ac37397130b3216a4385853f0d2d08c608981fb03de0ec411883f30cb2134430d91a7094e088c924852f2e2508c6089823124924334b8943b18e5e0e84a61870b049a139ca6d80f12b4606bc7d7423183de044c118932b1cf2335c25384df09a627e429a42318e6e5e3426991bb23e507eebf893d90e22504482d86e5247e07ea0c9d4b526421b8c3854113822606c411884e903260ec41f981ef0726103c08b90d68763443408e84e90362383c17081fb0726563413783c0832708c427284e90a7e044c0d8885308c223d41d884430daa1b4cafa9579138e09bc0c94231822606c43788231042e0874416853f10a60e1cb21482d8462085c08981b111a20fcc416839291a342f40fd482d84620624a95811306fe062c1a688d1043a110c1d886f1036207cc09d891d0a9a11a424684791e3a5484416957892132d845048d3291a308c408981b109ce5c6c2d3c2e3072508c608981b1123a169c11886d319ae0a8ca7888532a5642f422183b1027623442a6907f07e64c6c1c948d188f2123423481b1217a110c416d7690cf20d840a097672faa1d544d6951d006a01742e987f3105a573cae893f10e8e1cfc11594568463044c0d888532a56247485e85a708860ec437880150e161cb4372918305461c4c09d83f303de088c11884df091a580c07e85cf0e07096c4684231850a5f543aa8035142600542e789c70ba25d9ca3d951d158a2d843fd87f504de01ec3ae874b11a208c2378c72f29b61c2a2d3c40d2886383a096c11d2179044e1d885a70a9223d448e91b51bc247dc364868f12121c0c9ec907f0de2558485e812d02252426151829d0b42187420889088e07169c6f091f70e12110c0f9813b0d1a1a3c2a491b529e2214c47a85450a7e273c1d893ef0e06138c31a913108c21ea40c94703aee632dc699983928f601143814cb7a3fe32dc5948c89197234bc3709479319e096c60a51ff86de0d8c5a28b7516e62cdc3709479319e096c58b51f793e21c2a6f0c5a70a9223d4368870b198f1b94371893a8b4f47dc2d38713221a4f6488945a7a3ee12344e783b1088607cc0f7813b0b4e00040b081af02be00546638de1049a0e84c2780f51fbe13b26f0c0f127ea13b2663c15f035e05842468cc701e260bcbd38de1123d169e0f983f1139e169a8fbc3b1088647dc0f9813b03de07cc1f889cf0b4e00042a38161035e15040af828b10f6331ca2d93608b4f24743a6977328b2169c15151f7939e0ec4388910d27b21ba4372918323ee1504947891d25fa0a8c83851f7a3ee00040d4891f288641fa8fbc91d0a9a0a8c27490bd20fd479ea0a854c93534c0c71243b1847601441d889a9026662a21d8c05108864d3c1f981f3292a04ec397984f0762138c4afc4e526190ec6a4a872f00a2613c1f894dd2af2460c7e283f30786110c0a08279043a4cac36b835b2396045c27685470a7a1d348c291a3076248e44af43b19966350c6d48b6f29220ec28e5c27b18f10b4ea2c82d30e6d46fe173838d139d46ee008984ea3531b4ca385117a59e445c0fb517b9c0a07da29cc21d0a71458e1c582e6a28f53d490a4dcf9802375c4c18dcea23f089c063930ea22b047c0fa50dfa65a0b9a86ecca301962a527efc2851fbd432e95994a328a542768b9917522ee075c8b750838e26516438541cba912072a83ec1bb26b13ff68968ffca013190c1734ffba3ae1e3a7efc27301e10e761ce92e29f9705dc3c04fb7a6761a527c0c0e70c5e20027b8c73b292d3dbe1ba8fde9ecf08ac041874106ea5f64a504f4181d24abc2d58762876f5b641db89a70c3a56c278ed45927c13c3e9ae8cce9d6b418c84e4e5986de23b2471d73d11c5386676d8e2a9a5f0da41b78c7a99bf52f490a49298b8e4bca48fc1a902c2057c11f8cdf003202c4494891e99bf0a8c15088c72911331e00080152a3248bc9de89f898f309ac0784bb9959e031c5f446658da2123433240738a6601ca535c06501f92906203840319bd26de7b88eb51eed218688092f5235d1bd6787900908de3fea2d8cf6f236211c48e541f5850a07d437a89b7023a0b64430853f09d21394000885308c21ae400080ff11ee48ec01680510b6128261d88d7490c307d437a8387136e000429f8853022e28da043c08710c23a724adc95b096a43724dbc1f50002059a37ac27903ea0474000816705b2247437a82e1022e0e4c83f86bb12fb0a8414e86212b991bd627484e500020b64170826f022e0e4c37a83c092ab))) (q (ReplayFast.packedGroup 6 0x6c70289728ad715ac70283068fab1ba4b13456ba44a07f2169c2db00ed03ce6528c91152a25ac6544077822601dc27284df01e607f40fb959707e6086410d81c1038a0b4c2e6980f2af24cac38591f328b213742b582e725b24ffc304825b0e074bf4bb9456b8a7e0c4e22092630b2e1f52169c11301e607dc0df81c50382086c10c81b703fa0f0c707807709ca005426f83130a7e44a4281932b210647cc09d819505a50c4e08980f303ee07140e0807709ca0054189813b0f9a12b2189c11301e607dc10d81fd07e6383c03b84e5002a137c18985410f9a07ec91f86d50ad6086c10c9579240d1b565b78d6f1b562b547b38d428ad71c2436a4553956e30e46a58d491f022d421a5cd33158a35c474b8d768627044c07981f7043207f41f98e0f00ee139400a84df0f9a07ec91f819505cd0b4e38588eb0db236a468e8c5528822b520ebc8b10b9627ca0cad46b248503ce03b80f3141206548868077022660944b181f904321374272932313b20134a088e110386137c0eb92d928d614fc2a0958d05ae09bcc2992fd20e1075e03b84e51c0a044c0ca98250e221b8c283910d12c607e499189d9009a5b9c94894111c2203cc08981f903864434c12807709be1394ac682e7139e46fc142838b03ae50746d78da91ade31546d58f8115a9075e0eb8a190aa20d2c83084450a16417a0ebc8e5262e0b4cbfa834b0626411482081d7208d0d2e65188ef21250b4e28c88f4832b01dc27283f320120654384873705a601dc26f81f109ca0054894813f02263edc833854c85a701dc26f81f1032a1c2413384e5002a44a47e3813f29b20fcc2a0852d1c4a14d41c985e284cf14c4878419580ee03cc26f84e50e2655e4995870b07e20fcc504904d0dce416c9d384d723f2506caff40f389be4f6a03bc07709064a3403b80f307e2065438586e503f61cbc99595792ad60fcc241811303ee565cac684ed077a000408f81f506b65dcc59a94f328b5072e4ad89cc832b01dc08ac483301d03ce241811303fa529c389407782260454274853d03961044169924900ee445c07987110dca044c0fc81c3143213a400a854511a23f3466340f3822a044c274853d039610441699249222e01dc09d80150a8a12342a383f107e638143e681fb122603ccabc870b2b161b8c13385b30b9e0134a0540f387e6044c08a84e90a7a072c20882d32492445c03b97f50a8e03cc2b5819501d232546a7814d16a503ce079811509d214f42a281cb08220b4c03b867907860d2c0ca822f01d2154c9bb87eb10da151c08984e90a7a10441699249222e0fcc48983f10a8a00543e681fb290a189cb9d45539b8e33042a98dc4869703cc08a84e90a7a15140e583f3022610441699249222e01dc33c854712260fc400a87cd03f60f0cb1d94850c4e225411684150fd621b4b9d8ae515e22bd44578aec81e70454274853d0a8a072c1f9811308220b4c924911700ee04ec1f88e0529be19e42a389131fa60f0cbfa80e1043a03cc0ca963b23260d2c1af869d0ad61c0c44aca572f2e297a381c22d1c7a0bcc573894515dd15ae54995fb14a1065608a84e90a7a15140e583f3022610441699249222e01dc09d94d92c1619e41f883c3017a5fd42a3870312a2256439f8195111215ac1158895064a05349078d56912b0fcc64a862d0d2515ae5928b57064a483a0cac76b0fc6042c084819516aa2d5c5ac8b430ad622524acc2f31aba05345ae49519ab632740a68b5a92271514b0192fd23251c0e117810b27561da43a087eb05e60c9420a42d3822619c438587c72a8208648bd40778396045427480150a8a14f42a381132492445c8da87cd00ee23441e183f303f61d3429182d30e0623ac6d487171b351c0e1e186790b96536434b95970cd61c0c42d42d385a6352242dc22f082a1fa43f288830fb2244c74b885a922734846db82f3289633ea468c7130e2222c42e5890480ef04542a284e9002a1f342a391b5022601dc0fd957b03f907ee08981fa8f9b16842cc8cd7138d07eeabd88d080ef072c16b81150a8a14f42468547091e13a408981fb078601dc291ca9715aa2b5c52a8945156d01de03b8dbb1b62352465c870f1b5101de03b82d39a962d446a18d4523be324a03bc3c30e9a1d0c03b86272f8d01de1e1801508f20b4c1c9948504b603843e6807685a7104416994152ee6521412e91f91c0a06320fdc5450a8e0b5c3a6811303f2443410c94852c0641c20e5c1cb022a13a413789508397045427481cb0e56148c17341cb822a13a44a881150a8e46d429e84e9022626ac20583f312b2148c0fe932303f21c4c88681fb268e1b6437286e3017a54940db82191cea072c4898daf9432331eb0590bf11ca0a9c2589134922732dc663891318ae30b458b8c5302ee10141159420998f2a5c56a8ad714aa2ab456c84f1029a0f3482f4913998e2d145ba89131651331ea488f7c996f161c2c28dae935713a41734115822a13b2489c3cd288123be98b88f508e223bc153913c91eb42fc82e46e184ba0b9a08ac113022a04740fe4115822a09bc27680010dc204541f983f1022623d438486d30726103c7e3811d081e07dcacb8219037e537cb3a811f05b209e4be88fb3122523d627681150e161cbc88a48c59356416c0fb46e18dc213b21a5c25b06951b8608e83f307e2044c0fb81c51fa6) (q (ReplayFast.packedGroup 6 0x328c1b78b608b0706c40b380771d7504463348110895f21ec96c97c528d506260c48356888f111c8c3919e888f111c8ca85112301111e91c850d22fd03de9fc859901ee0bc4223934910bd111e07b927527f21664ab082f1123d03de91681f301ee0b4613c842081ef09e413d922d03da55ac178804b04d603c417380f70bc21f7a07bd4dd2ad63f149fc859b245a09ec13580f105ce17e496c81f30e2607b40e9859905e2012ca5d82d10036261407b898712361cb44a3869b077233a497e8921095e258c2c142d1809652eca6e956b1f8a48b413d826b01e217e40f98713002a0bc405e802b13aa3c0ca2798cb01c2248416892fd215627c467486130e1a52bc2238c97193615b43f74447888e23d4672836516a923d63f78687286d1c367668aa70d0e4732309cceb295e3b341b78a6285a31c4c4b182d11baa2ba4a578d5e8b0745dc8ba916f2282160c8b945f983da0bc402580a913f23c0a2e2c3e71995111e8b79149062246c217acc7d192e0da459542f1aa9a0e8412682f10c260a1414385c501e10bc617282f105ea23d41d0824d088e09ec4b280f0888f0e8412680bd051617e4a9780a50b36111a2fcc1af13550bd6a7382e50c8e0bc439782792a9e0a0c0d88ea90e1a243475884431d8a39a417a85f9054e39f22fcd161074217543cf874b0bf211c4849490d881a102c688890c85e3537408e82f1090a25ce1438fdf29850bc620787ad05e225cc4e6839127b21a524e6d54d05ca42f24d5d4e7081e102c4b992fd1cad0bc61d0824d05e20e84126804b29b60a2c0d781191f5e05a24b9d4e70436102c0f987e092c74e148bc495ba4d63b3a4acc2f319060dac65049519b5a369c68e8cf730f63692490cd11191e0f541f08c848773070c9ef83b8922703c4483d56b051524064d6846b2fa923d639998b72985058e10b821b1f6504be097816291df44041568fc0918b55b44ef48af8aee612a447ca3b27b921e6367854c90b713fc958481f8042004414c89868fab1474490415d864a05722dfc5bf006654da3e1ce9d2a8a030ca65881f27251dce23c8f348edf0b9c20f828a8c6b11d49ed4603808a06bcb8a45e18002057c76045a783e637ba27fc0012601106613d827918f10ef613c827b04d655ac078435f8ee6055a1a5c11f2a550b4e05b8fa683f74f9c8fc41cb9d5207cc0d392f0822747cc010986e81e71cdc2178cd7120d035685480d522fa462a06ac2f306ea325a046c66b20324f5203bc2d301aa1b4c03b84e7301e472c03b84e302260354169853f05ca2254aa09249222e1f54346856b0da21b4c31a89cf0d92139cc078549011a223c73c81fd2646155cabd835b08c22aa416d8daf0f8641c488e8b3481ab01dc16d80770e161c4c1f982d305ca005430091f70506044c3ea86e30ad61b940fd889509c61cbc99586e7118a14fc2a484e7070e09e406a85571f29035638586710e2603cc27f89cd0396035485c8d6e81e71b9c1e180f285a701dc1a5870b0e260fcc2f0828302260b943ea86e30ad62254169904f09c61cbc99586e7118a55e400a84e70c0609e4137835f0a8206b443c986f1eca1c2c37386d90e260f0c20c80f38f8603cc79d83bd28b5106627f89cd039603546d58cf71a3a350c6d287410ede10621afc5e106961c2c03b82e504de1c4c1f981130faa1b8c2b5932b09ce0e4c2d3835e8bc3044c03b82e50faa0d2c389870b0dc615ac169904f26560fcc2f0959706b6216c13d870300ee139c9c188ee90b7044c03b82e50faa0d2c389870b0dc615ac99585e105a6413c271872f0dce23141f984e70cb62394acb835b036a4bf4457885b027637cc6b748e5877a3cd407848af82ca216e2e697728bc3044c03b82e506961c4c385889509c61cbc99586e7118a0fccabc82d309ce155c0f8813f181608744f593db01e261bc47585a70bc21bc6514919302ca35ba2d3c18b030615321a5c2d30faa01dc27384e305ca044cc07885b0696273c378834b00ee0b9400a811303fa4c8c9ec85572dce169c9488900869722bc42d807709ce603c16987d509c60b94089834b0de31c2447281f714121bc2472c1c51fa634846db8da31a962b6c62d828f290650a41c446f180ee139cc0782d309c60b9408981f7027e155c60585a703061bc21a5c07705ca22c4457836109ce603c33c84e3022607f499193d9221a155c4ec85a72226118c021854111ca0d2a457c2e300ed1f0e3e18ca290b701dc273980f022622bc477906710b523be03b82e5002a139c0898095012224c44b98a09027d216e457854100ee0b8c273980f0cf2138c172811311de216c0fe8a23264a155c1b084610695216e03b82e309c60b4c457854109ce44941728113112a550492486790faa0f0c9b087c322ce441442d87e5155a2b64baf8a8091df01dc271811305ca22542a095412492445c273980f05a604ec2ab8a0911ca1c240f886f091cb01dc273980f09c6044c17288950a82550492491170276282416987d529a60054388910d14321b940eb8cc6915f22bc2d3c07705ca155c2738aa90a9a044c44a980f05a6005427188b10f9a118c96293ef2ed638942d3826901e122be03b84e70a9a0b8c08982e5112a603c16987d509c607f40fb9597043607147e996d929be5dac45783930d6a3cfc71248af8e9a472cbb9434b94220d2a44ac0150026) (ReplayFast.packedGroup 6 0x13c09b490f809e243a713c04f2671388602792d08d8f013c363485f809e217a39bc04f0e6d088e02782229c37013c7104231809e08c270cd1e91ce2439a261d7d500ba130a70bcbe91a323654567919b189d3856187916c8c1b14643064e13a62a383e02793070cd9380618683252092410423590429be3089c0a38083291a447a6f1c30d064a4122697c32721293456027914300424e8a654ca9519562ec4643919b182532061f2815120c92df60638be6967329fc0638b9e90df089c437481d9592361c68a8d850706311a2d5c62d26d616ac40e8867106e598c3274b3784564f8a590c22d2e552826117862d26d1237e027885301fa3c0a414c2e106fe20a463d807711be2efa414c077071620a45948b0511bf0f941c5816707c62792414c38b071a20a4179807714122fda414c82919720e2c03b8a09166d20a646f8b2110512cde46f8bf516422eca46fc22b044a01dc5374829952e0e2c03b8bb301b6059c41488de96431a840ba873f2d8a01dc1c58bef1413059c1f2814713cb107c83249d786ea5c5a4d9c22704522d440008ab693472ca41b18b3692e734bcc1c495b809e275a47ec1d302ce0f8cb46869521290f8e0e9882916de0f8c5944829828e052465947d180260bec8d241938e161b9c0c94735899e386a399c04f0a561f1a397c04f2225183628b9094882301dc06d41f5809e07d2206ca0f00022c0c0668b60881751bc64883df17610e8680891cd055a43ba185c31f06160c8480a42f7812206d2178ce0f0dfd0a96115860d0f0109460278f10814717544ad4085812202544d0404f87420934128804f054a0a2c04280a327050a9605185cd0109013e13c82f1009d086e9b388fc809f013c05192630109013e04280a30022103420884410b320a9439a808500a6013c397821b0e66102c0fb89a320fd0bc6051980f0109094604280a329e5034e0cb81db02ad02964d98b3916f9028e2418084813b2824b9388288127024404a802a810b385c049808505063802049cea505ee027404980d3014a3b1204ec09d05e2028a052c0bd1cd2454c0d78e51064a1f4428c8ef08147028c73480a5064e38ba052c3a10baa3b1405280a31cd20274020885105e21e747178e1324aa0ce4128409392e60bdc1d0824d01260a2a207c5b928190d2e429952a812725cc207840b25fa428405180bd0126535c429834a85ef02140498973081e102c13d8279083237c4a61800119524bf4a6b94d9214102164b98ec50742103c20582f704f21064a6180ff00022794042808f0d724bf47524085a986000407f827907423a846408ca91c9a0214590875d1d1e1fec6f192851df932a6207840b29ba428497e4b2187420ce42078197061e2c824f2c2f70832530c4b98ec513ca047471349e5800203fc13c83a1081e102c04786b925fa047470a42f79d8a00d44b983a1081e102c72d89e5014a028c734809d05e2389c7178e1308e20c6c17b92a727ca3a0c70a49e592e60e847628079049a103c2058ef913ca03fc000808f0d720e4c14549e59d8a25cc72d80931df2279403c83a1049a10443b749e5874211c401a86471cae032c4f24c81896e3bb263ac48f1f5d034e4b98e40811f016c01a85b90baa11c404740939c2e320413d82790832530c07f8ec50742024c0528e0118ea00d402d847101a5024e20684111d6232a4049951f1db5320670c8c811cd1386604e82f11c55385e4b98ef899530e8470098c71d4931d61d08e371d25028e05182f1013925ce4b9827d1cd125ce4b98e9d07421034207840b048632a40518e2f1c2e0294709831b050a31d470a4ca992e632061568eb092e709f4734897301fe32a414282871d3a3b141d0840d081e104471582a91c023a9473f951f053a0a7c70c801900425824640846908da3a4cc178ed3061a1b44a5f87d11dfe14447734e9d817a0bc413e809c9d2f14acaa04de78d7a3a7245cc1971171242681282a72071077e484814717bd07660ec90651f4a077c8464429885204a46f34e7d899e4b12344c43b0fea1d2c3fb88650d1216449824e5788e261f20ecce5703ba07648054e579fd2076c8e248dd82522372043c46f00ba021a3f8cf271ea23e443f88f74843f3fb410f42aba27a0aac8074b43ad9a2d0a71ad57f0e764b5a29cd8712db2413cb6685390e6d384631782c09c1f1c548ac425184a2002412c4de1920a1c426e2c0b301ea12aa6dec9752ecd34460e98dee99f7047407b4af18e622bc20b1c21902c513fe17884fe83970bc40e542218ade41f20cac0fb0329025e110809699d70bc4a21499785e2265a216c2f1085933364aa8ccc998f0bc49434ca9850e3f7a29cc7310a71323e1f79404990b10cc75a42cf80da0b3a63ec2f1252914d63998534827b103c09e4c79a7663d725a1c40b26612bc63998f4295db0bc497844c58e5a131245cc32911712ab671a9502954f1b9c3854a238e7e1cec6cc4a09844a089c1148a5093e7400c4f990950a1e401a4f9c50d0a363e7a4ead02113aa409c28790e493ab143428d901e939b4b2c15e49ab9886466c6ba492f8b4624ba4b2cc551b5236b49ae8d1c923f247c3a1873d1b79247e6a4873b1a99243654a80c7176123d602694d48fbf0b942ab470d809a4a82045c0771bdd0076959801d276e022a309c05d2a1a532a2fccadb14aa2adc7338ad68bc3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3be248dd7532cee140a250ca0101e1117660b845f1c9a070c97541958a8e15040ca821909ae305a0cac5470a821cd40af80770002117411181f713d626140fc82331d6a05fc27184d5119a3be40ca856309423bfa22ec5470a8201dc0e181c508ba117c9758e4c88bb057c10b85470a8201dc0e181c51dfe01ac0da8361001e498c73f87350a92138c22e8df711d6246c0b081c912a1246e2a3800f24c604ec1c2893088bb151c2a080770386071477f845d09aa138c0af821700d606d41b0800f24c639fc39a887b0a92000400a891b0b663b1471588eb184e24c409d89509263150473f8547001e498c0af88eb06c2152403b80011dda3a144a88a1907162c6c90d8d2905e63fec665491b89aa057c10b85470a8201dc0e181c51dfe01ac0da85490b364ba41c28efc82c3151c2a480011845057e2a385410a92000400a81af03620584bc7815f043207144988e7f123621ec078887b03de10840e281c303da01dc34a873509da13547a1818902765a34691909d238e47048d8850b19b9246e0d8815f03de108400081c303da151cbc781af0a82152403b86330276057c0e280010a9215040d78161002a24c410c891b1f2918ce34a968d26c2348c8dc415f988e15042a38c5f0b423a940b0815f13f2231c000801501ea5e3c0d881af0352152403b84ed01e218cc7508f1118a9317e00080150a82057c0b089f91b8a311c46380f50a8e5e3c0d881af0352152403b84ed01e223947508c5598161a5432d813b2d1a13349b04c4782be0584000801513f203d42a39026987b08bcbd94c2f9966333c6648cbf195a325a4adc001002a0254048895a984735bc6a18dab1b523fec56a4b1b9636325a60bc98508c12c6e6af8d571ab23434c3d8ce4950701dc34a41a198ce2c6c0d08a83203230f25d1d2790fb92a0e6118c671636068460b8361188e273c5d1814702ce401c54183e520ca0fbc61781b9223e020c62f4c47984606841b08c671636401c5418c6905c631946318421108e305c1e18c2f0dbe151462380832086032c62a504382121d943d98877056e0c9c3c44c639746401c5418c671636031c06d8c1702ce58e20d0cc230342317e2a28c468343068463480771746305c62f9007150603a4633945f1635068662f8c631846319c58d9007150608ac0748c47010606848214c63a00e2a0c0748c67163608ac2738c5518ca18b439d869298bf317c62a8c671636401c5418c2309be311c041853f18c63f2c3bf87693179410e29f8c6298cf1524611cc2309ce31948208b1b1846319c26f8c5e98cf401c541822b18ce1cfc074862d0d263152820c547184537c611386929847401c6118df1204f0b8c2764df19846319c61e8c550e82401c541822f18be03a4813841d0fda1dac065810a8a9f26142a74c239846138c6324c23988e410461e8c670bea308c21090452086318c8038a83174610841e18c170c9a21ac3be8df10a825072822cc1707da0fcc6178c692d061b7c8584c23a00e2a0c1bf838b184649c458d504398ce1a7c2fa873f0842410c1f78c690c9a5a0cae450439746401c54180c70786089c60b85f50e7e30bc0dc8c550c9a21ac438886911061e343d994a503c20cc49b25041a00e2a0c6238c671ff6409e1b88c16a04312549bf500785b2401a4a8c9511965401e810900700022c6c11682e518ca5e642728c5ea043401c1ec8c16a03f1cdc3738edaa0330dbc60b500987c25dba7c7cccb1f1e374a803c2e105b230f27d4c8ef1f5117b6a0885ed1bc1400e16582e69feb0c34193916c9e1b190417347bd9e1a1ef484a831922d91ef618d87bc978b01dc0b346418c822f127f6d2b9074606e45fe4e63af0e00cc7314fdf9532332c64b9795197d14e61f2814720c9013e02785389fa7013c94d4111809e0442781c04f1e05223e027888e9f4f013c7d34fcd809e433a42dc04f10b507ee02781fa85a7013c16943b7809e0eda7e3c04f27b93d960278f6483af013c0eb4fb7809e3eda079c04f01e5099e02782669f87013c923413f809e04fa089c04f02250f0602783c09e3b013c78e48f7809e23da10fc04f043d136e02784da8ccb013c3324943809e250a35dc04f0d75230602788c09ceb013c73a4fc1809e4cda7d9c04f225d126602784989f3f013c99e4f9b809e4be2077c04f01dd0d2602783489f2b013c7e14c0f809e303a7bec04f283d3d8e02793728abb013c2ae4f5d809e3d8a7a9c04f1fe93d160278f449ea3013c7cd4c79809e31e27a1c04f230539e60278e789e7f013c9a34f39809e416a788c04f27f9276602789d8898b013c2624eff809e480a77ec04f25913be60278f5c9de3013c8f947c5809e1f12776c04f23f13b9e027914e979b013c5e64edb809e4482769c04f23c93b360278fb29d8b013c84f49fb809e27ea75ac04f21e127ae02789ea9d63013c8794ea9809e3f1a752c04f1ea528de0278a3693f3013c4fc49e1809e2782518c04f146128fe0278a3e945b013c5164ea1809e48ba4cac04f1329232e02788ca930b013c4c2442f809e10ba74ec04f2bbd302e0278c0a9d27013cb214e8f809e49a2119c04f04653a0e02796d89cff013cba84e69809e562a72dc04f2b41395e02796e68cdb013c3364e51809e5fba726c04f2fa1390602790c89c6f013ca174e2f809e56923e3c04f0f8d38ae0279402826f) (q (ReplayFast.packedGroup 6 0x28224fc27f0b7238b401d846b0de210e224ec09b050209fc725850b1bf2391a050cedd050238b40508e2d093a127c3fe87f30922127413f809b0b0a14642898ee109fa3bbc33284b300ee5e8c2a0973917e513f624e827f013616e4a8e98811bf611a42358ed10a563a2c26b8732896719a42e18665091a1b449b686e71ed2396c296865489230a04729448188d63bea140c281092204fc240809b0966150466982390282026c33c87210416081438d858719a63694c0c8db5276e347cb4444b389021272140c491027e0004716854105011246240809b0b1216142c3849109be12746ce84fd1b3d127613f849d1c591246240827f1c5a124424ec4b3096e3b5a248c4910b1235b427285851ae6161c6b884811c5a026c24e8a0e892312040a0809b0b12161c248851109ca13f46ce451182821244240809b0b0e144427e8b708a2305042488205041e084c2e3858715ae120404d84fd82ce12769f7853f0d2912462c48585040a083c1098d9f16e613942e38ad8890310f424084e309be124427281410136081410782130b0e127403b86950a7e35c45b885c715ad127621e848109c6137c0b38491813619e439387250e36161c2a085491ae236c4bc98db2890310f42c485870902059c2a08d9c8903026c03b813f30b64302227d297027e214a21ec27f1c5a12dc779442d8136170c77d84711c05023604692588143394c77980a11db90a2628797fa850316142c38c05196e0324575427f81ba3b1a053c44f014e37fa0e5c663025613f207bc46b0de255da06ec115013716242c28f010ab6026c06e80f71c1255ac24484871c1a38a46f498030f3a1d1c41280c31c3a11d49318441001e165c23284fb0a56388a07bc44301350376775809a814f16242c3961e81373b1c04d89311e01026e04d894b1e023b1c2de803510ea029c07b8e6b1de6601476e84b1087a03743fd87a50b7d037678085bd087a1fdc42685850afe3a9c37d81cb1d65029e763809b1e02394c06e88d30ffa209476a980110ea16242c28ef31dd222542958edd0962029c24e8cb71d02185c9bf957a81bb3b1c04d80351e0216f43ce87f3112610f421d846908da26c47358ed51de6026c7638079129612c477d827f1dba09cc0788de481373b1c4a58f0110ea026c28b85110db637ec770952b0c060196033806518f9026e7798875085a380c780894b01363bec13b8e73008616f41448ea701ba3b543a788030f4a55bc1408e6a81bb12444a5806b23aa120204dc0431e0200fc00a80dd1daa123c035809b031e06ac0d98e571d4e00ac194865302423ba43ed870712a110b643a8e53085a380a4a8c4b11db9252e2ad811d1c59234e236845125321f5243ac55b1c59202605780ad10111d3e2c485872a151a2608f95428ab721d43448ec70b9a39ac780858929ee5e3c2449263090e01242cd8e531df6004c7018ee9262a600c295879d30ca3b52050c0a10b12161425a97f90ab51a2678085bd10ea252c76a874f1dd21c1c76e89310d111d3e780851130021d3c3fb88d31de5252e4a58efb1e023bcc46987f30e8e11441438e02929700ec4a58f0090eb21d42418ec690eb21d423c8f0100763b544a5c0dd1263145c7794875891a3bea404ce7b014e3ae22adc585096a5ff2118c4d30ab608c2344c4b3093e2024a7f465f8b7a1a22329d8010cbe209443a8652912b11e4383c52b0e69037623580dd0de34a6422746db8a2e1474725464188d6113a319c6f3271511462c4858700ba11b422842d381660b4a2e3c083166e4f5c0cd43418a7e352a177c2ef0db651120e0c6211d1d065614f8b431d0616842d481832061057eaf790d2827f00042a3815f032a24c409f84e303823bac24392630882565c0fe81b50022166425692430525070609f84e3000215042a38931123606540af854900ee22540e0869511d60d0431984a10c720c0416e9243226e2c6c97985c714210b7695d85a105b918e60e183ed03f112860d584a08c67060c0e484a19cae4a421a0c15f000215042a38931123601dc2a481c10d2a23ac09f84e3032a07dcacb863f04320d047ca895b03910d06921813b12c9070603b815f03825f240fe41c182be07040c18e572522419a0e0c13f09c600042a48541032a24c40e082e685bb4aec5218f38838303ec921805f25763ce43208a42827f00042a384ed05b6057c03b81c103ee07f40e1834102be0704acb81f7027e256c99341c18a8e4f6c16e81f10382070c10b893102be445c0008541123606542a4807713b24a4414e804d264a0d8425081c90e0e23ac6d7895089430004319892114310b7609f893102be445c000854709da150448d81950a9201dc4f08233133603c42508b1120f20b8c47586f0827f057c0008219043a280c0fb8f6502be280c10c81f7043a151cc47800109da1504498891b032a152403b82dd0c7204fc70289d9036a01341e1869507ee23ac3828c2f12960d244a6491b9cfe3cfc26c84ed0c72246a498c15f0a8200040e29699182e24c40d682331cae308c44a8ef89847158c26994389263057cb4c8c17304a151c0e2988f032a150403b8001027e381477c94a32f6224c260bc72d2b6a4e2a498c0011c0a0c042a089310a921a542a385650ac623ac48b88f509c60b5c58dc695208244dc4a58c8b1e1e332a498ce0507ee43dca51937f2f12) (ReplayFast.packedGroup 6 0xf04079807707460fd417d94c105de19ac1d4870904820e042e5925304d61064008963705ce5504976827525b20e5a1c0c3c100ee0e8ca60838105de03cc33583a90822046c1a9835108024b6427182e688031004078848f2b82088c71082db01f9104632c82e726b6190c200d41509d90f0603b83a307ea03cc33583a9068e0d2432c91a704450e8e20f866b2cda006c010801307de62441c0841101e60904128986d05620e8c1a882c92e6a046a1d1c24b286258dc8f3438185de104403b80f30cd6060c1d183ef2cda0e04a7898910026008412897b1049661b415897ad091e09c417182d702766224bea9767135a11ac6898ac513562f7a1d1c0f30a920bbc20880770cd60ea4a6083f505f651c42e185cb07460f0408d86b506a243dc20080f1091e2784215986d0276264c9b0440185ce261c04a828a87831cc432c9003272d0e8e1a482330cb2469a1cbc8db0c4903ce335830501e60a2608b825081e719ac1d48411060a008495982ef0026538412580f31e520fbc1d387ad0e125f546428289085e0e5a144c66b060a006c010828923e90e5e65d97670d2e16d4384811b1f6e0d1429089ad08d6174c21c87f30e8e53243aa848f0a823eba1a2c5311df903ce3358305004253841f783a721961c2412080f309be138c1e082e681e712b4acf859901e50cce5858b0106e22bf2177c66b05de0ccc18342ef85de0cce009925a85df0fbc2e4866b04820bbc41682ef0cd60c141f783a70b920ea43848241225a046c790969d06a23e640b6986d0c7a0b9a177c66b060a17243848241121644b43e68f2085130b3414491a685630b1414e42898c6e03f2140c44520c909fe32c873684ef0b9400a890a84eb0ae4199891084db0044ac7424f858e5b32001c00305dd08f600194648463000c8e742158006595a091c0030245084e0019462841f000c42c420b80061e42102c003042907ee00187528397000c3ca415d80061ca20adc00310ad046e3848736821f140c200850081ef019ca2840ddabfe026e26b8222811b24f41048396801701dcc05400783e207ea001c09b000e170c00185df0da211f471d40098a621cd2001c0031da9001e0018ed502b6037404680f700f2046c23c810f00123bbc772800b000e072c76c4007800e03dc751815d1c9e012c03c809b049e3a4421693d50a9251c2005c00902b63b9407b80dd011a3bbc285811b00f211e40e58d6f09623b62004c10f08f2056c06e808d01ee01e408d81cb1de611c401a85890b0a161c774850b112625a43f987fb0fea1ff4412875d0e9613dc27a800b0012164c2c8808909464c141b98e9a839761cc145410f88f2056c06e80f70236001c2c485850b0e399472f8e6108e2043c2858e31009635ec4ed8d831b0a116c26790c682b7023407b80790236072a06ec08d01ee01e408d80dd1d7e056c75e81cb92da0a2a0adc0dd1d8603dc08d8e5d0b76023474c81551c7e056c0988e89061a072ca83978682b7037471f808d1d32046c72e800702b60c7c9518eaa82b7037471f800700963b0c07b811b1cba023403c97870f3a1ff4404823c82ab0c940cb81290a1e531a046c08d1d8e037600380dd0135023677d809b0b061b4c07b847102aa3ba40878e4b0a1602320aac479000e026c2c485870a563a5c6be854d00260084272813f01ad03de07b8e028237026ca6c800681b3029c06c410f8a264bfc44940d98236036409f946081bb172423a927c81b311ec0358aa8811b026c2c2858711261fcc92a882509ee072c0908e392cd20cdc1a2808c80cb0194a2840a18086046c05380d88007026c00186693156028406e84811d8d000e0018ee88143000c77480dd01423b1a07bc0f7000d028600380a101ef046c07ac48f019f4a44053c0a901563e9a050c0cf0142026c33480070d2e1b4c3688ea3014e37fc40180350eba4e4ca93818f1c9e012ca5d40cf8142026c33485b90ba619043a3885d1d0e1a5a050c09b0b6a167c2e185cb0142033c3a78641014e39b473280f72b5209d43fd86671d45033e00387470fe656a443e98811bda38c42478cc70c06019408740a1819e028476e40cf89623bca050c09b0b3219a400392bb04624b12001c00701364d5c0018ec6811b3b3c71940038006142c28984ef011a072c41387ff019d02362258e4b000e026c2c485850b0e012c74682410f5a04c4a78808d1c4a528c07a8dc28007000c3f98747104a5fec0674003813616142c380a12ff613dc27a80030242163c32e843b08d611b40aa98ab1bfd0556ad18e528143209c3ff80a1019f19043a780cf050e03de0038e4f1cda046caa140cf88a2380a050c8270ffe114470180f7104e1ffc3a7882f0f4a0284736826d04ea399475185c12add02863a782771ce5001e21e8e2d04fe00ec2c28ef3096e001c24881db0b02212442688250fee0a2421b846901423b543838ee8800f0a047298e2d04fe12dc01d87270e4216242c2820b040a083c109858703b61604424884f109a1ebc3a387770ec21fdc228874f13124fb421b858d0b16115c0038009019e056c0aa810d0ece1d8c3b2877d25961f643d9878105820c3c19083a3052e0ac221ec27f093a14642898ee109663b4427e8eef087a127a27ec27f093a14642898ee11bf2026a24ec28104fe38b472584b70a16391c2598e43093e127472744b3912a))) (q (ReplayFast.packedGroup 6 0x48dc87547258c5e039c59f93cd057d1c8633580f30d311a462ef86908e371af432f47079bea224a0fec1fd1e36127237dc00122c50c1e010881f060d1bc60b3905908f711ec5b246eda5de127236dc1672b0a4162368c6952d0a42520b4c323064242520a2c18f024205140b4905885bf415416f914c8d2311f4aff468b888e3fd47c241ef83de088a339c4df1b8119a611780e912ce4eaa01fc041227d00f601f803d2bd1198e06594008c4b4dec96791928b431684c354107a02e0b5c3318625176e0b6454e80c705ae32741ef8b2d202e334412d86ad319e041ca0b94c10ccf556c0b39064820f190c66081070a8a32aa312c2d9165a405c66882d7193a2a7433386690c4a32aa334c177010623b41f0807719b5199e16b8a9d202e33445968177193a08b412d92bd00ee0bcc35698cf0f26189409a8cab01063d04660864325b244b407786f31cd1189616b90170c4a19962a282f28cc71894179465da56e2cda32ac0c9295d194e3a0873d1bbd154e2a98d328c833e9481282a9207118f65c98d9501062bd22acc4ad0ab21bbc452463786620e048d146359fba3f6c7f183c11f5918966658c9d165a46cc668461da2c2423a301c3010ce60c122edc737075639a2200c4012442146c84345c39c820a2a2dcd1fb243a11bc7c144779d622762197c32f20490c4e23b93db0625167e195832d21290c4e23b978f062660742cf85b92442170c9c18f828b8717348719005210e146c0ed833113621e8c3ba875f02ae232490684b5118603fc04190dc8b7311dc024459f862611dc0249218862711dc29583128b2702e4377805e8a6f4edc29b92b48b230b9c139863c8b1f0e2c0b3458d8dda3a3a2c5cb97163a4d745a54589876a0a8a2c3c65b122916161d387bc8b031a1c84a457f8d96046c346868f1221156e01d803500823c12240c48107023c62240cf2d2b3a3c5223dc47b09022c0a290d5ff000d14460bb96648a070054515409983720a3c04c450187da521a27ec28303e913ee24e89b316a20fac27d93f30e3e4ea227dc57b16dd128e32d8912893f05dc11580831e81127624f8bd309f62c1424e84a317e200045378bef0e1e2eca27dc4a3093a2fc48d98bee893f128c24e8bf10d72127c5828bb305c229bc11582e317ea1cfcb638bee893b13ec1728a6f0a7a2f7c251849d17a615047b38b0489f712745e984a30a822c141ba8741045a107429e8bdf23ae2fd224ed8110a7a2f7c25184fb160a0b8c5fa8f81093913ee25186b9093d12ce2ac811289472fdc25182e514de1524582822b09ce2f7c041853f17e205dc1728a6f09c63d045f644a397ee128c2a48b0517ea12cc5e984fb17ea13a45ef8549160a12cc5e98a450fda208429f8bf105b213945d098d517d9128e5fb8bf514de128c2a48b0509662f4c29f8bf102ee0a9427dc36f176512ce2a48b0509662fe4170838d05ae29bc2108ba107de039c5e4828f25c61efc2a2876b166e2f7a27bd33331a9127e1718bf70a8e127a178c73b09ea220c17886c111321c8c9b744f58e7621ac44b982889670b5c1708ba114de039c317957f10e21dac2a48b05166e128e2a28bde893f127c5ef8bf50bea1cfc00082d714de2e8407397c32f7221ac126888311b22fc48ad95d3177d127e5fa8bdf093e2c1400082d714de2e8407397c32f7221ac433824d11064b2c97184a3051e2f22251c49f160a0d8421085f50e7e0fbc5d98bf906ce1a045df94a522b62fc224fc2e105ae29bc7c08ba0893b0b5c5d044918a0a58dc959448182920544593447b829205345d8445d8a1a54e222dc11b075e28fa1bdc0512fd601dc0b541c18aca05b4c24893881eb070449d40df89ca0b6408e82e52d7e09f42ed86450c3a5bcc17080df0e5a189c143844101ea01dc9c5813b0a7e5bfc8618d791aea35cc6b786dd0ada3864bcd8e3481eb0474172827d0bb6191430e907f05ca1cb4b7982e10da21a4204dc54909ce0b9477580f501b61f7c16d865b0cb20b8c20c8457013601dc23d979d05ca3bac06d82db017a116c27189171431026e23d80bd0136196c16d82e501b603d477584e705c610643ef865908ae0f0c0f9845d1c0a1ae432384e30a7e245c7b2818d066e0e1c1bd447b85ca026c775865b01ea284222ec2e51422116e6998ac518864ebc39e80771af10deebb497f52c16464c192956f0f421e7c3eb874b06f617f40cb8f8c88af44b4516881305151146036942c887b612413440d9a79a0e2204dc47905ca03642218065087a07b422880f110f63cd4299809a88a30b940d890bc887b216c06cc0d905ca381206cc7df01b210f417280db05b60e1c1c881f100e6026c605443d85ca0364369871301b614fc21e40d985ca11e406c863501e214fc43d443d88f2138cc12845c886f2f3473e442d8e9a40fa215c73712723bc2032c99700ca53aa094c12923c510460199760878300f41e044018a1a143c84a43c193621e8c3ba879d104a0cc434584fb0aea4a021d1d0b5290e24821cbc04315524aac7104381864a34ba1a9c35504450bee86c90d108da3cda177c24f1cd20084158825085132cdc40b967e84831aec8fa41df89aa5bfa079c24101e619ac1d4870907860b8408f8289023a045ca6f822307e2062c1a99541023613a417288d5132a05bc00082e509ca4f24c07813b1422248c0ef8b608483) (q (ReplayFast.packedGroup 6 0x1d0c32940df89d2037a158c0b105611046020841090eb08944d947d180421f4242cc22d13ad215e10c8fb28933086424c4445890e1114859485584762342309c14112c11096212861283af08ec0eb484f9ffa1cda426c21911d121265e68fd08abb157470d4111843a04422c2c58513bd20be4a683510bb520b618883292029209e84a916d061e1ef2412c825211641bc2859084904b5eac28c98b0903f6394bb945d3883e3f72108c41f04223fd42e98fba9013031c54b47f7819a1bb2325c0cb019a29d22cec51511b915d62bb84fba3a65dba152c08331ae083415244f7980e228c60142bb893a15d46dc8dac84070aec24e401789ea12741018b61002e2de40868b7509be13a45b68a550c5a03a4a1a44f584062d8427a8b5105ae13a458b8a55002e2de40868b7504062d8426f8b6d0c5a13d45a8957f10d221dc43392cb16de1cec9ae92e3168a0a342ce884716e60e34b4697e689eb080c5b0810d16ea005c5bc83e109ea295438b84df16d913d610184e916c1080e00b8b79021a2dd410184f505c20e3416b8a5508422c5c31780e726ba50d45a283ed093913d627b801716f204345ba8b6f0e7613d227bc01716f20f9c5944203802e2de40868b7516de1cec5a884fb07c2080c27acb770cfe17d427a88830d7e1c74391864b0dfd0f8e4bd81ff1331080e1f18a5509ca2db400b8b7907c204345ba862d2afe5dbc438820310424dac29f8b7087c7005c5bc83e1021a2dd45b784690e7608bc3ee87172f8e1f9c5b6871f0c4e18bc43b94550dfe2c5c2b685170a1a03ec5b9853f038a386cc4791e2802f2dbc00b8077093a0f8c2b784f68c23031c9ca43e380ee127400b83e3037613de5538b7287c713dc5a8810d16ea01dc24e95ab0fda1e344d98b6f25ce2ca200bc4f716a204345ba8b2907b201dc24e93790fda1e344d9867911e62dbc0b383e328da41945b980f307ea4dfc7c398710172188c2b4801702362ddc3a6869d1c7915ae24e81670fed13de0868829139e12741708a5516ea10841f782d7168a466c58b42bb82ce0aea20cd5130ad50e260a28762821b0b8c014c02909c62db2014cb5100522ddc3a0865b05ca295411784c101d2043421683611bfa1fb43f288212596106423485cd0c2230f403c80bd05b60e249a5828d0896516a086c10d0833139c5b0410d85ca29540748b5100522ddc3a0865b045e1064225893d093a01dc5bc8b6f0fba19fc3f6876b021a01e434a84cc88330b9452a80e909822d440148b770e8224f424e807716f21f743f6882105b64d2a014c2e514aa138c5b680e90136139c5b084f70cb62d44117841916521734404802905b62de4a5987ed0fca2084965934b071211bc146976688330b9452a84e316da03a404d84e716c213dc5a8822f1652202403c802916f252cc3f687e510424b2c16d841907124d2c146844b218500a61728a55045e01dc24e83db00521fb43b58817818e042a404c0e9045e4abcc6b876916f21fac03b841507b6127227bc4e709c62d841b0853f16e21ffc5a882db16da113458b934b09ee208c03c87c131c203c227bc2e514aa138c22a84f716d90e2652a8b1707122db2216c48305b6121c25188091dd655ac17183130ffe498cbc78441301e1534007842d0b2e09a47838aa72d320ffa404c4e72f1e285422047ff890616e23fec7552ee6065c32047f787c641622dcc53f24c6004c220859b262a53ccc07804927063bac2e6978f006e0c4c35c87f7244248748cc85b923f61f34b2447f7a1aa438479989d51ded1fd67898f37055a3db23f9c021015a261a3efc0e72b5a4eac3edc7630e324e023ebc5c923511f568ed8b9706e22cc23e6c329064e40923d6d61723b62cb41b88b928f2b08bc1158b5a8f234cbc35795128eef1ddc6738c9d06ce359a3bbcd0313751d864e687628ebf106c9bb86528aeb15ec2ba8da68e8b08a41178a668e0f60e44b989a28cc32c2c1b78bda8553402c15491388c4315240b345d386223eaa00bc7090d1e005a2dec72b1e3e3d0c1ad4439adc23d12215c4d1085506962ad8deb1e5e00bc7d840f7834a03da01bd22b190a121c01b4423a6c60ffa01bd0631f6200dc80d440f8ba6103a15dc3e320c908de0088019123a24da0a2d2cb0fb2026209bcc7919d1049e3568926824705dc00f41039c1e141a04fd677026d011e6518b6106ca33b201dc12f121d00b67f097730076468c023956b0496537413e826b230a004c016905921fe4b0c7b091a10846016c238809f24aa3b3c19b9669224654fc0939144813f1d5c21c403b807618848c2403b8ebe5dcc2118433007616f413e8f6122464684b098237013e040c82c93b100a2198413583370f5643fc3ad805b0e0e02240a287508207448c04f82372ee609f4219875f2c2646847b0803b08461f543f987fb0fea49543ae874b04d643fc97a805b1d9e24d415d87452a36040c0914661aee64ec419b826b1d9e43fa2dec75f2ee6451413e8661224608dc7b085bd007610cc21197732342584c13590ff25ea016c2ea82910f3621543ae84398fe6546c06584388ebf09ecbb94621aad65dca2c4c6210b111d4e17582308d8b225c44c888310da1b1439193108c931cec340875f2d6e192438e87528ebf1a04391871f110244ca3a9d2df0dfd1d3e0dc94488e674194b858325061e4292394d1c90e4f) (ReplayFast.packedGroup 6 0x1ecc15a828d051e349c423913b06fe0e341748cff2cb2374a068c4e909fa14fc476800117060b846ad88cf1baa1cf46e5817704362c240a08161045a401c15c89531b9a6094b4c83f701a223ca27ec2e11ab6361c0008b831ba613f47338dca89fb00045c18dd3119e37541708d5b0e7a08b44768d87200e10743f487ed0efa220c41084fd19fe5904590846f2782242a27ec911119e58dc34a84fc9223233c6ea88ed05c2356c39e8001170608b420e87e52596401c1269313121713946e048ed800223b2467c00117060b846ad88cf121521e6298887892170b846ad807717fe332c1ed8001170608b40b084150fd21fb43be878d019a578247ec16716124162479cccd21ed23b65c182e11ab6233e1b78cca8e2b1c54c13486f84da237a416c13f24b1209e9bf938b07e914ae295845e901b22943fbc1a72da11b5603b94128da301ac4a14481975a1ba485a446d8dee1b420afc36109020e040af8329203a11b480d46b182ce274482c41c186e61ac20b0c1611ade15140b08d6f09d2070422486d5101a209c416977d1a8636a40b08d6f15aa4d14bca87f6905b20a42b5482782c2151c6b7480d83821274224880d1a8623f434a968d0716468a406c1c1093a1b546d4844902c235bc406977683831b546d481611ade07046a184f500ee08b46d683e12ede203631687f789be366a0e0c1c10daa01dc3fb82d712c91fde6d683ed19661a54b4683e72399070636a838d05ae273c0e044498892350c3fb82e31b511fde2248d430fee000456a82d7034220344679419093a0fbc8cd8d1c901b0684317800115aa039c6d69435027e12723fbc7f71b5605842a28d6e8fef005c1b98cb28893112456a80010fee005a224c4491b521b560b084e71add11260b08d6f0892127409f801706ea15146d544498e8608bc0b08d6f272256ac063893d07be1fb4104878d03c2065c2a3801682c311a42248da9101a350c3a1882715aa08bc43786d5027e12749a29391105a56ac49e80790fda08243c681e1028205848338cdc90df152400b880d1a86209c56a8083089236a43a1886f27221272437c0771b5a209c56a84491b5220346a18cb306de0a92416c80d1a865df41f080771b59209e2248da9200e18bc0008017101a350c3a1882700ee1274bbe975d0bea36ac29f8da502ee5a9c6594827901a350c0008017045a11246d490070c5e40246d6480d901a0b8456a480d889236a416b81a101ce18bc413801709ea0e2c24e8421233650d4406482785ae068407384491b522cdc7c087630ed636ac9658871071a4b8c210828f1142203668e83ef1b591fde1b78cb2889311242a4844905c6350c6d58741031e13d46a182e515aa4d14bbe93af0fed11261718d4305ca2b5400b822b01063d9c6d582db034211543b4876b0fd611249cd8d1d1b5a203467b8369082a01dcbbe480d8cb60e1c356938c901723f424e40b9816202e426e45ad9f8e024a0dfc1bf1e9a3d3a0dfc46d08e2457205bd59703ee48fc05b8a17037e16b44a74809845a3f946fe47f785b606823ded5ab0fd621b43f387b30fda20543b583df018e5e543a187012e764fa49b28f570c9a18a407189692f0e4a2c25d44f5827e13d2048c015035602540488e831342286c4f04513b00e06bc4064339b08a26720a9cfaf28a23f34a49402b9012121c01591f10672123c08f9807212a1fdc913402b8672123c4c5848f0672010c1218a13031e00040d781b3035600540539095234600ac1c0812102a6074c7ae43398672121c8f84339904e4254034911100d648242e08283234655bc3ce87a324aa1fe4b97833922da144cabb87bc8a274254289849124411fde8088519096e202c3fb48278036568a404c27b21dd1fde14191a28f7b0a1c91444f79ba213da230c1ef1019117e22f84610b465ffa3a7cc57002e30e47338c5a82d704c4a3e813f02d51bb69c18a2e8d63279482c45678afa260221cc6ed0fee202211dc7bd104e0c9c41641c985ae06820e0c84712c9040e08185470b9a15242a0813f0002063c21082e309da09ec99381c927960b5c13e823b087223ac7db8cd72ee20704508840c887309f416b810305c600042a384ed04f6072409f80db0b9a15249a2886f0382282c267813b19ee36ac1b38cb2847710e42ae41c184fa0b5c08182e30002151c276827b036a05fc993813f01b617342a4854104763c2c43785670b9604440e086b117ca5e2c7d0456793e61d3c21cc91b0e5a159a081c5470b9a150409f8001047653749fc80511f8a06bc27f942b249e113c16b8597043210e4752810290df0004507904117c62b246c3886f1b11040e2a3813f0002134c09d90c71422283c6b78be51265027e04f810291d30ff421048e78552190428c97d491bb2bec0d041f9838a306c45281f891b7603c553438981ce0e249fd48d5ab7e387c91e8ec92c4902b60568f1c834f00040d38aec91a71a548b6420190761dac292820d0402042a422c3f5108a0ffa468c8e71f11232623c84d709d9230ec298392914b04fc09648a381c2082495682d48f173fd43c590ee85530aa4873489584f241fa3c8c79106b9224e4ac8aa506c60dc46824845a6564a723a7cef910890f061e7874e85ef14341e0400988f200220c0c18105ed16de2db8de684cf1cac133488185863f0a2afcbcd0abd1fce00887f28ca7)))) (q (q (ReplayFast.packedGroup 6 0x2e64244811d027508f613e8489010e0474272811f047a04ec92e90c2847b122404380b7023e330c06f81f585c200043a640df89d2139429f96ad01be3a3c244808705b2047408f827d03ea163482790c283eb08fc86140a389124dea043c2e109d20b640438c4309ca35b431882e51aea34cc0008017045a17849b44087810e047405182e109d202dc000905126f5021e04384e9014602dc16c84e501ff045c00082e50a9a11044d496bf0ab9021e2448087016e0b64274811f0882498c2cb93188147021c05b82d909d2047c05184891086034e4a389f124c6003c22b40a3823a047c4688087023a1394051961124ba5f547dc84b70551028e0518087023a13a427280ff027614fc92e82a910ca5f5425b805d0b8254d475b850b0a2e19048028cd32021028e08b8087016e04749bd808f816e047427484e5023e12244218947206e1574bc78049216e465c8ca80d31eb5021e27485cd05c20b6405b811d09ca047c000937b0276234424a808f0cf2021c4ee827d1fe23a54a3983370d7a028c3d04087823e047417082d909d2173409d808f0cf213dc46880b726f6139400082e501fe1ae429f873503ea2904479961b26fa1a7436697230e763a54a39823d0df248048f48035010d07d605b86ad29c9023e17084e9023a1734272811f11a202dc0fa853f0b9a04ec135827d1d2a023c35698cf0f26090476d8491042e0044a1c408f8d7204ec07f88f30d9247c4047911084831ab412586d683eb09ac00085cd0ca24dea05bc27905c20b642748241023a047c0fa980f09ca1b4c476826f022e04ec92e849511a20a1474a858306c2069402b80b7098e000417280ff0a9a20141db44c780020b945a78b672e925c8c9b443b7876e08b4b7a8879083a1fb441084c7280e18b4626487997c2588c6bd43b797a234dc0a486408483047c0fa84e9301e0a14508811d023e07d4274980f09ca0b6417289091cea0a1400088790a66045c4f5947b205a09041db490984f2047c08e84e903ea0a14c07947b05b213945088117229627aa479c0011db62f342558a3b1c4d23b61b0800105ca005c6218d331aea08b43179368826704cc7094865a4ba1cd44d6484389d2603a27bcaa709ca5e3438543b987da0ee2082c2e102090aee27b82ba905b20b49ea46bb82620e9c15886bb06011f0e13983588f4304946bf46359ca25faa213c42723dd117642190ba85ef090c58a8155864a0c3482540d38b76055417b83810b7e1af43d187a10f3e1dd4432874b08ba16dc83a8ff90a36034a17bc5bb0066090c82c851b13620cc417b86350f3a1e8c3cf9189092a1d1c3ad874b08de1f0c9544155a34642542dd838102aa065c8fe846f1cc518d682c863505ee12d48c84581829a1602467c2c71ec519863308baf15fa0da45d546618cc22c041b18afe8cc30dbc1b28bbc86673f5c19983730cc122d63178940913f38142ab818d19d513fe09f84fe8d8f089c9dc465d9212419216fc2df20b118063169310807b00f480d45c5828e41622c3c48d0b0d0e2617280150c021b1a15bc9250235070633c8788820b152406882b7020a070457481c9071215146c5438981ce0ae42098b55166e1d8c96592e3071a211c9df41c1838203442a4816108262d5411580cb277607220e0c10503822abc1c68846838307040684105856e104c2a48b5501a20e244e8822b0b8a1cec082865d17c6137c5fd81610ce718b4333c0e90d25197606884130a922d5415b83890b8a2744041822b05ae51340d0410581a2104c2a48b55056e0e242e2810513a117166018147199d13f632e88a0820b0b5c08281a0871315240b380db268a3e9215bc38d00ee15240b380d101b64d1415b89d11f490ade2098b5500ee10841e183ef268a0e2411280db02ce0b5c0d080e702161d8c3b292cb0f664b8c14693cf056e00b4645830d07020c940798f96871329c45e5822b279e07220e0d35d0391060694b8180820b51a40b040d18382152427e8bff19960f940e080d115ca031c1138b831612171447e83891ab60b5c0d0854501ce361c04181050ece1d943be8787291a07822e2c4fd17fe332c1f28b830cce07040688ae5018e089c5108361071a356c1ff84150fda108c3b5857f113d0e260e0836f0a922e0a0e0c1c10dee171427e8bff03820fac6e987390dee034457280c7044e0e246ad82d70342039c9fd8763028a349c7c789d31b9a16769bf854130e243da1c4c1c109fa2ffc1c4857d02c10e260e080d115ca1f743f684fd17fe0fac30841c19baa13f45ff8ccb07ca374c0e08d5b06e216745c188fd116a199c13783931b964d8c0799674838313f45ff8161071213f45ff8ccb07ca2e0c0b38b090381171627e8f8f0d2a059c584909489fb171466580d109fa356c3398d8715ca01dc6ea948f06de1fa43be8fcb1b9614fc7b38dd28ce713f46ad80771baa03445728161281e03a4339438999960f940688ae50192089ca0c82d707de06841c48d26913f56b40d0459d81a22b9409f8bff018e15246e985411b961a7c2a38d87027e2ffc46780d115ca08bc0c7893d27225efc104820d01021fa43f6883711061e34100852703c205842378701294a227c2ce48cf8e8215246e944fd89fa171609f8b8289fb058416b80d115ca0684065822b27f6058416b80771baa034457280cb034217143b387650f9e) (q (ReplayFast.packedGroup 6 0xf940688cab02a2074c832816700022b345be8cab03a603440a8906502ce069c7f441018282064408041d78b0e0a2a0e6c2ad1fe5046608c80a728c106269bf8ccd209e50ea0a5d06502a2058209bc283007503de04381d681db05dc1ec8e5881b31af401540cf874e0bba04ac1672f3a11ec1ff9064812337ccaa082de807700ec04a803b09c6139c2438091019e06ac09f82e5002a3d7409d82d30125033e09f82e5002a004c00d8ec105b604ecb3b81cd13c10246243803b027e02440b081af03560b9400a80950b5a09ec7ae88e68123138c243803b035e058409f82e51d820b6c13d809111cd00ee24384e709c60b9463a95c105b629ac01d80cf0cb206242ae80d785be0582067c2e526f6464c312804301ae56d448b8136807709ec06c82e509ce196cae08c75090e138c171865904e2033c01d813b24ba12ac25491d118f216645e6861f0aca1b2410b80f728e20d5a01dc2e509ce033c138865904f6036416d865b2b8231d424382e3002a005c07686b90a7e10bcaa0844912aa052c83f8641008a00ea0a5c6470282052c0a69317104a0da42ea88f081db0ce42a640d984f6138c27382f501da0b9416d848705c601e406780d926f6169400b870b0cb209c489696370e9e17e4073822b166e1d9c3b4877d0fd64e3c6a2939b1b690bd607684e305ca139c16d95c114d631d432c80cf0b4a1cdc81f977302c63b347108a3281db0b94273865b2b82121c17180ed019e0d2c17a89f1133a03dc8e8813a85eb0b9427380ed0696033c32c81890cb6121c2e784e305b657045358c7505c610ec39b80f70d5645c44fd8ef9259a23ac4228fcf05e90d2e271925d01da0b94273848705c6033c17fc13b0e0d0626172834a81ef018c4ce89011d2903b617284e705b6570463a801501da0114c0380f700ca550c48782ff03120ea483f85ab87663a0a076c2e509ce0b6cae0848709c60b8c2d58aa901da497409d865912aa44b43a640ed85ca139c2d58aa9090e570413884e309ce4c0c32d85cf05c60b9400a80ed0b7212a4b4c83ff20fd16e6b1b82e5002a173c7cc983c8b570b9427395c1001e098409390688b4b40fc7af977281b30b942d2923d158a35b46998c432ee6115414680d88b4b4974bb945a3802a32349c594fc83af2294994416b99ae075a029c05302d508160648b2e83474fec3b2878701a20fac2bd81a302a232aa080c0bd020207dc0db82048b1b08a444e45838dbe2642206c08715690b060319708811b414409f840b06c2289c8289017027e096c99785052baa1cc40008063011a0964206948501c208642c18371058235fa2c1cab51a762f445068d351a6e12dc3169435021634fc3b2816d0f0e51b469c440d944e0d84828932f09320b144cd42c186e22b3c6ca8bb92f29096607d92d90932266a046d051027e00040318a951922329c5d896f5011a15e454f4063944e018c1728361027e138c16d825927ee04fc0c7840d027e196c271858d096e0ef4073930305ca191c19b810b0ec64b2c16082bf051a093406d89ad2002160a2c6c0e70e3218c42c642c181ce0b0498987190b1b34d449e8be084b329fc61b8c4f173e311459c874107be6362031c2e5144e0cdc1b082db13ba587412c8ab5169e08ac27180631a69096617288b7045e587451382db13ba0cdc1b084e316c6018e31880e70cb60b9432380cb27f61d8c9658819111a0afc9e0824d00c6176412c828d24aa21741de85838516033c4e595452ecd13de43d84650bce4e5a274c0e50e91139669a92512811131e48e88de896f089c1178bd089233de4b74847131410d7e0cb832503b6146c1af89b088ff168c131869a88bf039c0748c44887711fc39b85310da10da62dd85f6862b2aac561836914c50c2e399830b20b20cac18a90a2876f04fc437437b8e161bac389433d8c6e416216cc9f11e4505ce0b881730ea10a66b1b8505319d090623d9064847f21245cc423d8e22120483241f584f251ea0ecc2991e39047e2348ea5142104764bf83dd248903fe01a843a81bf169400b40b7ae7a193204bc88f1e39023e316862f18c1021e08f84e509d20b6405b80df011e14fc04385cd24c611040078597051603fc1344087811e07d406f808705b2047408f82e5142204ec2998531063a025c2af8222811f07d406f8087023a13a408f808f01a7284439a813a811f13a42e680df016e0b6408f980f01a613a4bc7980f0bf6173404780df010e0b6408e82e1023e0004a2d90331392108c0ec8332822f03341b6408f89d20cf40fa80df010e02dc274811f047a05942e68117011d08f60fa80df016e047427484e5206e1cd4421813a83eb037c04380b705b213a4272811f05ca07d42dc853f02c208fc11e81651e6a4f0c81b845f0516006c769837b05bd08fe0fa811f09ca13a405b808701be14fc2dc82d905c24f44892423d89ca0b8416c808703ea14fc11e8001002e0da411f8cf92922308467a80eb0b5508fe272808701be07d405b811f09d216e49e8423d8002005c1728d4906de32e20fac1f50002005c06f8087016e0b6408e82e109ca0b94016828d047e08f45228d4b0bea468211fcd4918b236846dd822d241508f63f291d72596316c9c38da281bf02dc16c811d09d20b84272800101be168411e930324de0064150823f133a00b211fc4e901be1684272823d0a9e) (ReplayFast.packedGroup 6 0x42d42408710849f23e47fb4241ac5e092206fc0df02c1055658a815508b908de5ae8d53093e358a0fec479037f021c27641a7805200020d1c8d103f90436086887b007603c2086c0290076284206dd01f027502668d1831b228902560df915722aa11bc7a5403981b62342014c3bd00370b6c0d1801b012a191c09f810d005202645b4402989c6025420980390786068c09f8077034e117c3a0823727d200a211bc10d012a191c04c410d821a068a0d3c01b012a0b945678a95158a294c5688295034d068e01c809508260ffc1fa86e905ca283c00d80630786093c3f6882109c6068c5678a7f14da2b1456387410e02501c5658495104d00e604a82410072006c04a841300c6196c32391c9056241c4141880d04de424c832906b006208dc15ec5bb21890ac6172801b012a104c031824f0fce1ecc01c80bd051a0ad2127d105082a08bc5674039807241fa120c413044b5e7403b840a80730254209865b044a102c8e48241218a16ec01c865b239216ec04a84130036191c141826f1e123efc019823684830254209840b0036018c8bc422580360254209806300ee5e748bc90c50cb60254209979d23920a342dd8225007300e432d91c9012a104c00d8647050609bc7b69101046f29a4847818f2319089632d91c90b760254323828304de3c247df803321121f7cb0341a3845e117c61e810b0e821da45f487eb2e81043616d84e300360254209806305ca01dc5688d991af2117c3a080cb1879025617282e3156a0254066c22b096e04fc5a74095803603341718d3709c634d40868c911a7e0b9455a8d330aee068c69c86f3044a2f442f480c9012a0812112c13f19d21534296827e83470b8c69982db186e138c1728ab501961392086c0cd05c634fc68386df2436006c7ac8d3d0e72138c16d8d35186e5d343dc88770dfd033617182e500ee2f445068d371a66036c2bc900a812b1d940a8965e806f059c120401b85ca006c03b8a0f01b6152403b816708f63e9200dc54905c6025432d864705c6026cbce84e3021a1ae40668c1b239208dc25485fd2b8a218cab5980f08825e3c86287a5006e006c8b0859b221209241c39052819b0b8c1fb81c30136138c16d82e50a7e03340fb826d0036113c1c380fd1d250436171810c819b603c369809b0076128c12684e3019a0b8c16d82e50e0a043409d849530e20ef409282a90aee3602086c6471af234cc04c810c80370b8c16d865b05ca44ac36b89f1128e1ab41de84e30076152422b8503001e006c38292631df22cd422340cd85b60b940668c5100ee2e7c53f82e3186e310c06484e3188a0f7c4b5866918961254553853f0d1a3da2066c2e505b629fc1718c37045e1f743f6876b1886032c59784e3188902660008099045a1bdc20982e509c61c1406683e11946251429f8d70819b000417284130dee138c38282db27361f9c43b87ed0ed60f8439e96810345026604c8001045a4e6c3f6876b05ca03341128acf01962cbc2718d7e844b0f84116939b0fce02640668001082621dc37b82e52c7e138c38241a785ca2b22066c0010826018c116939b0fd2220c6bb8ced0d425aac6b74099845a02641f080cd2fee4cd20d1d0dd152a56b460940cd845a026420980cd000208b404c83370cb64e6c3f3887707c21bdc0d181a70df21a54914802b222209e430e8f90834f1bdcb4785ae8347196c01d8912819b000403180cd03221be4137919c832309bc8d140cd8dee1a5204cc0010cb60f841c386ad0dae19e499a86d9273d000604c8d97019a2d9c00080d119560f9c0c883391a75064606880cd16ce32ac0a68001032210840d18847034e41640f98853123a00b41589459049e14fc8968a36834f064400081a3108e345c65580cd16ce0d9417082d7159a313429f822b01ce36340bb81a70ec64fec0658d74834f0a3c96588332e9a0afc15e8723155a149a0d1c0991b2e03345b38be7044a0b8416b8acd189a2df40d14099813234ec03b80cd16ce0644655836f11f902660668b6700ee2f9c112819101a210841e183ef1aea32ac68b96b50f0a4b2c3ec82e105ae2b3462680e7013103362a48001800203340d38191058223f2000ccab019a34ec0008acd1b2a034438785411b1903360d38be71b2a064406880cd08420f0c17a8b6700022b341138cab06ce33bc16b8c4d01ce0d2c29d8d171aea05143c296b48697365465580d1034e2f9c0a88d972cf235d217ac0cd05ea3652066c1a717ce064406884211aea23f42bc80cd0002036c2e941a7827e36545b381a705eb0dcc65541a79b2a064403b8d9705ea108469d81a707ba32aa17acb670322153403b8d971b2a03441e181a71a760fb465586951a2e160497b81f319de00b4067928e834f034433f8b67220a08b471e87e70e3a21dc46b85771ae906460d381910786034420f8d3b05ea04fc5b38cab0673251429f8d8c85eb2f9c0c881a7083e34ec1b080d113c632ac1ff83f50736364455381cf26fe03cc2bf98710fc1069e0c881a729f2069c6cb8191027e107c5b38d951956221469d41a780ee2f9c655819106c2034417a8d3b07ea0e6c6c88aa726fe073c07987e130e2069c6ca8d3b01a232ac3878d8d0a82230a17ac41f0321069e0438acc832306445f380d1034e01dc6cb8b6719563aec2c088a50d0e09e41d041a7832204fc5f341919956))) (q (ReplayFast.packedGroup 6 0x4b2c1ef85f7270e0a342a4816711ae41940f2934101e606dcbf485c087bf0f241e2868d0d1e09dc06893790c221fb21e4c3c5020a1a34347827710de01dc48543c58782041403b83c507b22f5a1e2c3e50783041403b8bb5192e0f7c03b8bb5020a0f040b08c9701a24de43f6876b0a922cac3ef80c91eae250404184df194d0f06056868d0d1e09dc21740ad820a01dc37486e7015a2ed43ef8c8b192e256406887430b1a1fb43c6902b079206e4a548160815b0f043ec87e50dd21c2408280770a92256404e80ad01a20f149bb43c18d1e218c37386e90e121b64395810500ee15240b380ad078a41944b083c11fda0ba4187896712ca0a143e149658ba21b4c4b2496797822cea4b2d1c90a92059c35c830b0a8a09ec2e694d91eda4d349f8916e92b31a3c4ac410585c60412056c167015925865a3814717952566005872d0e56139c27181610882036a1e2c3c507b62f2a1e0c3c128962ff22c6cbb50b1a322a2acc72d0ab125461ec964a925f04fc51b4583a52656f2102c227040908fe5e6823e87af0f5c2c145ab842e16aa404c375101116b60d585ac827303cc09c447788ee37ba066c22f019924ae0158f90918b01ac4ac46a387ce410a22dc6cb08b5000e35180028b8f08ac2e3461f918a08ea215c42b1dcd156630f85588b23196c2c84345868a1cda472c03b11c905161e981448b7b1cb42de492588f227aa414c2e3105122e628e88b8922b24946f748cd80563f2242ac6410a3a01823fbce1b12a63be233bccaf19b61e847fd8ca088cf2614233464b944e28a43bb8cfd012a209418794d08c2724fc4a845ed8c96127406385a488b335dc065856488230dcc35840b5816a24c21e7c6432ddd0d360b38538831361c40c4434984ea0b9a15bc4b70dee059c34a85810bb1052eb1b892b0532153201bc713257e1c44372814b00be4aec01b85cb20fd00de38992bf0e221b940a584ad00224d7ca02802129be504476d92bb00ee0d245e3934d006e0ada1a4c713126a24bc21042b78e264d7c9a6849d19464194389910d126a184c2c3826b08b21cd42f6414b8e26603ca028077029600dc50c813b178e1fdc2104037a80a01dc15b803700ee501415b8ca30e2653c495f85490daa21545f2900c8297501403b8349093a328c15b814a869301dc1a3cdef02750ade24e8ca3079e344a01ec03f082200f2056d5851fde419200dcdef00ee3aec056853d1bde04fc13c8eeb050a173c00d8293113a155c20f82b70e621cb448a8c1704ea3bb473f818d068e19da15bc0ad09be151429e8def027e09e4775801b113a107c45283c3017a3be447583f712820e4c1a4833a815b37bc00d8293037e03ec776841f1242190c0f888cd083e28c41a680ac80370a142ab828304f237bc0f882db1dd6138c273894f0036021e4f58a108073021c01c4015802a0ada4adc0871e190c5604383148b47021c2d143b7810e0eda263c087098d227e043889e8b5b00542d64959810e6022049c01501251ac604386b082a7021c0a9409f810e027a464c08711912436043890c8a27021c2894293810e0a4a3a2c0870e89255604389ae8c97021c325442b802a10aa4a9c0872ced154e04385528873021c21c4591810e16424a8c08729d118f6043863c80cb021c0324397810e0e5a4a7c08728591146043845081eb005407a494b810e31d24a2c087200517b600a85ec9283021c7ef40a7810e029a1d8c087076124f600a8a2a80df021c037481d810e207249dc0871c2d24e60438d14926f021c654409d810e0272042c015010924d600a8de09267021c9ad4931810e3e9a496c08728a1249e04396e48edf021c3b742d3810e0b4a492c0871ec9178e04385e28dc3021c3704523810e148a491c08721bd106604384189243021c9ff491b802a271a48cc087181d245604391a6922700549634911802a26e2167c087059d243e0438f5c9217021c84d4909810e283a482c0871419240e04393608aaf021c2ab4901810e4d1247cc0151e4123ce00a899e8177005405d4619810e1862476c0871d3d237e04389fe91af021c4e848d1802a24ea252c015094922de00a8938913b021c7024605802a1812446c01512592216043963a90f3021c551486f802a2462432c0871499218e00a8904908b005448140fd810e03f2173c08705cd210e0438a589067021c52f4805810e29ea3efc08715311ee60438a908f43021c5504793810e2a4a3c2c08715291d460438a8e8e9f021c525474d810e2ac23a0c08715651cce0438a4e8b6700542d9471d810e2a1a387c08714c91c160438a788e03021c54646f9810e2a02375c08714f91b460438ae28d37021c5704669810e295a328c087157118de0438a628c4b021c568461d810e294a2fec087158917ee0438a7e8bf3021c57745f7810e2b7a2f0c08714e117660438ae68ba7021c55d45c1810e2aba2dcc087157d16be0438ad28b4b021c56d457f810e2a722b2c087159d14ee0438a848a5b021c5244527810e2a2a281c087152d13b60438a6689cb021c52d44b7810e2982254c08715f112060438a7288bf021c523445d810e29b222bc08715e911260438af68817021c54443dd810e29421cdc08715810da60438a768697021c55b4339810e2b0a17ac08715b90b960438af285c3021c54d42c1810e2972158c087157900560438014852b) (q (ReplayFast.packedGroup 6 0x5c051834b1a66154c1c48361202d02fe0b08d4b069604fc00b822b09ce138c6998d4101064abc3b3877d14720122051c3c519c2028c27a8175069602fc61c80e702c2171c0a68048814705840518d4909ce34cc24e834b017e30e40738ce10a820522051c647017e028c11485410a7a154a051c0a3093905e62a28d328293005c0ba81490b8d028e05f8c390c5e0d2c07380a2817f0b6c0f18d4919c20d2c1e083411a8e07ec23484df1a824dc431688231032219c05f849d00ee55fc6a640bf869603a420389c1138621d40dd92af0216072c10a802f017e05ec0bc41fb868234cc0fd83d1093a0b6c6a38d49069608a41ef41fb85b634cc6a48ce1069607ec27a434185b63524670834b071e127427a853d06810e3e1c78161079235342bd887505b6078c670834b02ea0524b618d4b0d561514699808330424abc3bd8d410f0e190c99f92b51a110f2643a82db03c63524670834b0a82005c1e48d3309be12421e4c34b045249c46a543c185b6078c1a583c1093a21d41e484919a8203a440b43c98782125426f8d3307920f461e88d4a87bf260c6a643d185b63524670834b24e20e3a1e4d2430c86127443a82db0452353448f83c91a8e14dc0b08d0907a201221e4c34b0452353424e82db130635221e0c2db1a9233841a584f507820d2c27a82db03c635040748b37078b14f469941e38ed621c46708d4903c601dc27a8d4d078a3dc46a043c586960f0626f83419a6607ee938834083c705840f18d4703f60e3e2a0801683f7127443a8d490ec620643b3877d19c2101c1a581750292608469984df1a8203a49b8862d03f612540db936d0145078e24e81610eca1e1c1a5856f0376150400b80c703c50d2621680f082f305e43a440a3a86a3532024c049192e1e4c1a48baf192603242bc85472b0a059c6f78fa08093012405184c1037d0d263c9813f164a08ac0518049193a18b4074807719421cec1c740a3992a028c26f8348871f1a4c649434984520e3c64b8ca1192201246498349086a15dc0e2988f23d10e3e64b8ca1175e15ec1ff90b52389028e0248c9d0f260bcc0518361078232442fa83c5071e2c9497e822b0106405c64c8177079252641ef877f110e066c47f8515192d0f7e024926519390f260248c9d24ca20e21c7c38f05e50f161798049193a1e4c60880e72f863e044388b250ed604fc5d782270216032464943c189be32521ddc5b305fa244a051cc9509be0bcc0248c9d0f2632441c480a316490e262fa873f071221cc44597df2e950e263b68783166e08343c040a3992604fc1798c91009232742fa80a307110e3e09f8baf0092327464885f507810e265d78793019237bc80740a3850a37bc05140498f260e2459284e71922138c64a849f193214fc3c98389164a139c64880830456138c64a92af0eca21dc3b1883f0ece20c43be849f1932324c32c82f3077631dc35a8737071e01dc6508c970d2a10d4b4285770a3e01248f5438f8db22ebc1c78c9b0dce1bcc6508bcf1322325a1c7c573278d0e261c484e319290e263c9813f175e139c648838f1942324c064838904090e3e0058793027e139c6498baf1922325c064843509c6325451780e9301e0e3c5538c9a8783324464987930192325c6888a2f0912403a1a4c3491926326c64e8ca10f26260c5d780cb0f2604fc59284df1922020c08483898eca203cb3f8c968693324c3c98c9d193632549c4881910ce0d247b88ca086931e4c64d8c9d192632549c488230eda01dc1028bae85ff4dec06b410d82ce22c4273854130ce071c086428191d619c43854277802a47da132c015127908a603b8015084602b20f2c8552fa90776200908d2432145491341a3802a1c2c30291f6815b1c4c00ac587002a1b4c0568e79084102b613b868d0d1e21bc0f240158d1e0a0443187090a92068c00a8229015a01dc36985450a7e110433882df03ae09941318cdf03ba2cd2140c2770d1a1a3c1a4842e83bb009467e849103ba198213ac5e312b5068e03b8620802b1a3c00a925280ab3f9c7228280802b1b2402a801502361c24008868d2dda068c29f8f22834701dc02a80150022046cb7686d3001e1a34347827501fa03cc0098277047209ac2a482e706b20fbc0e882230a7e063202ac68f0d1a0044009805500a2013436489350ba208a405680770d721c443738507104a068c778813b27e21274836855084ef1a3434782770712002c171822900ee1b243698545085e39e494e844101e223ec271803701b639dc0124229845239e4369842100ee33642478229085e1b9437386e90d92122c36980ad0d1e152429f894b30f209c424d8ef11cd2024448982fe84531a34347886f04ee123c0df41e58a8a06fa056c0ad085e0414346868f10de152411485d31a9e2d540f28d37093e14fc6ab41e58d1a1a3c13b80d1020a08a42e9886f1a9e01dc5eb81e507821d8c40c9371092a02b42a181612caa15cc6ac43c1820a174c1028160845301dc2a483c10452210c1b786d30d6108a6347868d015a1c441e1827701a209d40d080e7079219540b041e587920f14082868d0d1e09d413b80d1034221bc0f285d31a9e089c0738229021643b43b181b9037620646868d5920424dc2114c10503ca174c1e480c902c107961e483c50d1a1a3c13a827701a20684437807704524de43f687e50f1a) (ReplayFast.packedGroup 6 0x488c25a9212800306c40d7813f0a8200041718549004a10b41a4887b021a0584481865b099a5a340c989b6804b000409f980b00025e3c012806326f500960d7854100025e3c078887b0cb62842000c541027e15240d484ff0002009406981412d1e24248084141837e5e3c8b5813b265655e439a84d30281034e012978f09fe00042278549037e13040d78541027e334cbd388b108ca04eca6e8593121227d4bea82a90a164012012d78f0a9206bc06981cb0049034e000844f09fe5e3c0d7854101a50096012800109fe5e3c0d48549037e06bc2a0813f0296040c811827330d204ec269822321fa177411f414baf1e4dec0df814b00a243a4211934c8297257c717402589fe000422781af0a820094bc780d3a97a034a012c54905e6000427f978f035206fc0d78541027e052c5da87df004a032432192431e163d4cc4185a1095a1bbc49f414b800213fcbc7813f086a10e47f9402581a22ed40d087df01ce5f0c06486c6800315242a0813f093a058400085031972328c65a82f30d3e009460a97c3207621c43b5819a804b04fc0d781bf0a9213fc00085410352009422784f70296328c0b0978f0c863d4c4db827304b24cba0a5cca32f1e5e9c21c8f0a804b0bcc65a8ca31972113c0df80250cf222c466b8af12076119460a80fb0c8605064268222804b32e46518cb505e631ec0be81410bea0584227978f004a111c4db836b04fa61a404082d70bba108426d90c282831a7c2778f530a4a189c7da8838804b52f40ef8f531eed00060b0844f2f1e06a42a481af0a8204fc00081410296511c012846503be23244588f531f361a2a012c13f035e15042a4844f000205040d4814b004a06fc0a797a71f6e0f3c425414f827e06bc2a08549089e00040a081a902960094a2381612f1e0fd408190230d1661a498e4025a88e5e3c2108e77029e009450e8f490b0e0c448dc414f88ca077c46488b102d9052e24e844f2f1e053c0a5846503be232425c907902db3e6c7e7414f893a113cbc7814f02da05ec374870b03975e9c508417b82c21a54b46918f1f1615ec449416d88ca077c46484b90bce0fe20a7d78f07de1a54b4688cd08ca23244a1988b04450506000813f093a113cbc78549035e150427b81410296053c1f786952d1a23320a7c4ff2f1e02040a78f0b02ca0dc42f6414f8b0e108a0a5c161084225e40408edf07b6257401283710b0e36dc2b787ee828306bc2a0844f09ee0004bc781a9027e1e440a084211cee09cc012414183521e440d78541089e13dc000978f027e0ff409f83f5020609cc8118f3102ca03cc18680948003058409f849d089e13fcbc781a90a9206fc2a08141031e00042fe8d711aee240c39f842102060f0c0a78ced09ee16f40a58d130f2206e413988812ed226b4261911e829705041f7814b2c0207ac26989f8829f1a1434f85fd044e05f41b386c3111221fc3c6883b0f9651b429296db1ae613bca518d12829735e42fe8d77029e35ca0a4cef11caa12b2077c0610552145cbea406385c6018a051c695074102061a5814900ee127404080a310721da40778d330106031c08440ef89be052403b849d014620e43b4887509220d2a051c0ef1a96028c6a2808102921a7ca4c84ef029605b46a3851102c1052e0b081b70146351404080ef1a965264277814b1a9205dc0c7814900ee127443a869f069614446a381cf04721534684849509be10146a080e9263d052e04080a31a8a0d2c271814b1a8102060a48077093a028c6a280ef1a961a7c1a580170a8e34cc063808105b6138c61c8d4101ce11349724081829201dc24e834b002e031c0518d4502c2151c699887501de352c6a485f502f623fc33c808102161d8c3b5883f10e21c541108aa71a8d02066a480170a8e34cc0778d4b0bea02043b5817990e21932040c34b01c6039410480ef1a96052400b81611a92028c6a285471a66270c4e08077093a21d4063817b11fe1a0c33e867911b205e42fa869f021202040cd88712e961c54314862b284a1e6c3e98aa7001a0ddc6a384f30ade15541cc419b818e1e3410085150a1a22aa0bdc5f524ca221a0bcc0c70d0a05441f288ff11121e343b592c08297127c2738d3282930d2c0a4849d09ea08ac07780a31a96353439c8d4502c25b1c02441499a9a05842bd81d3069637bc063900a81df05e42a4834b045235340518d45002e127c6a084e31a9203bc05f8c3881df03bc234834b0146351400b849f1a82138c07d8643029221ec12e924302961cac2af84b30446164c0c6893f1242555c3ff8a1082970d2c0518d45002e127c6a08469029221ec32180fb145a10bc74781610aba1ffc508868911d505260778ce1069608a40518d45002e127c6a084e3123e0d2c11480a31a8a127c6a08643010608ac6a68161029210bc49586870091052696c86430db205242259243017215620a4c177276a20d441c883d10ee201c3c184730336146428e86fc81df11a41a580a31a8a005c24f8d4104521ab41c381491872096caeb864306b24b6410b912d01de0ed40a593090ac505261a582290146351400b849f1a82138c6a48d4d017f039c27e40a38a7e150429e8d33017e127443a80a303161ad41a580170106052427182db1a8230e407492af0c621d8c9658955049a0d741b0945f009102fe29f813f017e052629e8d491a96))))) (q (q (q (ReplayFast.packedGroup 6 0x3bb4b6940098cb601bc273813700520024b16800909ce00a409b806f004a021c27182db077a196c06580c7142210b424e836109ea020c075400989ce00a409b8087004a08bc27182db017a37bc09f800900161d8c3b492cb0fd61f7420a841b06c2081438c94270945002e1178109021656b404180e9163100266f7813f0136002c05e84e7005204dc012808705b60ef4004865b07c2051410a812518e63d9c58f42158cb600241de813709ce00a40a2808707c202f401282db06c2128c126820501ce1d84ad642058136002c6398f670429049607395ad0fb630f2075c22f0fea0f0c20a87ed0ed64abc22a8c5280df138c16d865908f203ac0378925229614c44d340eb826e11e401483bd0cb607ec09b84e30ee6128c1b0844b010e009411782db0016026c07587630ed220643f587dd1bfa37249e08c7281d73bac05e808709c611e40148025045e0ef4004810b0212038423889252ec607c46f7402589c60b6c1de86590cb600942738137005237bc0fd80eb024a40a494e86e905110496075865b077a04dc2738029004a37bc0fd82db0cb22844819929d301e4caa075c137004a0b8c1ff8204804b01dc09b82db024a03ac3f687e510424b2c110802505ea1c04a0494072e9a0b9424a86330e8100961108137024a03ac3f68821040a1f94965808705b60ef432d84e7005209645088025195a3bac0fd828d30e23d7c9c3938b0e39009627182db0df2009421693c1051a09bc11f42598052138c16d83bd0cb63cd481684a3003607ea110c137024a081404384e305b60ef432d86d109ce04fc01485af0cd208b4a45869b031207ec00d8eeb11ca2842102c64700120ef40928f6d040a196c273802903c746dc1899034824b0f0c0f140eb89c6021c13f82db04b204dc1de865905c6196c075812509ce04fc0148637045a216420a822109520c5481e81fa824b04dc043873d2736105c11683610946093498981250f7e20849e0844b0cb6139c09f84f50052125c1608a11038a623a13fc6d1273604fc116866884b31c0409f939b045a14b2075c64700120ef47b68205010e03ac9e0825910460a343e0907f262609342518361082e441439e8220840b420486241e3810e138c16d83bd0012196c1f086d10e02139c0758029028a0964237846b0fea3bac7ba4145854e078a043c4e305b60ef432c82e30cb6020404386511876032c07382051aaa002c273813700ee34d45ea81fb044e61c49fd8763028a342c94e86e904fe1bd4144c5311c9909fe2b9937f1aa10816171808109c6021c32880cb040a2f546f7857d20150816271808705c6139c69a808105b630ec32880e7019604fc5a982891a9d021e171808105b6002410287630eca2064407827f0dd6032c07484e70052021c61f8497099211ac25d408785b6139c014813709c60ef432d818903f637bc2ab894f038a3bac043427f840a1d8c40c92cb0c6203ac15f931327820a34126823f877a002432d84e7026e00a4251846f03f6006c849420585c6020416d83bd0012196c323827f019603a41028b2f021208ac15889cb059e0d04237823e868301e41de80090cb6191c9e0825910460a343e081fb135a4c4c0d38a6908ea0692167cb13027e2e7212cc63104b24f02158c27f05c602040658b2f0456042416d8009001637bc09f8b1316be139c014846f2782206c407967f16a909fe171808109ce00a413f800b0672174c9ed84350aee47a213fc4e7005204dc16d82e30dd602041de865b03f60a34aba849703120ac212cc60b057d08fe27381a68473120c868422981062d7a110c00b013612a210ac00b1bde04fc58f4213851a07eea3d831328b507ae6f7855700363bb42998cde83c7585479b83132bc9077e83b801b0ea9076e1678ea106a6204a0e5c3ff216a3db201fc55b01ee00fa0abd1612ee601843aa89ad0d7a229a01dc27921d500262738008804b1be49c385ae801300ec1418647034e00ec32d800904f243ac7c68eeb0626603cbc7962d2452055c84840098012196c32381a723da284432d84e324460584285852b2439002632d8f8d0c8e069c01281cb1422002421b8e948397196cc07978f2122196c2e68eeb201e43ac9148647034e055e91189b10f461dd419881db0a36055c04187de804b196c32381a70396284477580248397196c9098313039647b201dc65b0c8e00ec0ef81a703c6403c7758a1109c623920f1c65b00763e340f181df234202f474a92230b9a603cbc790eb24520d7c84841df8906078c32d8e9503be078e01d81e308d20d24216865b09c63cd450841e389ce00a20efc3bd0cb600ec14582db05c63bac0ef84e1113a002c48b925d258a09fc2d4854b122a0e8c8e441dfa3da484c0e5c4b1244505ce1f08375045a5d143f5886d0fce21dc3f6876b0e86100c05b810b2e7652848de85f30be203140608629020219ec10d81730f3105ee074862d0456042c3cb87630eca32bc40c8787099612540e58beb07ca051c0bd81e103764dfc6c941cb84561e5c0cd88471a35066e11593cf03270b5c628417b84562fac68d80c7080a4f3c0dc8c51042605dc0ba8d8f202e33ca0b6cf352dbe0b520a5c14b2309053e01d81be8297121c7b0414180c6059a08fc183000206d2086cdef03e2047a078c1bf098227d2069cf0b1fb209ec7008eca80c7151c0004025a01e) (q (ReplayFast.packedGroup 6 0x182402b854d09be1fdc48884a70276239c0b042eba6561ab43578696855f0dcc2718221182a3e0428140d39bde0bcc2f680d3093d096600898790496075a122cdef08723c2c271423585e638f40244231813a08c471e827f04b20d9c1fc9118846311341678399223208fa10dc53907a63222108ce57254906ee6f7965c81930e6c6a580c9073604fc5ae822b00ee06ec6878d5d1ad6352c2bb86df06a61cec1cd80cb07aa1e5c25f8d53086a137c69e420f8d2a5a14913420bb11e10d48f441bb86a6082c6b5873b1a960e6c0dd8c410c5e039ca348bdb027e2d74115869284170e6c6a5807701932f6c0648def201615e46ae41bb9a96073c379839b06a635ac065820b027e4e2c0dd8b5d015e4a841158569009601343cb982509ce354c02480fb02aa533ca1190ca84170d4c6b5873b07362f6c07c81e78afa06f62b3887111364dd20ddd00b0aee35720cfca0516825cda0cdc6b90d29064e11d858509f1062611f80c7062905eebb983250c8104ae9c992a90456592406194cb2a8a03a434f92572f6a042a091c5df0a425b4ca5f407f828e1d0c359407b89c20bca006c00d16d615240708d3f00f636641b88cae80f701ec0708d3f0c4a069c3c787e911061d0c0068b6b0a82363c2a497d31b3101ee0708d3f0c4a069c3c787ed0ed61fa43e7883700f61d0c0068b6b027e2fac4f780011af2150482c8a0901923d5c6c780312b5a30f403c820d01c6039408f812319e501ee03d8c5100fe36640708d3f0c4a069c1b0878f0fce1ecc3f487cf0e8600345b5813f17d627bc4f6812b19e61a841378283195e17a40e582ed018e5e546c092d9051a0abc12293ab09e613a2095c00d070a2daa091d49b0d4a50f42ea9875046a04ac294407b80f60386312800d16d60e2c210813f17d6031c657807f1b165a3c34a810302a242542d38061019e084203fc00d0a922daa006c625034e063c115800d06c2038403f884717d632bc77a80c706e6051c1b2817b1b32360416b8c5102ce039c09181e71c21048e35695910fa214fc2108847049a2ab4c6785db05fa0eac31d894311a23e74503811929b2075a070cd1b0c4a069c03f8453033501fe006836f1a7d00360d3800d01c200340918f6100fe346c0c78421108e054c5f585c5195d048e03f8d1b0246107c0c4930b114a18e20c4c00d02460a0c20f8f6d195e0f945f5407f9b1632bc03f8123001a05340cf87790f960dfc6578cf305d65b6cb2c8d8f0a7e3662091c00d034e038669f8743307e362c0a68cae80ff0e540068625034e3d8403f8d3f0e86107203fc18f30f209ec21082d707860e5c14e881e801b18940d3800d01ce01fc69f8caf01c2364c0918d1b037a062421083c307050626312822b06fe0e3467987531b31048e0708d93001a01fc69f8caf0c4a039c0d3862f081208ac091837f071a33cc6cc8a230d4205d445e87bb041e082c97186d903760a342808bea8247063c03f81891a7d03860c7807f1a7e038468d81230313211c3784123995e189411581a706fe0e346798d9914461a840ba96c51b150386006807f1a7e32bc31280e7034e18bc204822b01c20dfc1c68cf31b32288c35082eb117a08c43dd839d041d038615c8625034e062401680bd279d01fe006841300f70ae4173400d832634fc628800d1b3232bc0d3874300f633cc0ba821b029a362a03dc1a72d46363c0918d8a801b18940d381931a7e1e3c3f4874318a201ec03f822b13de27b47b785f109e632bcbce88bd19e6096c27a8c3d01c20834401821b0286003227ac62508a7032c6bc40e1834e1d0c3128c3d2f2a03846c0845325b220244608d8e89e703040718c3c86df0dbc657441d845a10743f4877d12ae5282277c13f1b7e020400b853d1b6a46cc0b04123829a0dbc09144e7ad32006cc1244058c5a22d2078c4050991002600480f089c7002449b44e1801219da13ac00904e9136e004881c8997002432541fd801207f2099c0090265034600480d08993002447e409f8012027a149c0090525130e004875e897700243ca44b980121eb225ac0090eed12ce0048652820f002408344b180121bea255c0090c79128e0048944876300241d8449f801224ea24dc0091271125e0048932892300243b744818012178a23ac0090dc111ce004892288cb0024b94445780122482226c0091bb511260049868888f00247cf44378012254218ec009063910b60048ea8883700244da441780121852205c0092155101e0049702880b0024b0c43f9801235921f7c0090c890b9e00482e687bf002441943db80122eda1e8c00918fd0f3e0048b488793002469643c5801230621e0c00919810ef60048dc6874700245bd439980122e4a1c7c00918d50dde00485b886eb00242bf436b801212021b3c00917b10d7e0048b2c86a700246b3434b80122e221a4c00916790d060048c6e862b002422b42f580121122172c00908150b8e0048c3085b7002466d42cf8012376215fc00917490ac60048b8c85130024612427f80122d6a12cc0091ac108fe0048c08837f00240df423780123162110c009197108560048b94840b00246b44145801231c209bc0091bbd04969e284a881d7002426a81be816721141ab409b89a6254a043cfc71e3901be1c087cd21dd00662558b99003200840599073044500a623e85df02d9009611b839a8017) (ReplayFast.packedGroup 6 0x536412c89131ca203ac215813b1422011a02bc009071a108429f85490a8a041416b803900aa14140879601067e0ff40fb8c1729b223d433682d8801700241c684210a7e15242a2810505ae00e402a805700c6492c004838d084214fc08282d7007215242a2805500ae018cc2d8feb00d2018c10b838d305a0024210853f020a0b5c01c85490a8a015402b985b1fd60864c24828b04d2002c4734063871a041401c853f0a920b5c00484210a8a015402b984900c60b7c98b8825228e5da435c841300ea01fc01e828b010a60b4048808b001237bc50882bb08f624247d04091807a5da4209833f07fa022eacb810d02aa59241be8f7b032e41ea042d84930b61c841a78223010a10bc4178f7f25d2026c7de83fc810b13641f7407f871a14fc2a482d7001210842a281050072015402b86c930f20e5c78e88e680eb00241c684210a7e041416b80390a92151402a805730921b2404b8e4103ae01a61cb88e680c71f1c2829541022208644a5982d0b85015e36b894711d6173c35386a90fee3cfcb0084a480ab1ae42098587050e09cc13e86cd091237cc4758505053208ec04b80ef017a048c02a80e1034e2c9c60987850e76478202aca13007a01547b990951faa423202ac37d05f500e61c68105084200e4366827d090a161c2a49567123a3c7407740398a9215141c6842102a6559c16b8105001200e42e6805129ba059c1db8f03297627c426984d7136e33a409d80e11ae6328c343856d244d00e62a48545071a10840a9956705ae041429f86b900120a2c43d844f123a059c7d1884726aa0a7450880e1006e15dc1544037834a430c4d69767081e5f5200cc2cb07dd00560ea805b1d5900460688843160e1ef45aa4009802200243898711015a22c449a85c9221a1cbc03b82d7052a0054045849d040605842a0854700c619c4481823d088a015200acdef269900460048713015a22c449a85c9221a1cbca02807705ce50642108def002220a414181bf006e04ec2678a1080230024389811528221b5488680771bde137c06d8203093a086c00b4009801209bc0084013a65a06fa008c011002a01dc004841f08450046004841f001200442a3839300ee02746f784df22d60d841e184830a7a108c33c870901e60fd4149801302361a7400c8235104e04ec0b0849d002e02042918231018e01fa009c731058e5aca008c0090022004c03b936301e6487a009c41f00110046004841f00ee108c00481b30a821b542c381bf0036603c009801104f2015a009c4d520ce3eda008c1b30a8245ac50889030276134c1198f1711e50026004801300224cbc9cb80f32655004603b8039002606ac1088547037e018c00885410a9201a403a84d305a6052471b809280eb04ec0b08fb7050101a60d5821104f606fc32184d909a2278409d8161010a5c1447340398026151c0df8063002215042a48009023e4c9c9e581b502fe00e438480f30b0e1f1c75a80690c86134403884cb02061242038c09123260582034c5410a8e047c2a48fb68073004c03181b502fe151c08f80110a82002403b870b2af22a9c14086e90ce24d0c0b0834700c64f2c2a3811f0a8215241e182dd00be0bfc16a8a29020608ec1d840118a8e15042a484872f1e0454189926311b606fc08f93cb2af200440a484dc802700240098265178a01dc038870b00720a040b0854d1bde137c79d403980e21c2c3748bc500d2002403b963701e24bf443282d7138a14f401c849d013e466c6904039837e01dc6f7870b0dd22a9cabc932b078604ec26981131de221244758931283a136c041803880e345ac5e28069001201dc38480f300e2323c2c38def00ea14f4b1b80f110ca0b5c14f81171ca205ac1a280d3013e3a5406585f509c611ec0bd8f92822f06fc6f784d509a2034c09d809f855e005a03ad16b00e2153426f848f00ea3f0416b846480eb244c2e581d680e34bf4b1b89130a9a172ca0a4069801201dc2b58def26f6004e2448487120d002600481a30a8e137c0a080770026120c13092fd05ae14f42328fb680271c2c374814106f62a9c004854700ee059c26f83c304d608ec1fa82d7013e120c47583b08013004c1398008802701dc007c00102cd00260a08009154e1c2c37286e90dc6003c17585eb04be0c0c1358077047609c4122400f80ee11049318597001e0044009815904d20c240e882d70fc10026c078141002a10b408b87090f5201dc004807100d2097403a816514021bc2038c141002a045c00490590e121ea433c83c300ee09a416b8071013a1bc436d84c9082a1d0c3f487eb110621b40c5974b0bea1c8c360418bab0e0bca038c1410e121ea4134801500e1045e38487a9002a01dc94b816704d201c62a082cb1f6d002638487a90282002413482d7002a289c514870900ee06fc3218e510e6e1adc2a0899d06da045c0dd4009802a10b403b800f00e201a412e807505ce323c440890f0496239c00441418282062c0c182ed04ca1532176c141091a120c0d184df06aa096c13182eb08ca046a175c2ed123505060a0835b01e61c2c37482eb04b6137c24d42eb82820d6c079825b05d6098c48d827305db09ac2e742eb81e61c2c3719263002659b4173426199ae15ac8c992c526f5050639587310d5a1ad412d826105d6166499585c90b960b9c03b8c8f1102050413880771bde))) (q (ReplayFast.packedGroup 6 0x2160048b9680c715d45c24049801218dc024845f002e018c00584b7003e235cb3c4063801218dc024845f002e15f41f583df07ba027427d40498092002c00486951086007c31b84b70d0222a400b40499086002431b80630a7e012203dc3ed03f1012625b80490e661b7c00f83dd12fe0f7a031c4e500921ccc031808500f619a2042c3df002e15dc457889b0fc6608c16081c509be082c30e407b89ca01ec03183df0e76151427283dd07be187431683790c9d01ee02487330dbe018c1ee840307be1cec25b867f0d3e1bfc44b88911106056c47f862d0c3a137c3344049809215dc00b404980f614fc03182e709ca0124160937f21ee528c3119349058e386a024c4f1009101ee1ef806307ba12dc33f8885049d018e1f083dc80930f7c39d83e307b900e6187807711a500ae16b8b1e80470fa44c0889b2359007e01580d10056018c26f8cbf0c5a008c0748161003e012400582f300721ce4349943304562ed409f8b2a80c700ac00f804900160bcc0118ca700c601ec5aa4063803e012400582f300721ce40158023027e0b5c5da81a1044e018a01cc08b0057007c024800b05e6008c00480970e7e024401584df00722eec65e8cc5044e19ca01cc01f0092002cb42800901221a5421c8def202100ae048801f0092002c17980970e7e008c0158bb1044e0b5c609890d280100ae00f804900160214048809705e600e400f80490716000400f804900160bcc04b85f52d0a002434a8541245200ac913844927961f1420040858122025c004800d010a2eea048c13f003e0124005800901222cc404980168123007c024809f05ae007c024800b05e6008c11580970e7e002434a80d30cfe0244b4640d389be489c29e848323e2183428581332441027e00f80490016002434a809f01c25a3c91385771945027e004813f012e007c024800b0d2a0bcc2fa809f16625a2c9148285108e0b5c591935d161d027e04b801f0092002c004869505e6008c0418f8105ae3074b42892a812f007c024800b00120b6c11080938aee083a048c663183902160118227003e012400582f300120b5c60e80c72f864adc9fd407b9f020722031c0c72801007e209801f0121015634f96aa803f007c26f813f0012018c59880551989018e0318023045e01ec1e08cb10aea32fa03dc06300461c5c11080630e7a4fac01140638012018c1f08cc480c704fc00483e11662015600482db003e008c5128664803f01ec00f82f300aa1d0c0118413001202142a48b3100c6020c60e841d2fae0d8464186ad092e56440df95d7319e4b643218187109e0ed4177408588260214048c009216a0ffc21c8def1fd1021603d8023027e0214595816101061f74065986280c7018c0114085827e008c02a822f00ae01ec00f82f3004601541178413002e0f843ee8ba32ede0a943f385ef0e3e0d8438388770382281a03dc02300aa00241178413195e328c653979d0ae9007e01180550826002400f807b194a021409f85e90e2d0216011801f00f6329402a862d0d7208bc209905126d101ee02a807b010a008a03dc01f00460154004800d198a3d9cbd28b310a82335200fc0230826002400f800d1ece2cc409f90b50012007c02a8023001a3d9c598813f177617d435c822f0826238cbae8c1d0c4e03ec03d83611126266c12d948509324cba045c009199d007e02a8023003e02162fa8ba2803f0154011801f027e2ec464f8ca2803f2c9c00f96bb194d007e02a874300460f84bdf87eb10da007c4508c12803f007c5d883e10c86321c36f8b270d72104c828896f12e201543a180232f7e1f943ec800907ee05cc8bc826f1145007e5d88b270d72104c828896f12e201543a1802307c25efc3f388770f661fb41178403072a022c60980fb291205bc5d184f32ede46f42f985f10c5219ec3cd841d003e0404042408b8e865efc3f5886d25b901560d3805505e6022c1af8f670045022e02a808b070a060c09f83db034e008c11080d1023e0844376408b80120b6c09f83db05e60f4479280d080ab152401181a706be020c00482db082601541b0840b020e0f1422a87690fd61f7202ac1a706be008c041800905b61cf420e40238a060dd400487a10fbe008c005804900aa08b402bc3e10ae901563ef8023001600243a7813f11be012402a83750f4215d42814023804600243d087df0aee140a011c2f30116024c011837500121e8416b87050c5e015cabf83ed10d20244276409381160bcc1e1802385ae008c2048704804710841ba80090f421cec16b837f0e0a1d4431788a100ae1a84436802302ba1b74170409190ee263c3ef408b86ea00243d0804907c213ec1168054810b1ec43d282972f0e0aca03fc853125901d69ce98ce80c7039c31782b905ce002c179873f235650cc43392cb25c650fc146806300d210e48f08afc80d30fb442383bf113a2252031cb231f02321a02bd35d0f7101563a2822f027e1d3a01cc1670d7211b401c88d705ae2374a3480de8073059c35c846d11ae1cfc57e822b05ae237431780e70d26037a005c38d0a7e108400485490a8a041416b803900aa002c2e6805727060a2a02bc00b022a00241c685450016108429f8549020a0b5c01c80552a2e3e8a005c009071a108429f85490a8a041416b803900aa002c13d826b00ae23ac16f86c930b661242e593d30d32) (q (ReplayFast.packedGroup 6 0x3ae13580ea81cb00242a48694816f1ff400b406d80c210cc42a806c815709ac05580b70b4e0394031841f113a537c075c155003d039617382c904e2125c23a80b704d6006444e8def1dda03942a3853d031903960f580e3a48606fa05bc26f015602dc042826b01be018ca6f94e12aaa606c93040df8616007a05bc0b7027e37ba06dd0932ec611c48e4913d054e585205bc27105ce0b0c135909320e2125c06d8019002e065c32e80b7113d036e9ab80ab9dd609bc13580ab0046021417382c304e209cc240849708ea006442d8023010a07b409f8e9320e202de6d7853f133902ae138827304de09ac05584a3090237bc0f98eed015204d406d40af80120ffa055c2d70156114426c826b04de021444e80da815709ac13780850152018c16b80ab04460d3c2188f50815707c4135826f010a02a41288063015607441398927003202bc396929f0ac102be04280a900c63d4413183510e6e173c45b40a98476007a01bd7d52ece1d54a8e87fb0eba06944d6803706e65522036d7672faa51ec0d2865e803302dc06f80190012027c1ff401980da186c2f284d1003101b6135827104de02dc2c380a909020b2403689cf015e1cac40986ad0d2902be05480b701be09c4135858704de120472883ed08320b2403689cf043a0d6c21e40a981be09ac138826f016e25d407180af1dda02a424b80e50e561c2477886f307ed03962c382751ca21cdc3648a348153038c05b826f139e02a434a40e381be09ac138826f016e25d4070813f055201dc00b87fd0d2a4d5442f86c904da31e4bea801f105e3bc47c383f7020a142c871830d22c9037e135827104de25d4849907f20e202bc9508def009619740cb80c3827e005a054c6d3015237ba05bc26b016e25d406180e10946037c00f878b0262038a061c97504e65d9c06f80e100c241fc13882d70eaa007c3c58131105e11fc30d8019063a13044d680c324da16da071c0e120fe007c417878a81bf09cc13889752ece018432080e106520d8491587fd01be0c4c0ab40e184de5dca06fd22b12ea36f403081fb2faa079438d40b7815e227495095b5016e012c00d80db803e20bc11d40b7815e4a84025826f004502a604889cf013f002c34a40918072007c042806f1dd610840428063003e00e411d929f11d607c444e841902c24a0c2d493988073013449494d9007223848958549123101c62848cfc807304fc210827b009a5364135806324a6166c20c8071125200e400f4089803e0d941b98d011a0a3dcc236403983a63bac0428919254211dc057852f0a6623aca0e816114225fd48c987f1134a00e40a188b880e3074c775808520ce4a3c0598359289e02a4057872b0e624e2c46588eb0a9a01c40b0941d08d25fd40cb87f0810b203427f9567084101ee39d927a80d3123c08c406380c60fb46f740639bde070c031837f05ae124c44e894d2d5e0efa031c8471bdd008e4ef801e802f005c008c01100460e64004821500f6004401183990012085402484bb04fe4e6c1f087e710ee58fc06840238022002410a80490196002c17384bb04fe4e6c1f0948b0fd21fb43f382b10f9e1dac3d98877165e0ad41d1828d0c8603ec96c9485049a14fc1a4834b02fa1a941a182e91f0e0f3c1e5857701a10046024806300460044580802b00122d7a015c73b0afa0fac0de40118022018c024800900162c2cc28808507d6159c44d95af2d0a2e12011c0631bde01240658413045e1d0ca008009143e5efcbb780b71fd21fb431483fb0ed60e5408480790fce1ecc2f7822f0f6a022415a82430425004600480110826018c6f780490196287c7f480db07f5004600880090e7e01240318023161a519c0154023a83a012403180cb1bde027a008c06300922c040048b5f143e15f42b380231136263c00840638092032c031873f00d2024400480db16be037c5a785f501c2193206fc0490196018c03480910012036c5af873f01be55fc070cb5510d221dc43888150aee19fcbf384bd16b2125431940df8092032c03180690122002406d862d09be2d4a06dc39505ce0ae439f86b90092036c3f5886d0c9e193431485f50111036e3ee87d50f1d022611787ed0fce1dac3d98109021620ac07180e501121d5c3ac87af0f3e0a5c15a82b307b22142048c0090121027e2bb900a812301a41e3806301221ae400f83f70d022a0c8e6409180922d7c1179799016e2dfc2fa84df001901a6031873f009202440048069169a00ac96e87b7287d01a6004809100c61cfc02482d700d22c7c14691c28127002434a409180c601ee35c86f701265072031c063010a012403d808b0786032c0048b5f170e08bc3a193e90f6a5efcbb780b7041a16ec3f487ed0e4620dc3b581091056229c29f809d17162e44278852880c7012403d808b0786018c03d808b0e761bdc1e18049019614fc04e809116b22d545ab8571129213c444d89990ed608240ff810a813b0b9c2a281bf0c8603ec2ae94a307ed022e16b83f307da002c2c5407b81160b5c459808500f6025e1f3801e80f71bdc58e858b0c5e01ec9708b8e8117025c045406396ba08bc03140978092032c00f83e71fd204b4c12809116aa15dc8e24091809208bca4585751701022e00f8049019602140568b5f045e1d0c1ec8fe92f321ed405b812d16fe090c2f790af09be603c00680a12069) (ReplayFast.packedGroup 6 0x21e4bdd80a4804f0ba4a5b8067003a00141739557118e01ac1e182830006003cb1b835d0d3a1cac39882d5051a01f41d3843f0e1611cc9c58025080612cc71081b7002e08b426187e50fb2009c1cf8d30804f1f64695815b05f20f243168d24803b0074250801d0aae262a00ec01f04f60014141903f003a04fc599800f20d1007600282e704f641fc1628283003a144c0138c811ab9009e13d907f207e144c06f8c81093227848be401d800a0b9c13d907f058a0a0c81f800f06662f6c1b18bc3265e12644f0401987b20f945ed4005800a0a0c0028279000a107c142800305ae0064031804e80330014013858f003e107c00c8093062d0066002841f00060a1416b889530e2009c2c7837f0b56131400e92b300be51743eb870b03ba0062045c88f054239547be405f84ce2652013c005083e0a14001802705ae017c45288f71129017e16b8279083e18e4027821f1129013ea698eeb01b5009e141800585ae000c0028027009e0d040c4823f062a089c21083c327f61d943c3801f01a215ec0f4404f80060014013804f00be022c5d3802b18b5022e31788a101ce21c4a1a876b166e2c2a02fc04f000600140138059856e007a027c01f0006001401384210012003c1fe854101ca040c2ce818100de02ac00c828b19be5a1424288cc804f00246068137024a009c0048c730952089c073810b0eca1e1c00f84210786013c5cb80090952089c6eb859d28da3772027c22702161d943c3814703c2081c2e340058012000c09f8847009e00145cb8c73095234c4147808304561c92027c847027e0c5400b834109560f24115828f009e26f41de404f908e0f241a0828f027e12ac02780591e8d0016210801f108e04fc0018059011600142938c3301061b7c7b086a30196316a002d35d017e1d32001c1a70012003400180050016017c4238d1905ae4d74627405f800a002c2b28009001a069c5f4802b1aed016613d8421027e211c05b40058006001402c809905ce003c96c828704f60024050903f013a04fc60d905100be14fc92194f5309242b204ec5e912123fa204cc0050006053a02cc1bf07860164002828705ce000c004800f0c8603ec96c8075214e137404e805e80eb003c36b8f1d0a92096202cc2e70012069c00785651a7a033426187170fce35fc3d9810525b100160018009001a069c00285ef00b201d42b28ba31a7901d62c3827d0012007c1ff854900de03c4075809880b300142c3827d000608948629179239a0c9c00f400580125e7400780030516090c0d38009001a1cec00285651a7a033422c87b4800b000c02c800f051655ac2a48005166a43fc8d091852586014a002c009000901661738f61011a3d84004800f0a922cd4002c075140d000e004800d001e0a14001827905063e3479e8f370b7617540cc885d24aa00dc17382b9000a457c3b8825507ce01647bd833703963db409f83f707264b6c0ec81de806f0a0c20f80971ed9000e13c8037020e107c4f489e706c2069c004800d0e76003c04b82d706fe0e2c8e491011d5e431400f8c4f19e22da415e85d5033218bc0ba874b0006165430b8291224e1a54150891d215d041e2b28009001a069c69e80cd07c2130c38b87e71afe1ecc22b8105851a116415a403780f200241c682e704f20ae400f979d006e0fdc087824702220414406810706360432088c38d003e091c00482790632006c086410f871a09e4007909921d6014c2da84412ed10436007810d299e45a402990fa820f0a0c173800f020e0434163845b2452014c888410d801e5d9c02988f0820f24ac3aa86cb03b104160078f272122014c81740f1a176181c307800f2f3a2cd486298cf082e0fdca67821d0b220eea075c01f03e6533cbb9832700c102667fa809881c30c9483240b7803e054caab806f29be0552055c27b003e144c037409f8f165dca037c06f067a42ea036d2d9037d014e17382b90baa557a01bc00f23923db4862910103321e9c0ea402798e63034698919b095100660688dcf0bb1003e01b867904de09ac00c82c3020e0b9c0548421110203ac1f6800e8033009c0298545092e09ac05580e10032151c4ce84830275014e00580ab006e002400c805302765a32029c26b015609bc13880270a8e005c22187fc804f00dc13580ab01c209ccbb386bd04e219e413780270ffa1904915832902ae01b418997d4804f09c4135827304de009c240849708ea02ac83f80e10012007c1ff892f027e14fc59940278826009c005803704d602ac070827304e219e4004801f0f16014ca3d968e804f00dc13580ab01c209ccbb386bd0cf24584138875504de1ff4320922b0652009c0ab837d09d6438a01bc26f04d600240558037016e03c403080e120fe161c0e3809f05ce11d424b83ff04e20b24497813f28f614fc828409f8012027a078c00905860b9c0058695003e041c13590ef1fea064205bc0b701d70b0c173842111023d7c0b183ed0a8e54cc78e84df03b502de13580ab01e2018201bc0eb020e00dc13580ab04e2151c05b4037821a03ac0838105006d041e161810708420b9a01bc58704d6002405580190276038400f869504e214fc43d8036821b03ac13580ab0219041613580ab020a04360118061020f0e9c440410584d6002405585c92ae61c8400586c920fe128c24b8f6281e30024077c5450d29)))) (q (q (ReplayFast.packedGroup 6 0x4c00282b9001e006400494cf07fe04fc90f4019803e003c7b0828b2ad60024001800f001a468487f91850d024bd48d194d91fc1004e00186b90032004c16b808c802700641b08005001e0a2c00985cd00fd004e009813f05ae007c0048bdc8033004c0c78005058a0ae400182d7005e09e41198385035a06c424c801f12ee00f409f80190bea10da01ec00f00863bac01e80451eda419400a90f90632425a022d46f079a0f64a448d068087003c3fa922b002a23bc84c402f85ae004c002800f0516007cab5813f2c2651bc8bc40138026001400482d7000609e400f956b005e010c8e483e707b20ce45af820506e60e22021c01f0d7217d425c80171ec2020c238837707b245ba017c0030d724144bce917880270b5c002806d00061ae41c980130a99009e34a831680270b1400788c0800b09ec1418005002601940d782d7004d004e1628013000a0a0c13d80df076a0ecc4f082d7004e010c2c1402780061ae481f872920a217d425c4013800a01dc141827b058a000c35c800f054616a400980df004e2784aab90690611004e00788c50025009e002828304f60b1400186b9001e037c42b82512c6e16b42a64005800a0a0c13d80030d72002409f8027074e007c0a986950475009e16b807728b20b1c007843b004d001616b80ae800700bc034800907fe01a4173804500d20b9c1638009005e001400183af1459000e03482e7058a00bc02f85991fd6088c09f807300060014007828b00ea555c71086ad1465017e002800900d20b9c02f802e80e70014004806905ce00bc307807300bf017c1fb407380d2184c0df405f83b20a6c44640038b9a01a413e827905ce00140078003009a53644a38078800709f413d8003142201a41738073058e0b1402f800503fa133c004853f0276386c0b0863511d501ce034827d04f60b9c002800300f6284202fc06904fa00bc13c827b05ce0014001800f27f253742cb894700e6017c5084073a7f2166400f94dd04fa09e413d800f21ea3fac9a498cf13f209dc1ff885f03de01cc038c165099a0c4404a406d801e0a2a034c00b0009019e1948e1480b701c40b2402f80d209e4002800b00d2000c036807d04fa01fc13d802f2c26016c033922880b709ec02d402f84fa01fc017827b1ec2019c495805ba9ba3924190801e805f0b9c13e82b900fe09ec508800f08e207f42678ff3230a441c8ee802f00b61754213808700ce47c2043c12104f6537474b81291c9101fe13d903480fb173403440798fe64a82036c2e700d20014036807900f714fc257407991da01a2036c8f501c60b9a034c00500da01a483f828300ee493403c81af00fd01e606f80230b1210ba03bc0b1016901a6036804300ca0014007828300d2029c06f8023024e19ac09f9557060901b6002800f00da22cc03b81d7004601e4025882c80ef0b9c775800500060a1436986cf070e036c467801f101a0c5a036c005015a000c007907f0fea01b403b807b05160e4400f83d907ce08a419c407b80da003c03d4077800a41fc036800f218a01dc03dc38d051501de83f800f05ce0a2c1c386d30d9e007c1d088cf06364542036c58711660a141738079058e38ac07a406b839a434202fd2d902d900961d38307054500160048004803b12bca2d4019803e3db48e490c508e206c4832806b06620c648d783a10fae4542002c019004a0074002800300be0a1409f8279070a007c0e583ff2392431423881b120ca0cc4051806ba18a0cc477595550b6259a4809405f803a003c02f806d00d60a2c0eb8485004501ae2e6805f80d6017c00282e700ee09f42c385a107fe008c42d907f058a3f1c11182a3039e5e0c03cd231003d01de00c801d000640d4036c00500be0ffa035c025035206140c1821d00be0074002800f0bda37bc7d28fe1201628a428c8ff30b9a0a2c0eb80a9004611242ee84071fa60eac39b405f827e009200cc025027e001400c4025800a000c02f8009004a01ac041839b07c212a2035cb5d07c22e5a012c00300be12ac012800505ce0ae4007910100b601ac8e4827d0b0e0a1486291cd22f216fc3ce925504a6095c19b85d710f2020cbe38b5c80d70094001805f003a17bc23781e28033006400f405f8012001400e80251eda017c7b08097172e476c6b540678646007a02fc025003a00140df8003050a3db407c82790fea2294173800f25b227f479b8e490656007a012c1bf004a017c00e800505ce003c96c932d074e019cb3a88c325fa3d82033c00505ce017c012806d019201ac00b80670bf101b600792d9265a0a6c32180fb09ba02e4256406b804a01ac00b8067059d01ae117802507864ddc3f6876b0212032c00b8db300cf03b400f4025895600141e1800300ce0e6c024822d001212a42d285750049019e041801680bf153402f85330a62021a02fc00505ce0116007806c804b2e1404185d8803b009400e8005015d009609f801d000a0a0c13d82e7001e0094022805f07e206fc96c83a70d2a02a202fc07707ed013e22593030836067c43c807b0149009e23981be804b0074c3c8287000a0a0c13d80790006003ca5b806b1f9a0094059801f25fa052c21982f714790096a5b801d072e0014141827b004e00941d38702804b01ac00e839730f2555c1e180050506000c007830908e653bc2d4866f2c1e0a8c012802d0836) (q (ReplayFast.packedGroup 6 0x42441958248805f5da41b083c3001e00bc883906b2132442c02080f7205e0cac4fb82490f3a1e8c3cf87470eb61d2c095402f801e19d417382b900a60754b03873f0f561d6c01790d921a261d420280352b762044771402f83aa49543ce87ab0eb6581c39f83610066092445695b9065a0cac115880d20f65334b354015803a0f0c009802b05ce0ae4007848f08d21fd44e58fa90e4e014c0ea96070e7e1eac92a87f90f3a120c23c81a500d60054adc80ff04563ee47ff82412d8e59aa00ec2ad001e004c84c848f078602f43fa802b05ce0ae4241848d21a24bd43934013802600ac00e401380560b9c009802e807b0dcc00f403980c219041949772805714f401380090a8e00ac01e841f06fe09e4a098ebb0072007c18b9555060100f6210802b001200c601383fc8057151c005800905ae14f401380630072107c00f869502ce01bc13e956b006261c4015403182ce002434a88d5101500ae29e854700c600e420f802d0a7a151c0318039004e002420f801f00161a540b3806f2ad609f401580310a0a23ac480983b1bad00e6005800905ae009c210837f04f2504c75d8895003e022c18b402b80560b5c013800b0a8e00e46008b070bc2034401e81a080730b5c01c403d8e7218bc073822b007900e600586f70d2a5a14069402b804e002c2a3802b008a0342015c5470016009c01c802b02c2011600f816702a211b201cc00b00b2012401c8411003d010e1bf9636807b1a4c24e4039883e0d3400f402f804e090c1738005001204fc00b802f00720204277822d07c24e6c3f487c902c2007cc21968d029a0cd201cd56b004e0b9c002813f0276137c96681f727f21664860402f804e0b9c2a28004804f0b5c0138029007241fc017800f043e04fc48e897d054204c42d4830506fe505201cc02905a100be01482d1000a00a401388f720fd00a600783ed005200bc01c8003000a1ae414f829d032a1684c3c849080730fb4014802f05de007c20f800f091e0b5c0eb829d047604fc48e402f85ae3d52014c2d70052007c1f6841f0786009c007802f103e23c404f806109360ca42608641027e3d0ca239513066e166c01c8469091e2ab4145847d135900e6007800302a61ae432b828a805f007c20f8027005e000c0168373018500c603390950622412a017c3ed083e009c007802f0062126c01c873109a20d7405d80512b2d00e671584188063107c007802f004e04fc1ab821d2b2e0144781402f804e15140148009083e04fcab5827b09be00b400b808900a2131a014c00901de00240cd8002804f0b5c017889d00c6534c0428009003e00a420f838d06fe180c0134029801e00a4a0a80a0805f09e401c4029801e075c04840258a1e078200ec2e70012004c1ff90b51fd209f41ff90b5239209ec0e5956b05720066007886080270b5c47a80131dd609f467d827b000a11a415c800f003e4bcca6c859b003200242a2854707ee4bf406a937f027a23aa00cc16923923db48328031032e0ca400a91028027003c00987f30e19004e47a8eeb04f2464c67d872d01ae013447a85a31dd609e48c98cfb20b222740b0976b1c15001e00d828a800b00647758005003e007400985a7004a09ec13c92f329b2016c2cb95ff000e395c30c402580320074009801b00320074009800f051612841cb401d803e0064775828504fa161c00e84ff2ace012c4169230803b161c00186b90b421124143827d050a007c00280a900460ea4012893f0a9e057c8d19059066257aa00cc019050a09f42c3801f00525dcc83f8061003a0ca4320402985ae006400f827d0b0e0a1400186b9089216841628029004a3fac11d89f9005e14d40ec402f80120fda012c2c7001e0092014c01f0d7240fc671923100460e841d9868513f2035200ec019127e0a1c13e8005090a430c25780290bbe1a442318541059a118200cc019058e0b1400982d700061ae400483af07fe0fdc39b813f075a14d200cc003001e006400e85cd05165d9cbb9848b01b100760028003050609e4bb3801d0eaa17d400485411d76034400b8061010619fc17a4019800a006414181f48033003c96c800500061ae400c827b2ece5f54bb986bd08d601844d688b12b6500660168005142212bc00792d905ae000c35c802e80270b5c00280030d72003c00992d90032010c01e8f6b20fe09ec0048a11009e1504257403d800a004c00c8043000600f42fa80a1001e4b6416b800500061ae4b098a11260612d2021c28304f2036a017c541005d00f600991c90556006400792d905ae001400186b9227a0a9c01d90eb234209ec67d8a11095e14cc0da802f8012013a00cc0131dd6173483f400585ae001400186b9011a069c15c8009001a006408e801e8033002400680190006069c39f840d137e34d406680e90c5a49eca4b8797286621ac4388905018203143be883711061dac09f92af169e0174017803d02ee526402a83a50852067201ec0c50182003cb3584251cde05c4080819c805f003c88791d92cd5006600181a70e7e003c2f78285005e103469a862d0c0221ac43888831042574cabe90ff23b217fa002c0030d72023400285ef003200be00181a721b63dbcad5878f009204fc22e401980060a1413e85870bde069c004800d12c6122469986c521760f0c8c286492c7e2632002c00f25b2000c35c82d7011a) (ReplayFast.packedGroup 5 0x8ac1738009001e000c00d9277007a53340188c490086307a018c2e7007a003c004808307120514144838f006e58da012c2e700160b9429385fb0bea0b94173800b0a4e1cfc0048701004a21ac434888310ee59f435f40258c9a0b9200ac0090062030c00a837f11d1005601880150056000c0198b1f0e0205146148ba918a2150406386a103720f4c2fa8c6d034205e4113878d272a009410040338056000c36f80170a82068433f803500660afa01ac0030cfe06e41eb857b112e226c441878d2fda00ec1724031801200d400f803f18520dfc0188420807f002c63987010456051439f81750d425b140d04035802a002c01a82e5068208ac39c823701964e8401382be806b00d40158002806b00d40d0403b8a7623fc2fd40358e76005436f867f117e009c019c0970f1200ac44c8b9f10da17d43264015802a2e6c0138032802b002461a82e3100a025c00a8c2c8067002461a81a1100a30ac11782e300ae30b2017c01f028e0dcc0009058805b002462884df18c1006e39f8739028900060168001003500b62a3801b8026006a014c00705cd006e00d801d8d72000a00dc0190036009c2c7401b8842007402893f9025e165c00d80dd08cd006e00e93f90b32108413582d72ad601440a980090d2a021400d801f00524beca998f2b1d3a513c1508071013600b409d8046803b10840a9806d0037001c1738285084200a40b34019800a0b9a003c009000e001200ac73b03cd004e0048007891a004c01582e70572003c247828b000e00547dc803b21323cdc97a8238802b120c003848f001e00ac009828b002a151c17382b908d25da400c8033003a006c8f6900f005e39c406597648067123c01582e7057200540038019001e004c14584691eea1d5475d892b13ee3c9c35d911b003d006ebb482e7057200742ea81d500a6006c92a86b91fe622ec34a9010803b003c478801d205e007ca679210803b0b9c00788f1058e007c35d83af21f628b418d86952221006ebb482e70572014c97a86b92faa0b1c0194019a3923db400c8fe8800f003c0158013091e00542a382e7057211a477597690036001c8e48f6d235e44040ea801d20ca229442d401b8516006c862403387ee0e4c1d7829b0d2a173c47c402f85ce5d9c16383af299e28b48b4831b0d2a48a200ec0350f5649543fc879d10fa03fc124814d0021001e009800f091e001a00ac479091a004c00a8eeb2ed20f0c01582e70572003c247801d21263dd407b803f1e6e3c9c7bd8f3d0656381a00ec48d091e00547758013001e00ac145801d08d25da417382b9001e00bc8f690eb221e481402082a70ee244f492a80f70f3a))) (q (ReplayFast.packedGroup 4 0x1e0048029071a1a54003801f0052107c13c8001218a001c19790ee800f007c008800f0002001c121823b0b0e0032007c2430022003c2f7806c8023005400f8001000e090c19d4007800e004c00880190da63aec66b801b2cd204e401082a08037004c1bf82e68033090c000801f0b3e42ba00ac6d30125004e00080110486004c0114011800200440798ebb0022004e2c3800f048601b2008c013002a107c00c400f891e028400082830486007c007801101ca0056121806f003d0046121801d003e61e4008801905ae05ec06782a1053a058c4208df6802361e4aab801f04860e040c98038801f40fc18f80e0801b090c6f1905680170044005800f001a030c24e84df0df208dc11380c70f2e314a008c00f001a151c008400b801e003423482e7001600240a2870118e600b439f80c30c5a03a45d48df118b9003e00682e70016002400781450e0231cc39f822b09be3174630808f0ccd003e0c7800d05ce005400f800b0012068434a858102ce247442983ed108e137c1bf80fd0772111c4be400d801a0b9c00a801f00c6002c00480c3001e005c25881030d2a0184000861e801f000c00f86850341003600f81a1029a0684006801b001e0b9c00a80630c7e0024380857b0e1d003600480030cfe00f40a2800d07121c0200dc025001f) (q (ReplayFast.packedGroup 2 0x9c0048421078600040248373005e0da422e86810bea0bc2000c029004e002400f842107fa018c000800a800b00a40158029003e0004013800908420ff4031800500170394081861f007100160148027003e000c002801706e61322002c01700520014317801f0006009c073880106e61bc2002c0050015) (ReplayFast.packedGroup 1 0xe00a40158029000a000c004802700020dac0178048801300a40018005003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39359 : (runProg 6 (evenMask 217) (s39359,get4 s39359 0) p39359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h54 h84 h86 h88 h90 h102 h104 h106 h108 h112 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s39359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R (R Z7014 u54 54) u118 118),(R u1 Z3 1)⟩,⟨(R u15 Z727 15),(R Z4604 u102 102),(R (R (R Z7792 u54 54) u110 110) u118 118),(R u15 Z727 15)⟩,⟨Z1553,(R Z5176 u106 106),Z1553,Z1553⟩,⟨Z2678,(R (R Z6022 u54 54) u118 118),Z2678,Z2678⟩⟩,⟨⟨Z154,Z3859,(R (R Z7150 u54 54) u118 118),Z154⟩,⟨(R u84 Z1012 84),(R Z4804 u102 102),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1854,(R Z5519 u90 90),Z1854,Z1854⟩,⟨Z2978,(R (R Z6343 u54 54) u118 118),Z2978,Z2978⟩⟩,⟨⟨Z354,Z4110,(R (R Z7351 u54 54) u118 118),Z354⟩,⟨(R Z1282 u90 90),Z4910,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2130 u106 106),(R Z5636 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3200,(R (R Z6711 u54 54) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z543 79),(R Z4400 u90 90),(R Z7648 u110 110),(R u79 Z543 79)⟩,⟨Z1426,(R Z5037 u106 106),Z1426,Z1426⟩,⟨(R Z2370 u48 48),Z5767,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3437,(R Z6870 u110 110),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3686,(R Z7049 u110 110),(R u65 Z28 65)⟩,⟨(R u79 Z754 79),(R Z4662 u106 106),(R (R Z7842 u54 54) u118 118),(R u79 Z754 79)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5434 u102 102),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2744 113),Z6078,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3881,Z7201,(R u1 Z201 1)⟩,⟨(R Z1072 u86 86),(R Z4825 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1896,(R Z5541 u90 90),Z1896,Z1896⟩,⟨(R u63 Z3025 63),Z6482,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4158,Z7423,Z406⟩,⟨Z1300,(R Z4966 u90 90),Z1300,Z1300⟩,⟨Z2189,(R Z5678 u102 102),Z2189,Z2189⟩,⟨(R u63 Z3239 63),Z6742,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4448,(R (R Z7685 u54 54) u118 118),(R Z590 u44 44)⟩,⟨Z1469,(R Z5093 u102 102),Z1469,Z1469⟩,⟨(R u113 Z2530 113),(R Z5793 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,(R Z6897 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z7097,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4728,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5462,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u127 Z2850 127),Z6134,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u22 Z250 22),Z4002,(R Z7244 u110 110),(R u22 Z250 22)⟩,⟨(R Z1154 u24 24),Z4857,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1977,(R Z5563 u90 90),Z1977,Z1977⟩,⟨Z3093,Z6558,Z3093,Z3093⟩⟩,⟨⟨Z459,Z4322,Z7567,Z459⟩,⟨Z1366,Z4990,Z1366,Z1366⟩,⟨(R u112 (R u108 Z2275 108) 112),(R Z5717 u102 102),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u63 Z3271 63),Z6783,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4517 u102 102),Z7722,(R u79 Z646 79)⟩,⟨Z1499,(R Z5120 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2551 49),(R Z5820 u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3543,(R (R Z6930 u54 54) u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3799,(R Z7124 u110 110),(R u1 Z102 1)⟩,⟨(R u84 Z951 84),Z4749,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1813,Z5487,Z1813,Z1813⟩,⟨(R u49 Z2921 49),(R Z6219 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z300,Z4046,Z7280,Z300⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4878,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u104 Z2062 104),(R Z5599 u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u63 Z3140 63),(R Z6659 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z496,Z4366,(R (R Z7610 u54 54) u118 118),Z496⟩,⟨Z1394,(R Z5012 u102 102),Z1394,Z1394⟩,⟨(R (R Z2342 u110 110) u111 111),Z5740,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3380,(R (R Z6827 u54 54) u118 118),Z3380,Z3380⟩⟩,⟨⟨Z692,Z4572,Z7756,Z692⟩,⟨(R u22 Z1515 22),Z5149,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2624 113),Z5879,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3596,(R (R Z6980 u54 54) u118 118),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R Z7031 u110 110),(R u1 Z9 1)⟩,⟨(R u15 Z732 15),(R Z4616 u102 102),(R (R Z7796 u54 54) u118 118),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5190,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2684,Z6031,Z2684,Z2684⟩⟩,⟨⟨(R Z165 u20 20),Z3863,Z7162,(R Z165 u20 20)⟩,⟨(R u84 Z1016 84),Z4810,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u108 Z1858 108),(R (R Z5523 u90 90) u102 102),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2989,Z6411,Z2989,Z2989⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4120,Z7361,(R (R Z376 u24 24) u40 40)⟩,⟨Z1287,Z4918,Z1287,Z1287⟩,⟨Z2135,(R Z5654 u102 102),Z2135,Z2135⟩,⟨Z3210,Z6720,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z555 79),(R Z4412 u90 90),Z7654,(R u79 Z555 79)⟩,⟨Z1430,Z5044,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5772 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3454,(R (R (R Z6879 u54 54) u110 110) u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3701,Z7057,(R u65 Z32 65)⟩,⟨(R u15 Z761 15),(R Z4672 u106 106),(R (R Z7852 u54 54) u118 118),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5442,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2808 63),Z6091,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3885,Z7218,(R u65 Z221 65)⟩,⟨(R u22 Z1082 22),Z4836,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z1919 u102 102),(R Z5546 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3049 127),Z6490,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4168,Z7443,(R u1 Z415 1)⟩,⟨Z1304,(R (R Z4970 u90 90) u102 102),Z1304,Z1304⟩,⟨Z2215,(R Z5692 u106 106),Z2215,Z2215⟩,⟨(R u63 Z3247 63),Z6747,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4468,Z7691,(R u108 Z595 108)⟩,⟨Z1479,Z5101,Z1479,Z1479⟩,⟨(R u113 Z2534 113),(R (R Z5799 u102 102) u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,Z6901,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3742,Z7104,(R u65 Z65 65)⟩,⟨(R Z888 u20 20),Z4736,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5467,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z6154 u110 110),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨Z262,Z4012,Z7248,Z262⟩,⟨(R u88 Z1161 88),(R Z4861 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1999 u40 40),(R (R Z5567 u90 90) u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u108 Z3100 108),Z6566,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z472,(R Z4334 u102 102),Z7578,Z472⟩,⟨Z1371,Z4999,Z1371,Z1371⟩,⟨(R u112 (R u108 Z2287 108) 112),(R Z5722 u102 102),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3319,Z6807,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z657 79),Z4524,(R (R Z7730 u54 54) u118 118),(R u79 Z657 79)⟩,⟨Z1503,(R Z5129 u102 102),Z1503,Z1503⟩,⟨(R u113 Z2575 113),Z5837,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3566,Z6935,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3827,Z7128,(R u65 Z117 65)⟩,⟨Z969,Z4755,Z969,Z969⟩,⟨Z1818,(R Z5493 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2946 113),(R (R Z6226 u54 54) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4066 u90 90),(R Z7289 u110 110),(R u15 Z309 15)⟩,⟨Z1235,(R Z4888 u106 106),Z1235,Z1235⟩,⟨(R u112 (R u104 Z2074 104) 112),Z5606,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u127 Z3154 127),(R (R Z6667 u54 54) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4374 u90 90),(R (R Z7630 u54 54) u118 118),(R (R Z509 u90 90) u106 106)⟩,⟨Z1400,Z5019,Z1400,Z1400⟩,⟨(R Z2347 u111 111),Z5751,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3395,(R Z6835 u110 110),Z3395,Z3395⟩⟩,⟨⟨Z696,Z4583,(R (R (R Z7764 u54 54) u110 110) u118 118),Z696⟩,⟨Z1519,Z5155,Z1519,Z1519⟩,⟨(R u113 Z2635 113),Z5955,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3616,(R (R Z6990 u54 54) u118 118),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3674,(R (R Z7036 u54 54) u118 118),(R u65 Z20 65)⟩,⟨(R u15 Z738 15),Z4628,(R Z7814 u110 110),(R u15 Z738 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5420 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u84 Z2691 84),Z6043,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u84 Z175 84),Z3873,(R (R Z7170 u54 54) u118 118),(R u84 Z175 84)⟩,⟨(R u22 Z1027 22),(R Z4814 u90 90),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u104 Z1863 104),(R Z5532 u90 90),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z3012 u106 106),Z6439,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z380,Z4138,(R (R Z7397 u54 54) u118 118),Z380⟩,⟨Z1292,Z4953,Z1292,Z1292⟩,⟨Z2144,Z5662,Z2144,Z2144⟩,⟨(R (R (R Z3227 u110 110) u118 118) u128 128),Z6728,(R (R (R Z3227 u110 110) u118 118) u128 128),(R (R (R Z3227 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z567,(R Z4420 u90 90),Z7661,Z567⟩,⟨(R u84 Z1440 84),Z5050,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2515 49),Z5780,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,(R (R Z6883 u54 54) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,Z7067,(R u1 Z37 1)⟩,⟨Z811,Z4692,Z811,Z811⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5451,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2826 63),Z6103,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3978,Z7227,(R u65 Z232 65)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u54 54),Z4847,(R (R (R u22 Z1098 22) u24 24) u54 54),(R (R (R u22 Z1098 22) u24 24) u54 54)⟩,⟨Z1929,(R (R Z5551 u90 90) u102 102),Z1929,Z1929⟩,⟨(R u127 Z3061 127),(R (R Z6526 u54 54) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4182,Z7458,(R u65 Z440 65)⟩,⟨Z1308,(R Z4978 u90 90),Z1308,Z1308⟩,⟨(R u108 Z2223 108),Z5707,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3257 127),Z6755,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4480 u102 102),Z7696,(R u108 Z607 108)⟩,⟨Z1483,(R Z5105 u90 90),Z1483,Z1483⟩,⟨(R u113 Z2538 113),(R Z5804 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3525,Z6907,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,Z7108,(R u65 Z69 65)⟩,⟨Z935,Z4740,Z935,Z935⟩,⟨Z1787,Z5472,Z1787,Z1787⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6162 u54 54) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z275,Z4020,(R (R Z7255 u54 54) u118 118),Z275⟩,⟨Z1168,Z4867,Z1168,Z1168⟩,⟨(R u104 Z2006 104),(R Z5574 u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u108 Z3111 108),(R Z6587 u110 110),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z478,(R Z4342 u106 106),(R (R Z7586 u54 54) u118 118),Z478⟩,⟨Z1382,(R Z5003 u102 102),Z1382,Z1382⟩,⟨Z2300,Z5727,Z2300,Z2300⟩,⟨Z3325,(R (R Z6816 u54 54) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z669,Z4548,Z7735,Z669⟩,⟨Z1507,Z5138,Z1507,Z1507⟩,⟨Z2594,(R Z5846 u106 106),Z2594,Z2594⟩,⟨Z3579,(R Z6967 u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R (R Z7135 u54 54) u118 118),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4761 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1834,Z5507,Z1834,Z1834⟩,⟨(R u113 Z2955 113),(R (R Z6286 u54 54) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4084,Z7296,(R u79 Z335 79)⟩,⟨Z1241,Z4895,Z1241,Z1241⟩,⟨Z2084,Z5615,Z2084,Z2084⟩,⟨(R u127 Z3165 127),(R (R (R Z6694 u54 54) u110 110) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4383 u90 90),Z7634,(R u15 Z513 15)⟩,⟨Z1407,(R Z5023 u102 102),Z1407,Z1407⟩,⟨Z2356,(R Z5755 u102 102),Z2356,Z2356⟩,⟨Z3413,Z6842,Z3413,Z3413⟩⟩,⟨⟨Z705,Z4588,(R (R Z7768 u54 54) u118 118),Z705⟩,⟨Z1536,(R Z5159 u102 102),Z1536,Z1536⟩,⟨Z2652,Z5982,Z2652,Z2652⟩,⟨Z3620,Z6998,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z7042,(R u65 Z24 65)⟩,⟨(R u79 Z748 79),Z4644,(R (R (R Z7838 u54 54) u110 110) u118 118),(R u79 Z748 79)⟩,⟨Z1629,(R Z5428 u90 90),Z1629,Z1629⟩,⟨(R u49 Z2719 49),Z6062,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3877,(R (R Z7186 u54 54) u118 118),(R u84 Z186 84)⟩,⟨Z1063,(R (R Z4819 u90 90) u106 106),Z1063,Z1063⟩,⟨Z1874,(R Z5536 u90 90),Z1874,Z1874⟩,⟨(R (R Z3016 u90 90) u106 106),Z6455,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u88 Z391 88),Z4148,Z7414,(R u88 Z391 88)⟩,⟨Z1296,Z4958,Z1296,Z1296⟩,⟨Z2154,Z5670,Z2154,Z2154⟩,⟨(R u63 Z3234 63),Z6736,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z582,(R Z4434 u102 102),(R (R Z7676 u54 54) u118 118),Z582⟩,⟨Z1455,(R Z5088 u90 90),Z1455,Z1455⟩,⟨(R u113 Z2526 113),Z5788,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,Z6889,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3721,(R (R Z7080 u54 54) u118 118),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4706,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1735,(R Z5455 u102 102),Z1735,Z1735⟩,⟨(R u127 Z2841 127),Z6119,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3994 u90 90),Z7235,(R u65 Z239 65)⟩,⟨Z1129,Z4851,Z1129,Z1129⟩,⟨(R Z1946 u40 40),(R (R Z5556 u90 90) u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z3071,Z6539,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z449 65),(R Z4314 u90 90),(R (R (R Z7484 u54 54) u110 110) u118 118),(R u65 Z449 65)⟩,⟨Z1343,Z4983,Z1343,Z1343⟩,⟨Z2235,Z5712,Z2235,Z2235⟩,⟨(R u63 Z3265 63),Z6763,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4504,Z7704,(R u15 Z621 15)⟩,⟨Z1494,(R Z5113 u90 90),Z1494,Z1494⟩,⟨(R u49 Z2544 49),(R Z5810 u102 102),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3538,(R (R Z6915 u54 54) u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R (R Z7116 u54 54) u118 118),Z88⟩,⟨(R Z941 u20 20),(R Z4744 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1808,(R Z5478 u102 102),Z1808,Z1808⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6190,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4032,(R (R Z7263 u54 54) u118 118),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4871 u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2013 104),(R Z5584 u90 90),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3124,Z6619,Z3124,Z3124⟩⟩,⟨⟨Z483,Z4352,(R (R Z7595 u54 54) u118 118),Z483⟩,⟨Z1389,Z5007,Z1389,Z1389⟩,⟨Z2338,(R Z5733 u106 106),Z2338,Z2338⟩,⟨Z3352,Z6820,Z3352,Z3352⟩⟩,⟨⟨Z688,Z4560,Z7740,Z688⟩,⟨(R u22 Z1511 22),Z5145,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2610 49),Z5860,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,Z6973,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3848,Z7142,Z141⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4799 u90 90),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z5511 u90 90),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2965,Z6310,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),(R Z4096 u106 106),Z7321,(R u79 Z344 79)⟩,⟨Z1260,Z4903,Z1260,Z1260⟩,⟨Z2107,(R Z5619 u102 102),Z2107,Z2107⟩,⟨Z3183,(R (R Z6702 u54 54) u118 118),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z524 15),(R Z4392 u90 90),(R (R Z7641 u54 54) u118 118),(R u15 Z524 15)⟩,⟨(R Z1416 u20 20),(R Z5028 u102 102),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2366,(R Z5760 u102 102),Z2366,Z2366⟩,⟨Z3432,(R Z6852 u110 110),Z3432,Z3432⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R (R Z4596 u102 102) u106 106),Z7784,(R (R Z720 u80 80) u110 110)⟩,⟨(R Z1549 u90 90),(R Z5164 u102 102),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2670 u20 20),(R Z6014 u110 110),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3639,Z7003,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R Z7023 u110 110),(R u1 Z5 1)⟩,⟨(R u15 Z728 15),(R Z4610 u102 102),(R Z7793 u110 110),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5177 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u84 Z2680 84),(R (R Z6023 u54 54) u118 118),(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨Z159,Z3860,(R Z7159 u110 110),Z159⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4806 u106 106),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5520 u90 90),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2979,Z6402,Z2979,Z2979⟩⟩,⟨⟨Z364,Z4112,Z7352,Z364⟩,⟨(R Z1283 u90 90),Z4911,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2131 u106 106),Z5650,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3201 u54 54),Z6713,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4402 u90 90),Z7649,(R u79 Z544 79)⟩,⟨Z1427,(R Z5039 u106 106),Z1427,Z1427⟩,⟨Z2373,(R Z5768 u106 106),Z2373,Z2373⟩,⟨Z3439,(R (R Z6872 u54 54) u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3688,Z7050,(R u65 Z29 65)⟩,⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z4664 u106 106),(R (R (R Z7849 u54 54) u110 110) u118 118),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5436 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),Z6079,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3882,Z7215,(R u1 Z206 1)⟩,⟨(R Z1074 u86 86),Z4827,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1897,(R (R Z5542 u90 90) u102 102),Z1897,Z1897⟩,⟨(R u63 Z3031 63),Z6483,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4160,(R (R Z7432 u54 54) u118 118),(R u1 Z408 1)⟩,⟨Z1301,(R Z4967 u90 90),Z1301,Z1301⟩,⟨(R Z2211 u44 44),(R Z5679 u102 102),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3241 63),(R Z6744 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4452,(R (R Z7687 u54 54) u118 118),(R Z591 u44 44)⟩,⟨Z1470,(R Z5095 u106 106),Z1470,Z1470⟩,⟨(R u113 Z2531 113),(R Z5794 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,Z6898,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,Z7098,(R u65 Z62 65)⟩,⟨Z864,Z4730,Z864,Z864⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5464 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u127 Z2852 127),Z6135,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z256,Z4004,Z7245,Z256⟩,⟨(R u88 Z1156 88),Z4858,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1989,(R Z5564 u90 90),Z1989,Z1989⟩,⟨(R Z3094 u44 44),Z6559,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z462,Z4324,Z7575,Z462⟩,⟨Z1367,Z4991,Z1367,Z1367⟩,⟨(R u108 Z2276 108),(R (R Z5718 u102 102) u106 106),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u63 Z3273 63),Z6784,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4519 u102 102),(R Z7727 u110 110),(R u79 Z647 79)⟩,⟨Z1500,Z5125,Z1500,Z1500⟩,⟨(R u113 Z2569 113),Z5823,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3553,Z6931,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,Z7125,(R u1 Z104 1)⟩,⟨(R u84 Z952 84),Z4750,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1814,(R Z5488 u106 106),Z1814,Z1814⟩,⟨(R u49 Z2932 49),Z6222,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z302 15),Z4048,(R (R Z7281 u54 54) u118 118),(R u15 Z302 15)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4882,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5600,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u127 Z3151 127),Z6662,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4368,(R Z7619 u110 110),(R Z506 u90 90)⟩,⟨Z1395,Z5013,Z1395,Z1395⟩,⟨(R (R Z2343 u110 110) u111 111),Z5741,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3392,Z6828,Z3392,Z3392⟩⟩,⟨⟨Z693,Z4578,(R (R Z7757 u54 54) u118 118),Z693⟩,⟨Z1516,(R Z5150 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2632 113),Z5915,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,Z6981,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R (R (R Z7032 u54 54) u110 110) u118 118),(R u1 Z12 1)⟩,⟨(R u15 Z734 15),(R Z4618 u102 102),(R Z7804 u110 110),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5191,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u84 Z2686 84),Z6034,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R Z166 u20 20),Z3864,(R Z7167 u110 110),(R Z166 u20 20)⟩,⟨(R u84 Z1020 84),Z4811,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u108 Z1859 108),(R (R Z5525 u90 90) u106 106),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2990,(R Z6434 u110 110),Z2990,Z2990⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4130,(R (R Z7368 u54 54) u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨Z1289,Z4919,Z1289,Z1289⟩,⟨Z2141,Z5655,Z2141,Z2141⟩,⟨(R (R (R Z3224 u110 110) u118 118) u128 128),Z6721,(R (R (R Z3224 u110 110) u118 118) u128 128),(R (R (R Z3224 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4413 u90 90),Z7657,(R u79 Z557 79)⟩,⟨(R u84 Z1437 84),Z5046,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2509 49),(R Z5773 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3455,(R Z6880 u110 110),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,Z7058,(R u65 Z34 65)⟩,⟨(R u15 Z763 15),Z4676,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5443,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2811 63),(R (R Z6094 u54 54) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3886,Z7224,(R u65 Z225 65)⟩,⟨(R u22 Z1084 22),Z4837,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R Z1920 u102 102),(R Z5548 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3050 127),Z6495,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4170,Z7444,(R u1 Z426 1)⟩,⟨Z1305,(R (R Z4972 u90 90) u106 106),Z1305,Z1305⟩,⟨(R u108 Z2217 108),Z5700,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3253 127),Z6751,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4470,(R Z7693 u110 110),(R u108 Z600 108)⟩,⟨Z1480,(R Z5102 u90 90),Z1480,Z1480⟩,⟨(R u113 Z2535 113),(R (R Z5800 u102 102) u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3505,Z6904,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3745,(R (R Z7105 u54 54) u118 118),(R u65 Z66 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4737 u90 90),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1765,Z5468,Z1765,Z1765⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6155 u110 110),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4014 u102 102),Z7251,(R u22 Z263 22)⟩,⟨(R u88 Z1162 88),Z4863,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2001 u40 40),(R (R Z5569 u90 90) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3101,Z6577,Z3101,Z3101⟩⟩,⟨⟨Z474,(R Z4336 u102 102),Z7579,Z474⟩,⟨Z1375,Z5000,Z1375,Z1375⟩,⟨(R u108 Z2288 108),(R Z5723 u102 102),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3320,Z6808,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z658 79),Z4534,Z7731,(R u79 Z658 79)⟩,⟨Z1504,(R Z5131 u106 106),Z1504,Z1504⟩,⟨(R u113 Z2576 113),(R Z5840 u106 106),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3572,(R (R Z6944 u54 54) u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3828,Z7131,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z997 84) 88),Z4757,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1821,Z5496,Z1821,Z1821⟩,⟨(R u113 Z2947 113),(R (R Z6227 u54 54) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4068 u90 90),(R (R Z7290 u54 54) u118 118),(R u15 Z320 15)⟩,⟨Z1236,Z4889,Z1236,Z1236⟩,⟨(R u112 (R u104 Z2076 104) 112),Z5607,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u127 Z3162 127),Z6670,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4376 u90 90),Z7631,(R (R Z510 u90 90) u106 106)⟩,⟨Z1401,Z5020,Z1401,Z1401⟩,⟨Z2353,Z5752,Z2353,Z2353⟩,⟨Z3397,Z6836,Z3397,Z3397⟩⟩,⟨⟨Z697,Z4584,(R Z7765 u110 110),Z697⟩,⟨(R u22 Z1520 22),Z5156,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2636 113),Z5958,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3617,Z6992,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,Z7038,(R u65 Z21 65)⟩,⟨(R u15 Z739 15),Z4632,(R (R Z7815 u54 54) u118 118),(R u15 Z739 15)⟩,⟨Z1606,(R Z5421 u90 90),Z1606,Z1606⟩,⟨(R u84 Z2692 84),Z6050,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨Z178,Z3874,Z7171,Z178⟩,⟨Z1037,(R Z4815 u90 90),Z1037,Z1037⟩,⟨(R u108 Z1864 108),(R (R Z5533 u90 90) u102 102),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z3013 u90 90),(R (R Z6442 u54 54) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u88 Z382 88),Z4140,Z7411,(R u88 Z382 88)⟩,⟨Z1293,Z4955,Z1293,Z1293⟩,⟨Z2145,(R Z5663 u102 102),Z2145,Z2145⟩,⟨(R (R (R Z3229 u110 110) u118 118) u128 128),(R (R Z6729 u54 54) u118 118),(R (R (R Z3229 u110 110) u118 118) u128 128),(R (R (R Z3229 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z573,Z4422,(R (R Z7665 u54 54) u118 118),Z573⟩,⟨(R Z1443 u90 90),Z5054,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2518 49),Z5782,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3462,Z6884,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,Z7069,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4698,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1712,Z5452,Z1712,Z1712⟩,⟨(R u127 Z2834 127),Z6107,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3980,Z7228,(R u65 Z233 65)⟩,⟨(R (R (R u22 Z1099 22) u24 24) u54 54),Z4848,(R (R (R u22 Z1099 22) u24 24) u54 54),(R (R (R u22 Z1099 22) u24 24) u54 54)⟩,⟨Z1931,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1931,Z1931⟩,⟨(R u127 Z3062 127),(R (R Z6527 u54 54) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4184,(R (R Z7459 u54 54) u118 118),(R u65 Z441 65)⟩,⟨Z1311,Z4980,Z1311,Z1311⟩,⟨(R u108 Z2224 108),(R Z5708 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3259 127),Z6758,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4484,(R Z7701 u110 110),(R u108 Z611 108)⟩,⟨Z1490,(R (R Z5106 u90 90) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2540 113),(R Z5805 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3528,Z6908,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,Z7112,(R u65 Z70 65)⟩,⟨(R Z938 u20 20),Z4741,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1788,(R Z5473 u102 102),Z1788,Z1788⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R Z6163 u54 54) u118 118),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z284,(R Z4024 u106 106),Z7256,Z284⟩,⟨Z1171,(R Z4868 u102 102),Z1171,Z1171⟩,⟨(R u104 Z2007 104),(R Z5575 u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u108 Z3113 108),(R (R Z6594 u54 54) u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z480,(R Z4344 u106 106),Z7587,Z480⟩,⟨Z1383,Z5004,Z1383,Z1383⟩,⟨Z2303,Z5730,Z2303,Z2303⟩,⟨Z3327,Z6817,Z3327,Z3327⟩⟩,⟨⟨Z671,Z4550,(R Z7737 u110 110),Z671⟩,⟨(R u22 Z1508 22),(R Z5139 u102 102),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2597 49),(R Z5850 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3581,(R (R Z6969 u54 54) u118 118),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,Z7136,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4765,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5508,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2956 113),(R (R Z6287 u54 54) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4086 u102 102),Z7297,(R u79 Z340 79)⟩,⟨Z1247,Z4897,Z1247,Z1247⟩,⟨Z2087,Z5616,Z2087,Z2087⟩,⟨(R u127 Z3166 127),(R (R (R Z6695 u54 54) u110 110) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4384 u90 90),Z7635,(R u15 Z517 15)⟩,⟨Z1410,(R Z5024 u102 102),Z1410,Z1410⟩,⟨Z2357,(R Z5756 u102 102),Z2357,Z2357⟩,⟨Z3417,(R Z6844 u110 110),Z3417,Z3417⟩⟩,⟨⟨Z714,(R Z4590 u102 102),Z7770,Z714⟩,⟨Z1542,(R Z5160 u102 102),Z1542,Z1542⟩,⟨Z2658,Z5986,Z2658,Z2658⟩,⟨Z3632,(R (R Z6999 u54 54) u118 118),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,Z7043,(R u65 Z25 65)⟩,⟨(R u79 Z749 79),Z4648,(R Z7839 u110 110),(R u79 Z749 79)⟩,⟨(R Z1630 u24 24),(R Z5429 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2738 113),Z6066,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z189,Z3878,Z7189,Z189⟩,⟨Z1064,(R Z4821 u90 90),Z1064,Z1064⟩,⟨Z1879,(R Z5537 u90 90),Z1879,Z1879⟩,⟨(R (R Z3017 u90 90) u106 106),Z6463,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u104 Z392 104),Z4152,(R Z7419 u110 110),(R u104 Z392 104)⟩,⟨Z1297,(R Z4959 u106 106),Z1297,Z1297⟩,⟨Z2155,Z5671,Z2155,Z2155⟩,⟨(R u63 Z3235 63),Z6737,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4436 u102 102),Z7677,(R Z587 u44 44)⟩,⟨Z1464,Z5090,Z1464,Z1464⟩,⟨(R u113 Z2527 113),(R (R Z5789 u102 102) u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,Z6891,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,Z7081,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4708,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1736,Z5456,Z1736,Z1736⟩,⟨(R u127 Z2846 127),Z6122,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z244,(R Z3996 u90 90),(R (R Z7236 u54 54) u118 118),Z244⟩,⟨Z1141,(R Z4852 u106 106),Z1141,Z1141⟩,⟨(R (R Z1947 u40 40) u54 54),(R (R Z5557 u90 90) u102 102),(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨Z3073,Z6546,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z450 65),(R Z4316 u90 90),(R Z7485 u110 110),(R u65 Z450 65)⟩,⟨Z1344,(R Z4984 u106 106),Z1344,Z1344⟩,⟨(R Z2241 u111 111),Z5714,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3266 63),Z6764,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4506,(R (R Z7710 u54 54) u118 118),(R u15 Z622 15)⟩,⟨Z1495,(R Z5114 u90 90),Z1495,Z1495⟩,⟨(R u49 Z2545 49),(R Z5814 u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3539,Z6916,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,Z7117,(R u1 Z91 1)⟩,⟨(R u84 Z948 84),Z4745,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1809,(R Z5479 u102 102),Z1809,Z1809⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6194,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4038,Z7264,(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4874 u102 102),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2015,(R Z5585 u90 90),Z2015,Z2015⟩,⟨(R u63 Z3125 63),(R (R Z6622 u54 54) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z484,Z4358,Z7596,Z484⟩,⟨Z1390,Z5009,Z1390,Z1390⟩,⟨Z2339,(R Z5735 u106 106),Z2339,Z2339⟩,⟨Z3357,Z6823,Z3357,Z3357⟩⟩,⟨⟨Z689,(R Z4562 u106 106),(R Z7744 u110 110),Z689⟩,⟨Z1512,Z5146,Z1512,Z1512⟩,⟨(R u113 Z2621 113),Z5866,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3591,Z6976,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z146,Z3849,(R (R Z7143 u54 54) u118 118),Z146⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4801,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 Z1851 104),(R (R Z5512 u90 90) u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2966,Z6311,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z346 79),Z4098,(R (R Z7330 u54 54) u118 118),(R u79 Z346 79)⟩,⟨Z1273,Z4906,Z1273,Z1273⟩,⟨Z2108,(R Z5623 u102 102),Z2108,Z2108⟩,⟨Z3196,(R (R Z6703 u54 54) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4393 u90 90) u106 106),Z7642,(R u15 Z529 15)⟩,⟨(R Z1418 u20 20),Z5033,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2367,(R Z5761 u106 106),Z2367,Z2367⟩,⟨Z3433,(R (R Z6854 u54 54) u118 118),Z3433,Z3433⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z4598 u102 102),(R (R Z7785 u54 54) u118 118),(R (R Z721 u80 80) u110 110)⟩,⟨(R Z1550 u86 86),(R Z5165 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2671 u20 20),(R Z6015 u110 110),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3641,(R Z7005 u110 110),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3654,(R (R Z7025 u54 54) u118 118),(R u1 Z6 1)⟩,⟨(R u15 Z730 15),(R Z4612 u102 102),(R (R Z7794 u54 54) u118 118),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5178,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2681,Z6026,Z2681,Z2681⟩⟩,⟨⟨(R Z162 u20 20),Z3861,Z7160,(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4807,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z1856 104),(R Z5521 u90 90),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2981,Z6406,Z2981,Z2981⟩⟩,⟨⟨(R Z374 u24 24),Z4114,Z7356,(R Z374 u24 24)⟩,⟨(R Z1285 u90 90),(R Z4912 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2133 u106 106),Z5652,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3202 u54 54),Z6714,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4404 u90 90),(R (R Z7650 u54 54) u118 118),(R u79 Z545 79)⟩,⟨(R u84 Z1428 84),(R Z5040 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5769 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3451,Z6873,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3697,(R (R Z7051 u54 54) u118 118),(R u65 Z30 65)⟩,⟨(R u15 Z759 15),(R Z4668 u106 106),(R Z7850 u110 110),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5440,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2750 u118 118),(R Z6086 u110 110),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z207 1),Z3883,Z7216,(R u1 Z207 1)⟩,⟨Z1075,(R Z4829 u102 102),Z1075,Z1075⟩,⟨Z1911,(R Z5543 u90 90),Z1911,Z1911⟩,⟨(R u63 Z3037 63),(R (R Z6486 u54 54) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4162 u106 106),Z7433,(R u1 Z411 1)⟩,⟨Z1302,(R Z4968 u90 90),Z1302,Z1302⟩,⟨(R Z2212 u44 44),Z5685,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3242 63),Z6745,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z593,Z4460,Z7688,Z593⟩,⟨Z1471,Z5099,Z1471,Z1471⟩,⟨(R u113 Z2532 113),(R (R Z5796 u102 102) u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,(R (R Z6899 u54 54) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,Z7099,(R u65 Z63 65)⟩,⟨(R u22 Z881 22),Z4732,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R Z1761 u102 102),Z5465,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2855,Z6146,Z2855,Z2855⟩⟩,⟨⟨(R u22 Z259 22),Z4006,(R (R Z7246 u54 54) u118 118),(R u22 Z259 22)⟩,⟨(R u88 Z1158 88),(R Z4859 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1990,(R Z5565 u90 90),Z1990,Z1990⟩,⟨(R Z3096 u44 44),(R (R Z6562 u54 54) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z463,Z4330,(R (R Z7576 u54 54) u118 118),Z463⟩,⟨Z1369,(R Z4993 u102 102),Z1369,Z1369⟩,⟨(R u112 (R u108 Z2285 108) 112),(R Z5719 u102 102),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3317,Z6790,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z648 79),(R Z4520 u102 102),(R (R (R Z7728 u54 54) u110 110) u118 118),(R u79 Z648 79)⟩,⟨Z1501,Z5127,Z1501,Z1501⟩,⟨(R u113 Z2570 113),Z5825,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3560,Z6933,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R (R Z7126 u54 54) u118 118),(R u65 Z115 65)⟩,⟨(R u84 Z953 84),Z4753,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1815,(R Z5491 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2940 113),Z6223,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4052,Z7282,(R u15 Z305 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4886 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z5601 u106 106),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u127 Z3152 127),Z6663,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4370 u90 90),(R (R Z7621 u54 54) u118 118),(R Z507 u106 106)⟩,⟨Z1397,(R Z5014 u106 106),Z1397,Z1397⟩,⟨(R (R Z2344 u110 110) u111 111),Z5744,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3393,Z6829,Z3393,Z3393⟩⟩,⟨⟨Z694,Z4580,Z7758,Z694⟩,⟨(R u22 Z1517 22),Z5152,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2633 113),Z5943,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3614,Z6982,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R Z7033 u110 110),(R u1 Z18 1)⟩,⟨(R u15 Z735 15),(R Z4620 u102 102),(R (R Z7806 u54 54) u118 118),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5192,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2687,Z6035,Z2687,Z2687⟩⟩,⟨⟨(R Z167 u20 20),Z3866,(R (R (R Z7168 u54 54) u110 110) u118 118),(R Z167 u20 20)⟩,⟨Z1023,Z4812,Z1023,Z1023⟩,⟨(R u108 (R u104 Z1861 104) 108),(R Z5530 u90 90),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2992,(R Z6435 u110 110),Z2992,Z2992⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4134 u90 90),Z7387,(R (R Z378 u24 24) u40 40)⟩,⟨Z1290,Z4920,Z1290,Z1290⟩,⟨Z2142,(R Z5656 u106 106),Z2142,Z2142⟩,⟨(R (R Z3225 u118 118) u128 128),Z6722,(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩,⟨⟨Z562,(R Z4415 u90 90),(R (R Z7658 u54 54) u118 118),Z562⟩,⟨(R u84 Z1438 84),Z5048,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2510 49),Z5776,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3456,(R (R Z6881 u54 54) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3704,Z7062,Z35⟩,⟨(R u15 Z764 15),Z4684,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5445 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2814 63),(R (R Z6095 u54 54) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3963,(R (R Z7225 u54 54) u118 118),(R u65 Z226 65)⟩,⟨(R u22 Z1093 22),(R Z4840 u102 102),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z1922 u102 102),(R Z5549 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3051 127),Z6522,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4172,Z7450,(R u65 Z434 65)⟩,⟨Z1306,(R Z4976 u90 90),Z1306,Z1306⟩,⟨(R u108 Z2218 108),Z5705,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3254 127),Z6752,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4476,Z7694,(R u108 Z601 108)⟩,⟨Z1481,(R Z5103 u90 90),Z1481,Z1481⟩,⟨(R u113 Z2536 113),(R (R Z5801 u102 102) u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3506,Z6905,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3746,Z7106,(R u65 Z67 65)⟩,⟨Z917,Z4738,Z917,Z917⟩,⟨Z1770,Z5470,Z1770,Z1770⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z6158,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4016 u102 102),(R Z7253 u110 110),(R u22 Z267 22)⟩,⟨(R u88 Z1165 88),Z4865,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2002 u40 40),(R (R Z5570 u90 90) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u108 Z3105 108),Z6578,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z475,Z4338,(R Z7584 u110 110),Z475⟩,⟨Z1377,Z5001,Z1377,Z1377⟩,⟨(R u108 (R Z2292 u106 106) 108),(R Z5724 u102 102),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3321,Z6809,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z659 79),Z4536,(R (R Z7732 u54 54) u118 118),(R u79 Z659 79)⟩,⟨(R u22 Z1505 22),Z5135,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2577 113),(R Z5844 u106 106),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3574,Z6959,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R Z7133 u110 110),(R u65 Z126 65)⟩,⟨(R u84 Z999 84),Z4758,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1822,Z5498,Z1822,Z1822⟩,⟨(R u113 Z2952 113),Z6283,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4074,Z7291,(R u79 Z328 79)⟩,⟨Z1238,Z4891,Z1238,Z1238⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5608 u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z3163 127),(R Z6690 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4378 u90 90),(R (R Z7632 u54 54) u118 118),(R (R Z511 u90 90) u106 106)⟩,⟨Z1404,(R Z5021 u102 102),Z1404,Z1404⟩,⟨Z2354,(R Z5753 u102 102),Z2354,Z2354⟩,⟨Z3399,(R (R Z6837 u54 54) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z702,Z4585,(R (R Z7766 u54 54) u118 118),Z702⟩,⟨Z1529,(R Z5157 u102 102),Z1529,Z1529⟩,⟨Z2645,Z5963,Z2645,Z2645⟩,⟨Z3618,Z6995,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,Z7040,(R u65 Z22 65)⟩,⟨(R u15 Z741 15),Z4638,(R (R Z7817 u54 54) u118 118),(R u15 Z741 15)⟩,⟨(R Z1627 u24 24),(R (R Z5422 u90 90) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2694,Z6054,Z2694,Z2694⟩⟩,⟨⟨(R u84 Z181 84),Z3875,(R (R Z7172 u54 54) u118 118),(R u84 Z181 84)⟩,⟨Z1038,(R Z4816 u90 90),Z1038,Z1038⟩,⟨Z1871,(R Z5534 u90 90),Z1871,Z1871⟩,⟨(R (R Z3014 u90 90) u106 106),Z6450,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u104 Z383 104),Z4142,Z7412,(R u104 Z383 104)⟩,⟨Z1294,Z4956,Z1294,Z1294⟩,⟨Z2146,(R Z5665 u106 106),Z2146,Z2146⟩,⟨(R u63 Z3232 63),Z6731,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z576,Z4424,(R Z7674 u110 110),Z576⟩,⟨Z1447,Z5055,Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z5786,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,Z6885,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,Z7070,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4700,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1723,Z5453,Z1723,Z1723⟩,⟨(R u127 Z2837 127),Z6110,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3990,Z7229,(R u65 Z237 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u54 54),Z4849,(R (R (R u22 Z1100 22) u24 24) u54 54),(R (R (R u22 Z1100 22) u24 24) u54 54)⟩,⟨Z1933,(R (R Z5553 u90 90) u102 102),Z1933,Z1933⟩,⟨(R u127 Z3063 127),Z6530,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4186,(R (R Z7466 u54 54) u118 118),(R u65 Z446 65)⟩,⟨Z1314,Z4981,Z1314,Z1314⟩,⟨(R u108 Z2225 108),Z5709,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3261 127),Z6761,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4492,Z7702,(R Z612 u80 80)⟩,⟨Z1491,(R (R Z5108 u90 90) u106 106),Z1491,Z1491⟩,⟨Z2541,(R Z5806 u102 102),Z2541,Z2541⟩,⟨Z3531,(R Z6913 u110 110),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R Z7114 u110 110),(R u65 Z71 65)⟩,⟨(R Z939 u20 20),(R Z4742 u102 102),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1789,(R (R Z5474 u102 102) u106 106),Z1789,Z1789⟩,⟨(R u104 Z2891 104),Z6166,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z294 u86 86),Z4028,Z7259,(R Z294 u86 86)⟩,⟨Z1181,(R (R Z4869 u102 102) u106 106),Z1181,Z1181⟩,⟨(R u104 Z2009 104),(R Z5576 u90 90),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u108 Z3117 108),(R (R Z6595 u54 54) u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z481,Z4346,Z7588,Z481⟩,⟨Z1387,(R Z5005 u106 106),Z1387,Z1387⟩,⟨Z2318,Z5731,Z2318,Z2318⟩,⟨Z3328,Z6818,Z3328,Z3328⟩⟩,⟨⟨Z676,(R Z4554 u102 102),Z7738,Z676⟩,⟨(R u22 Z1509 22),Z5140,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2598 49),(R Z5851 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3582,Z6970,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,Z7139,(R u65 Z130 65)⟩,⟨(R u84 Z1004 84),Z4766,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1845 104),(R Z5509 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2958 113),Z6298,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4088 u102 102),Z7298,(R u79 Z341 79)⟩,⟨Z1248,Z4901,Z1248,Z1248⟩,⟨Z2104,(R Z5617 u102 102),Z2104,Z2104⟩,⟨Z3175,(R Z6697 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4386 u90 90) u102 102),Z7637,(R u15 Z518 15)⟩,⟨Z1413,(R Z5026 u102 102),Z1413,Z1413⟩,⟨Z2358,(R Z5758 u102 102),Z2358,Z2358⟩,⟨Z3418,(R (R Z6846 u54 54) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R Z718 u80 80),(R Z4592 u102 102),(R (R Z7774 u54 54) u118 118),(R Z718 u80 80)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5162 u102 102),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2664,Z5990,Z2664,Z2664⟩,⟨Z3633,Z7000,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,Z7044,(R u65 Z26 65)⟩,⟨(R u79 Z751 79),(R Z4652 u106 106),(R (R Z7840 u54 54) u118 118),(R u79 Z751 79)⟩,⟨(R Z1631 u24 24),(R Z5430 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2739 113),Z6067,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z194,Z3879,Z7191,Z194⟩,⟨(R Z1070 u86 86),(R Z4823 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1892,(R Z5539 u90 90),Z1892,Z1892⟩,⟨Z3018,Z6470,Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4154 u102 102),(R (R Z7421 u54 54) u118 118),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1298,Z4964,Z1298,Z1298⟩,⟨Z2156,(R (R Z5673 u102 102) u106 106),Z2156,Z2156⟩,⟨(R u63 Z3237 63),Z6738,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4440,(R (R (R Z7683 u54 54) u110 110) u118 118),(R Z588 u44 44)⟩,⟨Z1467,Z5091,Z1467,Z1467⟩,⟨(R u113 Z2528 113),(R Z5790 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,Z6892,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3724,Z7095,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4722,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1737,(R Z5457 u106 106),Z1737,Z1737⟩,⟨(R u127 Z2847 127),Z6130,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z247,Z3998,Z7237,Z247⟩,⟨(R Z1150 u24 24),Z4854,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z1948 u40 40) u54 54),(R (R Z5558 u90 90) u102 102),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨Z3086,Z6547,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),Z4318,(R (R Z7486 u54 54) u118 118),(R u65 Z452 65)⟩,⟨Z1355,Z4988,Z1355,Z1355⟩,⟨(R u112 (R u108 Z2273 108) 112),Z5715,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨(R u63 Z3268 63),(R (R Z6777 u54 54) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4510,(R Z7719 u110 110),(R u15 Z634 15)⟩,⟨Z1496,Z5116,Z1496,Z1496⟩,⟨(R u49 Z2549 49),(R Z5815 u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3540,Z6920,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,Z7118,(R u1 Z92 1)⟩,⟨(R u84 Z949 84),Z4746,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1810,(R Z5480 u102 102),Z1810,Z1810⟩,⟨Z2912,Z6195,Z2912,Z2912⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4040,(R (R Z7270 u54 54) u118 118),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1217 88),(R Z4875 u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2029 u111 111),(R Z5586 u90 90),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3127 63),(R (R Z6623 u54 54) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z485,Z4360,Z7602,Z485⟩,⟨Z1392,Z5010,Z1392,Z1392⟩,⟨Z2340,(R Z5736 u106 106),Z2340,Z2340⟩,⟨Z3359,(R Z6825 u110 110),Z3359,Z3359⟩⟩,⟨⟨Z690,(R Z4564 u106 106),(R (R Z7746 u54 54) u118 118),Z690⟩,⟨Z1513,Z5147,Z1513,Z1513⟩,⟨(R u113 Z2622 113),Z5868,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3593,(R Z6978 u110 110),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z150,Z3854,Z7144,Z150⟩,⟨(R u88 (R u84 Z1009 84) 88),Z4802,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u108 Z1852 108),(R (R Z5514 u90 90) u106 106),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2968,Z6338,Z2968,Z2968⟩⟩,⟨⟨Z349,Z4100,Z7332,Z349⟩,⟨Z1274,(R Z4907 u90 90),Z1274,Z1274⟩,⟨Z2109,Z5630,Z2109,Z2109⟩,⟨(R Z3198 u54 54),Z6706,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4394 u90 90) u106 106),Z7643,(R u15 Z531 15)⟩,⟨(R Z1420 u20 20),Z5034,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2368,Z5762,Z2368,Z2368⟩,⟨Z3434,Z6855,Z3434,Z3434⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z4600 u102 102),Z7786,(R (R Z723 u80 80) u110 110)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5173 u106 106),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2672 u20 20),Z6018,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3642,Z7006,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3656,Z7026,(R u1 Z8 1)⟩,⟨(R u15 Z731 15),(R Z4614 u102 102),Z7795,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5186,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2682 84),Z6030,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R Z164 u20 20),Z3862,(R (R Z7161 u54 54) u118 118),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4808,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z1857 104),(R Z5522 u90 90),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2984,Z6410,Z2984,Z2984⟩⟩,⟨⟨(R Z375 u40 40),Z4118,(R (R Z7360 u54 54) u118 118),(R Z375 u40 40)⟩,⟨(R Z1286 u90 90),(R Z4914 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2134 u106 106),Z5653,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3203 u54 54),Z6719,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4410 u90 90),Z7651,(R u79 Z550 79)⟩,⟨(R u84 Z1429 84),(R Z5041 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5771 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3452,(R Z6878 u110 110),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3699,Z7052,(R u65 Z31 65)⟩,⟨(R u15 Z760 15),(R Z4670 u106 106),(R (R (R Z7851 u54 54) u110 110) u118 118),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5441,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2806,Z6090,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z213 1),Z3884,Z7217,(R u1 Z213 1)⟩,⟨(R u22 Z1081 22),(R Z4831 u106 106),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z1918 u102 102),(R (R Z5544 u90 90) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3045 127),(R (R Z6487 u54 54) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4164 u106 106),(R (R Z7442 u54 54) u118 118),(R u1 Z414 1)⟩,⟨Z1303,(R Z4969 u90 90),Z1303,Z1303⟩,⟨(R Z2214 u44 44),(R Z5690 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3244 63),(R (R Z6746 u54 54) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z594,Z4466,Z7689,Z594⟩,⟨Z1478,Z5100,Z1478,Z1478⟩,⟨(R u113 Z2533 113),(R (R Z5797 u102 102) u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,Z6900,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,Z7101,(R u65 Z64 65)⟩,⟨(R u22 Z882 22),Z4733,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R Z1762 u106 106),(R Z5466 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2859,Z6147,Z2859,Z2859⟩⟩,⟨⟨(R u22 Z261 22),Z4008,Z7247,(R u22 Z261 22)⟩,⟨(R u88 Z1159 88),Z4860,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z1998 u40 40),(R (R Z5566 u90 90) u106 106),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3099,(R (R Z6563 u54 54) u118 118),Z3099,Z3099⟩⟩,⟨⟨Z471,Z4332,Z7577,Z471⟩,⟨Z1370,(R Z4995 u106 106),Z1370,Z1370⟩,⟨(R u112 (R u108 Z2286 108) 112),(R Z5720 u102 102),(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨Z3318,(R (R Z6791 u54 54) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z656 79),Z4522,(R Z7729 u110 110),(R u79 Z656 79)⟩,⟨(R u22 Z1502 22),Z5128,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2571 113),Z5835,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3564,Z6934,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3826,Z7127,(R u65 Z116 65)⟩,⟨Z961,(R Z4754 u90 90),Z961,Z961⟩,⟨Z1817,(R Z5492 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2943 113),(R (R Z6225 u54 54) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4062,(R (R (R Z7288 u54 54) u110 110) u118 118),(R u15 Z308 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4887 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z5605,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u127 Z3153 127),(R (R Z6666 u54 54) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4372 u90 90),Z7622,(R (R Z508 u90 90) u106 106)⟩,⟨Z1398,Z5018,Z1398,Z1398⟩,⟨(R (R Z2345 u110 110) u111 111),Z5750,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3394,Z6830,Z3394,Z3394⟩⟩,⟨⟨Z695,Z4581,(R Z7763 u110 110),Z695⟩,⟨(R u22 Z1518 22),Z5154,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2634 113),Z5954,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3615,Z6989,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R (R Z7034 u54 54) u118 118),(R u65 Z19 65)⟩,⟨(R u15 Z737 15),(R Z4624 u106 106),(R (R (R Z7813 u54 54) u110 110) u118 118),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5418 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2688 84),Z6042,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z172,Z3868,(R Z7169 u110 110),Z172⟩,⟨(R u22 Z1025 22),(R Z4813 u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5531 u90 90),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z3002,Z6438,Z3002,Z3002⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4136 u90 90),(R (R Z7395 u54 54) u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨Z1291,(R Z4952 u90 90),Z1291,Z1291⟩,⟨Z2143,Z5661,Z2143,Z2143⟩,⟨(R (R Z3226 u110 110) u128 128),(R Z6727 u110 110),(R (R Z3226 u110 110) u128 128),(R (R Z3226 u110 110) u128 128)⟩⟩,⟨⟨Z565,(R Z4418 u90 90),Z7659,Z565⟩,⟨Z1439,Z5049,Z1439,Z1439⟩,⟨(R u49 Z2511 49),Z5778,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3458,Z6882,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3706,(R (R Z7066 u54 54) u118 118),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),Z4688,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5447 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),Z6098,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3976,Z7226,(R u65 Z227 65)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z4842 u106 106),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z1923,(R Z5550 u90 90),Z1923,Z1923⟩,⟨(R u127 Z3057 127),(R (R Z6525 u54 54) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4178,(R (R Z7451 u54 54) u118 118),(R u65 Z437 65)⟩,⟨Z1307,(R Z4977 u90 90),Z1307,Z1307⟩,⟨(R u108 Z2219 108),Z5706,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3256 127),Z6754,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4478 u102 102),(R (R Z7695 u54 54) u118 118),(R u108 Z606 108)⟩,⟨Z1482,(R Z5104 u90 90),Z1482,Z1482⟩,⟨(R u113 Z2537 113),(R Z5802 u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3517,Z6906,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3749,Z7107,(R u65 Z68 65)⟩,⟨Z934,Z4739,Z934,Z934⟩,⟨Z1786,Z5471,Z1786,Z1786⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z6159,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z269,Z4018,Z7254,Z269⟩,⟨Z1167,Z4866,Z1167,Z1167⟩,⟨(R u104 Z2004 104),(R (R Z5571 u90 90) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u108 Z3107 108),(R Z6586 u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z476,Z4340,Z7585,Z476⟩,⟨Z1381,Z5002,Z1381,Z1381⟩,⟨Z2295,(R Z5725 u106 106),Z2295,Z2295⟩,⟨Z3324,Z6815,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z660 79),Z4544,Z7733,(R u79 Z660 79)⟩,⟨Z1506,Z5137,Z1506,Z1506⟩,⟨(R Z2593 u118 118),(R Z5845 u106 106),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3575,Z6960,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,Z7134,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4759 u102 102),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1828,Z5506,Z1828,Z1828⟩,⟨(R u113 Z2953 113),(R (R Z6285 u54 54) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4080,(R (R Z7292 u54 54) u118 118),(R u79 Z331 79)⟩,⟨Z1239,Z4892,Z1239,Z1239⟩,⟨Z2083,Z5614,Z2083,Z2083⟩,⟨(R u127 Z3164 127),(R Z6691 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,(R Z4381 u90 90),Z7633,Z512⟩,⟨Z1406,(R (R Z5022 u102 102) u106 106),Z1406,Z1406⟩,⟨Z2355,(R (R Z5754 u102 102) u106 106),Z2355,Z2355⟩,⟨Z3412,Z6838,Z3412,Z3412⟩⟩,⟨⟨Z703,Z4587,Z7767,Z703⟩,⟨Z1530,(R (R Z5158 u102 102) u106 106),Z1530,Z1530⟩,⟨Z2647,Z5970,Z2647,Z2647⟩,⟨Z3619,(R Z6997 u110 110),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3679,Z7041,(R u65 Z23 65)⟩,⟨(R u79 Z747 79),Z4640,(R Z7837 u110 110),(R u79 Z747 79)⟩,⟨(R Z1628 u24 24),(R (R Z5424 u90 90) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2700,Z6058,Z2700,Z2700⟩⟩,⟨⟨(R u84 Z184 84),Z3876,Z7177,(R u84 Z184 84)⟩,⟨Z1049,(R (R Z4817 u90 90) u102 102),Z1049,Z1049⟩,⟨Z1873,(R (R Z5535 u90 90) u106 106),Z1873,Z1873⟩,⟨(R (R Z3015 u90 90) u106 106),Z6454,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4146,Z7413,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1295,(R Z4957 u102 102),Z1295,Z1295⟩,⟨Z2153,Z5669,Z2153,Z2153⟩,⟨(R u63 Z3233 63),Z6735,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z579,Z4432,Z7675,Z579⟩,⟨Z1452,Z5056,Z1452,Z1452⟩,⟨(R u113 Z2525 113),Z5787,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3464,Z6888,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,Z7071,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4704,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1734,Z5454,Z1734,Z1734⟩,⟨(R u127 Z2840 127),Z6118,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3992,Z7232,(R u65 Z238 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u54 54),(R Z4850 u102 102),(R (R (R u22 Z1102 22) u24 24) u54 54),(R (R (R u22 Z1102 22) u24 24) u54 54)⟩,⟨Z1942,(R (R Z5554 u90 90) u102 102),Z1942,Z1942⟩,⟨Z3068,Z6534,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z447 65),Z4188,(R (R Z7477 u54 54) u118 118),(R u65 Z447 65)⟩,⟨Z1341,(R Z4982 u102 102),Z1341,Z1341⟩,⟨Z2229,(R Z5710 u106 106),Z2229,Z2229⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R Z6762 u54 54) u118 118),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨Z618,Z4502,(R (R Z7703 u54 54) u118 118),Z618⟩,⟨Z1493,(R Z5112 u90 90),Z1493,Z1493⟩,⟨(R u49 Z2543 49),(R Z5809 u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3536,Z6914,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z87,Z3767,Z7115,Z87⟩,⟨(R Z940 u20 20),Z4743,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1791,(R Z5475 u102 102),Z1791,Z1791⟩,⟨(R u88 Z2892 88),Z6186,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z295 u102 102),Z4030,Z7262,(R Z295 u102 102)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4870 u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u104 Z2010 104),(R Z5579 u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3119 u128 128),(R Z6615 u110 110),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z482,Z4350,Z7594,Z482⟩,⟨Z1388,Z5006,Z1388,Z1388⟩,⟨Z2319,(R Z5732 u106 106),Z2319,Z2319⟩,⟨Z3351,Z6819,Z3351,Z3351⟩⟩,⟨⟨Z682,(R Z4556 u102 102),(R (R Z7739 u54 54) u118 118),Z682⟩,⟨Z1510,(R Z5141 u106 106),Z1510,Z1510⟩,⟨(R u49 Z2607 49),(R Z5852 u106 106),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3585,Z6972,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z139,Z3847,(R Z7141 u110 110),Z139⟩,⟨(R u84 Z1006 84),Z4767,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u108 Z1846 108),(R Z5510 u90 90),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2961,Z6302,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),Z4092,(R (R Z7305 u54 54) u118 118),(R u79 Z343 79)⟩,⟨Z1259,Z4902,Z1259,Z1259⟩,⟨Z2105,(R (R Z5618 u102 102) u106 106),Z2105,Z2105⟩,⟨Z3177,(R Z6698 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4388 u90 90) u102 102),(R Z7639 u110 110),(R u15 Z519 15)⟩,⟨(R Z1415 u20 20),(R Z5027 u102 102),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2365,(R Z5759 u102 102),Z2365,Z2365⟩,⟨Z3420,Z6847,Z3420,Z3420⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z4594 u102 102) u106 106),(R Z7783 u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5163 u102 102),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R Z2669 u20 20),Z6006,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3637,Z7001,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,Z7047,(R u65 Z27 65)⟩,⟨(R u79 Z752 79),(R Z4656 u106 106),Z7841,(R u79 Z752 79)⟩,⟨(R u88 Z1643 88),Z5433,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2743 113),Z6070,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3880,(R (R Z7200 u54 54) u118 118),(R u1 Z200 1)⟩,⟨(R Z1071 u86 86),(R Z4824 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1893,(R Z5540 u90 90),Z1893,Z1893⟩,⟨(R u63 Z3024 63),(R Z6478 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4156 u102 102),Z7422,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1299,Z4965,Z1299,Z1299⟩,⟨(R Z2157 u44 44),(R Z5674 u102 102),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3238 63),Z6739,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4444 u106 106),(R Z7684 u110 110),(R Z589 u44 44)⟩,⟨Z1468,Z5092,Z1468,Z1468⟩,⟨(R u113 Z2529 113),(R Z5791 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,Z6895,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,Z7096,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4726,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1754,Z5459,Z1754,Z1754⟩,⟨(R u127 Z2849 127),Z6131,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z249,Z4000,Z7238,Z249⟩,⟨(R Z1153 u24 24),Z4856,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z1950 u40 40) u54 54),(R (R Z5559 u90 90) u106 106),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R Z3092 u44 44),(R Z6555 u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z455,Z4320,(R (R Z7488 u54 54) u118 118),Z455⟩,⟨Z1364,Z4989,Z1364,Z1364⟩,⟨(R u112 (R u108 Z2274 108) 112),Z5716,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u63 Z3269 63),Z6780,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4513,Z7720,(R u79 Z645 79)⟩,⟨Z1497,(R Z5118 u102 102),Z1497,Z1497⟩,⟨(R u49 Z2550 49),(R Z5816 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3542,Z6921,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,Z7122,(R u1 Z100 1)⟩,⟨(R u84 Z950 84),Z4748,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1812,(R Z5481 u106 106),Z1812,Z1812⟩,⟨(R u49 Z2920 49),Z6211,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4044,(R Z7279 u110 110),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 Z1218 88),(R Z4876 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z5598,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u63 Z3128 63),(R Z6658 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z486,Z4362,Z7604,Z486⟩,⟨Z1393,Z5011,Z1393,Z1393⟩,⟨Z2341,(R Z5737 u106 106),Z2341,Z2341⟩,⟨Z3378,Z6826,Z3378,Z3378⟩⟩,⟨⟨Z691,Z4568,(R Z7755 u110 110),Z691⟩,⟨(R u22 Z1514 22),(R Z5148 u102 102),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2623 113),Z5872,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3595,Z6979,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z152,Z3858,Z7146,Z152⟩,⟨(R u84 Z1011 84),Z4803,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u108 Z1853 108),(R Z5518 u90 90),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2977,(R (R Z6342 u54 54) u118 118),Z2977,Z2977⟩⟩,⟨⟨Z353,Z4104,(R (R Z7341 u54 54) u118 118),Z353⟩,⟨Z1277,Z4908,Z1277,Z1277⟩,⟨Z2128,(R Z5635 u106 106),Z2128,Z2128⟩,⟨(R Z3199 u54 54),(R (R Z6710 u54 54) u118 118),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4396 u90 90) u106 106),Z7646,(R u79 Z539 79)⟩,⟨(R u84 Z1425 84),Z5035,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2369 u48 48),Z5766,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3436,(R (R Z6861 u54 54) u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z726 15),(R Z4602 u102 102),(R Z7791 u110 110),(R u15 Z726 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5175 u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R Z2673 u20 20),Z6019,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3644,(R (R Z7007 u54 54) u118 118),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39359 ok39359)
