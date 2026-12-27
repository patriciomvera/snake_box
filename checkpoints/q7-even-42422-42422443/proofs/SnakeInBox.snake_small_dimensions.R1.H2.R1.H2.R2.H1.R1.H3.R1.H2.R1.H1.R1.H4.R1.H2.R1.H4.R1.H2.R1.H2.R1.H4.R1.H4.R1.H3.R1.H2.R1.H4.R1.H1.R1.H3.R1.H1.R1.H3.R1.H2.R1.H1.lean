import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s35759 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522863) (lf 93464394285076) (lf 57349)) (node (lf 10847144912193109418018) (lf 1135014320561684532) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99740291233316286277107722) (lf 9150666008041444212760) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104396091627) (lf 909832137216704520) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 110511187370119) (lf 3490139) (lf 13288128548) (lf 110511187370119)) (node (lf 16107552912) (lf 963883580894396494) (lf 16107552912) (lf 16107552912)) (node (lf 14430134419) (lf 1117015860944044076) (lf 14430134419) (lf 14430134419)) (node (lf 13724936101522781798452) (lf 1098983323848310826) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731956877) (lf 878285499884830736) (lf 7305793456577180106802) (lf 9731956877)) (node (lf 3691421721) (lf 6862999522521609830416) (lf 3691421721) (lf 3691421721)) (node (lf 68725718605901) (lf 9150548929844295155764) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366077) (lf 7231754255613330292744) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111123) (lf 100066497314860) (lf 13556711498) (lf 14698111123)) (node (lf 1630403) (lf 7379508360984463310872) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1008923970718318656) (lf 7315726437) (lf 7315726437)) (node (lf 17248952545) (lf 6272640659568023879692) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597575) (lf 3473729) (lf 13288128532) (lf 1597575)) (node (lf 32438747488267) (lf 918836589504331834) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132458688581) (lf 927840484519739436) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211023) (lf 9396019212) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403029131) (lf 3309923) (lf 1099008059235991588) (lf 10403029131)) (node (lf 133603213598867) (lf 1117010366271782998) (lf 133603213598867) (lf 133603213598867)) (node (lf 65426915254355) (lf 7896107279136445759534) (lf 65426915254355) (lf 65426915254355)) (node (lf 16443547829) (lf 891817742196850748) (lf 16443547829) (lf 16443547829))) (node (node (lf 945853788618670227) (lf 963859940119330832) (lf 108864268189756) (lf 945853788618670227)) (node (lf 67623924949035) (lf 9297996761853464100880) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218701) (lf 963870381587300406) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224653501) (lf 891787497707962376) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 120958896832652) (lf 131954482479148) (lf 14764802140) (lf 120958896832652)) (node (lf 8412634141899923931268) (lf 9150404799263056248856) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 8265069196502723313736) (lf 7986815079) (lf 7986815079)) (node (lf 3260681) (lf 7305757406889440149516) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 1062940778772611108) (lf 4630683653)) (node (lf 24741897609229) (lf 117660831105088) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629963) (lf 918836583665713196) (lf 130306960629963) (lf 130306960629963)) (node (lf 13577380161132323242088) (lf 115461539381268) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 112709673787531) (lf 3482023) (lf 11140923430) (lf 112709673787531)) (node (lf 4094074901) (lf 1135039060579942512) (lf 4094074901) (lf 4094074901)) (node (lf 53332287348809) (lf 7527109350565335220276) (lf 53332287348809) (lf 53332287348809)) (node (lf 9150697582724241866934) (lf 108864469663814) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429659287) (lf 819738699561877528) (lf 990895279094595644) (lf 14429659287)) (node (lf 9224227823600260169882) (lf 8265069165716397735952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695256) (lf 9298276005921082507318) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 909407) (lf 108860778528776) (lf 909407) (lf 909407))) (node (node (lf 1564827) (lf 963865988708352046) (lf 1564827) (lf 1564827)) (node (lf 127008023044231) (lf 1134990677303099416) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282160193960349040712) (lf 9150548943038434689100) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277077) (lf 111060070252556) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3195219) (lf 97863514603556) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 981894680869027912) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322920488879339913230) (lf 1080973869248479276) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846332147) (lf 12818513956) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745239183) (lf 3416479) (lf 108863060230186) (lf 11745239183)) (node (lf 3691405351) (lf 9297843639466133225488) (lf 3691405351) (lf 3691405351)) (node (lf 67626206978123) (lf 7600959377255090946100) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615675) (lf 1564776) (lf 8389615675) (lf 8389615675))) (node (node (lf 87971199107208) (lf 1008889885857439768) (lf 134153572876356) (lf 87971199107208)) (node (lf 138551150198964) (lf 981868287690637336) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892581) (lf 918844280247222336) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 891789696731086860) (lf 2105473) (lf 2105473))) (node (node (lf 15100813457) (lf 918841538447507508) (lf 15100813457) (lf 15100813457)) (node (lf 57730333745161) (lf 7896134288639582126104) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 8855446081551400173658) (lf 15772246187) (lf 15772246187)) (node (lf 3211559) (lf 1098955282677825548) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 90119) (lf 3424567) (lf 11945787412) (lf 90119)) (node (lf 11745419399) (lf 927841589735833654) (lf 11745419399) (lf 11745419399)) (node (lf 113813212455051) (lf 95661806960684) (lf 113813212455051) (lf 113813212455051)) (node (lf 132507057823949) (lf 105012487979016) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 110511187370117) (lf 3342685) (lf 14093533220) (lf 110511187370117)) (node (lf 63225878454323) (lf 1008919577168183374) (lf 63225878454323) (lf 63225878454323)) (node (lf 14832787653) (lf 1135043453861691436) (lf 14832787653) (lf 14832787653)) (node (lf 136905641320629) (lf 891817741525762098) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10805715081) (lf 810737552788455440) (lf 111062620389426) (lf 10805715081)) (node (lf 8120623129) (lf 7600869285471334072336) (lf 8120623129) (lf 8120623129)) (node (lf 123709890977997) (lf 9150566944242804670516) (lf 123709890977997) (lf 123709890977997)) (node (lf 114852675792889672658288700) (lf 765686706262409224) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12684845197) (lf 109962102112300) (lf 134153975529546) (lf 12684845197)) (node (lf 11953940561512800755778) (lf 8043591147639215128600) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852630117) (lf 1080987063388209216) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 6936741460621285212172) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3178821) (lf 14093533204) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 1008908582051905594) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132458688525) (lf 1080962874132037676) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449731119) (lf 1098983321835044876) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 3260777) (lf 8707628905994274553894) (lf 13624270987)) (node (lf 8929061900174174208146) (lf 1008926176385433690) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103366625961301253300994070) (lf 9150512897748741242926) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147447) (lf 1098983325056270396) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836929063844724740) (lf 1008913528579162128) (lf 8707773033276978577468) (lf 10182836929063844724740)) (node (lf 94905178124558541550600218) (lf 1116971880478670864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810637) (lf 1135007169977516086) (lf 1810637) (lf 1810637)) (node (lf 139104127525053) (lf 1098953083654012936) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 221207) (lf 810743601377476654) (lf 16375513192) (lf 221207)) (node (lf 98531217821735768226848834) (lf 7527109335172172431384) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 8265105225299742343240) (lf 6912794663) (lf 6912794663)) (node (lf 3195149) (lf 846753702739410956) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3260747) (lf 909820588183601188) (lf 13221601413)) (node (lf 59926403964941) (lf 123158389325888) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793800333) (lf 1135009369000722476) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657395039200706664) (lf 129755190755348) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13758505101) (lf 3178869) (lf 1062940778773020710) (lf 13758505101)) (node (lf 7852171285) (lf 6641512492847125954576) (lf 7852171285) (lf 7852171285)) (node (lf 48934106505241) (lf 9150422829054728552500) (lf 48934106505241) (lf 48934106505241)) (node (lf 8121131113) (lf 13557555274) (lf 8121131113) (lf 8121131113))) (node (node (lf 14429642887) (lf 107212584779800) (lf 108864805060676) (lf 14429642887)) (node (lf 68723839311931) (lf 9298140877041540218896) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668572) (lf 981886979388473402) (lf 140752589668572) (lf 140752589668572)) (node (lf 2105583) (lf 9127526408) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 1008913530592428078) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466154191170060422) (lf 8043681219631762702360) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 8265105228598277226574) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 115458116829196) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3342675) (lf 12616957988) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 1117002666804314147) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998050958) (lf 1008918473160097836) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 134153237332004) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 3359103) (lf 115460130095146) (lf 11745222791)) (node (lf 65424633258023) (lf 837748699420786704) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 9150485879449511854132) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 15838576735) (lf 16980599019) (lf 16980599019))) (node (node (lf 10738671752) (lf 1080953530968047640) (lf 1062957271447437380) (lf 10738671752)) (node (lf 516151) (lf 1134990677302935576) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 1008916274136809536) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 1062926485121302540) (lf 8658067521) (lf 8658067521))) (node (node (lf 352291) (lf 981891933230809140) (lf 352291) (lf 352291)) (node (lf 13490503876) (lf 8043744270026546003992) (lf 13490503876) (lf 13490503876)) (node (lf 68726792478797) (lf 9298276037806919712880) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195179) (lf 108856349065236) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1062947375842476052) (lf 1106053)) (node (lf 100617059360903) (lf 1080971125167358006) (lf 100617059360903) (lf 100617059360903)) (node (lf 129206509461643) (lf 1008901980485435436) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135039063399416036) (lf 105012755857420) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13490135177) (lf 3440993) (lf 15838576676) (lf 13490135177)) (node (lf 92487031301390908245950482) (lf 1117005970372755534) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134155184259268) (lf 9297969756748374245422) (lf 134155184259268) (lf 134155184259268)) (node (lf 139104933028069) (lf 945860937054306354) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570207763) (lf 837759150552727568) (lf 945853784188928050) (lf 5570207763)) (node (lf 8120705049) (lf 8855247882485865283600) (lf 8120705049) (lf 8120705049)) (node (lf 16980353243) (lf 9298167918430513791028) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245789) (lf 9126969352) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14832377997) (lf 113260637044780) (lf 8707854105766852788298) (lf 14832377997)) (node (lf 11953940561512599404548) (lf 9297969744653746339864) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564517) (lf 1135039055815114816) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 765688908372852748) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3293509) (lf 15838576660) (lf 872488965)) (node (lf 129204361715851) (lf 1135009371618508858) (lf 129204361715851) (lf 129204361715851)) (node (lf 59928551661581) (lf 900819985864507436) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 105015977410580) (lf 16040943823) (lf 16040943823))) (node (node (lf 1155085) (lf 3195245) (lf 107763280150566) (lf 1155085)) (node (lf 3557187621) (lf 1135026963804553306) (lf 3557187621) (lf 3557187621)) (node (lf 135804116164807) (lf 7527091336166825705524) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 107764958036036) (lf 16712130791) (lf 16712130791))) (node (node (lf 1677910035) (lf 1135014318145765392) (lf 12617318460) (lf 1677910035)) (node (lf 103916399583387) (lf 8265042144118633463824) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 9298059833138968330294) (lf 778331) (lf 778331)) (node (lf 9445872513899808129212) (lf 765686709349597192) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614215221262) (lf 837765199141748782) (lf 129749620686936) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 900803493190172696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 8855419050058031251528) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 107761535320076) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3457357) (lf 1062942977795899428) (lf 4764803079)) (node (lf 59927477723149) (lf 136352529055808) (lf 59927477723149) (lf 59927477723149)) (node (lf 990904631520952460) (lf 123151745286188) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1990771) (lf 105015977410596) (lf 1990771) (lf 1990771))) (node (node (lf 1140973579) (lf 3342709) (lf 7231970447087142141994) (lf 1140973579)) (node (lf 64324987297813) (lf 7379382255796850196496) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769369) (lf 927840484519837748) (lf 66526963769369) (lf 66526963769369)) (node (lf 140754200477940) (lf 1098989372571549770) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1677910037) (lf 918817891968114712) (lf 7748542345840383574084) (lf 1677910037)) (node (lf 35738221977645) (lf 810731499300421656) (lf 35738221977645) (lf 35738221977645)) (node (lf 140752589668512) (lf 7527172404258653405242) (lf 140752589668512) (lf 140752589668512)) (node (lf 2056431) (lf 134149546344456) (lf 2056431) (lf 2056431))) (node (node (lf 4362346513) (lf 1135002774548742190) (lf 4362346513) (lf 4362346513)) (node (lf 57729259987013) (lf 9298059816646293913624) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 8855446074954330406990) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 129751768203276) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852274697) (lf 3473751) (lf 1098981670956531748) (lf 40133852274697)) (node (lf 16040452263) (lf 927853684363739212) (lf 16040452263) (lf 16040452263)) (node (lf 50033618214931) (lf 1008919572671741996) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 882810541734133802) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 3539327) (lf 129753781469226) (lf 1187857)) (node (lf 135801968418983) (lf 927820693310373904) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 8265060178308352278580) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315707) (lf 12818645080) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644171) (lf 1134996726496591896) (lf 8707773038774536716358) (lf 3959644171)) (node (lf 1564847) (lf 7379481339386699038744) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 963882476215304256) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 846753699786424332) (lf 8657969249) (lf 8657969249))) (node (node (lf 1466531) (lf 1080971125033140276) (lf 1466531) (lf 1466531)) (node (lf 13490503816) (lf 9298122867041077215256) (lf 13490503816) (lf 13490503816)) (node (lf 62129722466349) (lf 105012487421960) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375405) (lf 6979616788) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 13153894420) (lf 1597573)) (node (lf 1400875) (lf 1135014320695902262) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 837768490630152236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135039063399366860) (lf 882810539720867852) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 5033271307) (lf 3539297) (lf 129749620555812) (lf 5033271307)) (node (lf 102816485367955) (lf 981902379597906006) (lf 102816485367955) (lf 102816485367955)) (node (lf 134155184259268) (lf 918829986595995694) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712114357) (lf 97863514972210) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161207443) (lf 900827137522073616) (lf 107764756545596) (lf 14161207443)) (node (lf 33539064487979) (lf 7379517363785671557136) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 7527109351664846848054) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 765686706262540296) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 120957017735308) (lf 119859854393388) (lf 14764703832) (lf 120957017735308)) (node (lf 15369576645) (lf 7600878297068635340824) (lf 15369576645) (lf 15369576645)) (node (lf 16443547845) (lf 8265060189303468556360) (lf 16443547845) (lf 16443547845)) (node (lf 3490055) (lf 7305712370893166362636) (lf 3490055) (lf 3490055)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 129749620686868) (lf 1409392645)) (node (lf 1053937981793255562) (lf 112163272884288) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12249124504285601103884) (lf 1116992771199516716) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040714415) (lf 111063492804628) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887797105876965343236) (lf 3285391) (lf 111061815083046) (lf 9887797105876965343236)) (node (lf 29140480991253) (lf 1117015865977405536) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917328870719638) (lf 9150404814656219037748) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880247) (lf 909835989198389318) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 783715955561054232) (lf 990895278289256508) (lf 5838921751)) (node (lf 7010609527555859234970) (lf 8043699229632225706000) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 9150512902146787754038) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 8707709954294892953608) (lf 1056863) (lf 1056863))) (node (node (lf 1564833) (lf 900827139535339566) (lf 1564833) (lf 1564833)) (node (lf 127008023060679) (lf 981868287690801176) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 9150666034429723279432) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522833) (lf 8707745985290935238668) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 909824986230177828) (lf 10134560903)) (node (lf 11068532865973856059404) (lf 918844288233209928) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1062970472097415308) (lf 918844280247222316) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8255332403) (lf 1564708) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154239495) (lf 3187075) (lf 7305793452179133595690) (lf 3154239495)) (node (lf 134153036538034) (lf 8043465042451602014224) (lf 134153036538034) (lf 134153036538034)) (node (lf 12691900403601495359512) (lf 1080962874132135988) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17181909238) (lf 778328) (lf 17181909238) (lf 17181909238))) (node (node (lf 5972893717) (lf 963859940656201752) (lf 13154058308) (lf 5972893717)) (node (lf 12685107381) (lf 900803493190008856) (lf 12685107381) (lf 12685107381)) (node (lf 876647) (lf 9298086856935755857978) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 747674506507747340) (lf 2023615) (lf 2023615))) (node (node (lf 1319057) (lf 98960341893155) (lf 1319057) (lf 1319057)) (node (lf 57729259986953) (lf 8265060162915189489688) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 9150593984532266614870) (lf 16040943819) (lf 16040943819)) (node (lf 3260709) (lf 76972793987084) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205143287027277830) (lf 3277145) (lf 107758045659172) (lf 9740205143287027277830)) (node (lf 1433745) (lf 1080976071694614604) (lf 1433745) (lf 1433745)) (node (lf 12470512451469747699730) (lf 1080981565829988396) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867061) (lf 11409285162) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1224988445433233416) (lf 119857706909763) (lf 1062942977796407338) (lf 1224988445433233416)) (node (lf 1107989974220161174) (lf 1134986279256424464) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956382669815962) (lf 9150512901047276126260) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 134153237332072) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269899) (lf 98959536521251) (lf 129755660517446) (lf 1269899)) (node (lf 581699) (lf 9150368770466037219352) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1135019264605519936) (lf 1990851) (lf 1990851)) (node (lf 17249050865) (lf 945832893064970252) (lf 17249050865) (lf 17249050865))) (node (node (lf 10773348923200854310916) (lf 1116999922052169780) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 50032947060747) (lf 9298140881439586730008) (lf 50032947060747) (lf 50032947060747)) (node (lf 110016382146554406048989228) (lf 860285394489851912) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3359023) (lf 11140382740) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 155653) (lf 3162419) (lf 1062942977795899412) (lf 155653)) (node (lf 10847144907794593103878) (lf 100066497396790) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 9298239960631389061144) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507057873101) (lf 12818907144) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13490004103) (lf 3178845) (lf 108857557303332) (lf 13490004103)) (node (lf 1466419) (lf 963883583041880142) (lf 1466419) (lf 1466419)) (node (lf 16309248211) (lf 1135030259721961516) (lf 16309248211) (lf 16309248211)) (node (lf 13724936103172250566708) (lf 860290894866645042) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9731956873) (lf 89619861700624) (lf 7748515314347014651954) (lf 9731956873)) (node (lf 8120623157) (lf 810727102059282448) (lf 8120623157) (lf 8120623157)) (node (lf 68725987057741) (lf 9298122882434240004148) (lf 68725987057741) (lf 68725987057741)) (node (lf 68726792364093) (lf 76974940848136) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627467) (lf 102265520603180) (lf 120959835799626) (lf 12550627467)) (node (lf 1663171) (lf 7527082313574408159256) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1117010363385823296) (lf 7852597349) (lf 7852597349)) (node (lf 1157563659344281824) (lf 91268860657676) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1204363) (lf 3506497) (lf 108857557303316) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 918841538850160698) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551710789) (lf 963869282075574316) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584210991) (lf 945860934504169484) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476770955) (lf 3342691) (lf 6567806593440074252326) (lf 11476770955)) (node (lf 6863008549520194945170) (lf 1117010368419266646) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106587159) (lf 8265042160611307880494) (lf 48934106587159) (lf 48934106587159)) (node (lf 9298276040563618513076) (lf 12617244732) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10182836929063844724740) (lf 981874338628845584) (lf 8117459208518689669180) (lf 10182836929063844724740)) (node (lf 94902964506261946789871642) (lf 900799095143661584) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101305037) (lf 1008906378532094006) (lf 15101305037) (lf 15101305037)) (node (lf 139104664527069) (lf 9127100424) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270363) (lf 136350381572140) (lf 129757136912476) (lf 270363)) (node (lf 1630279) (lf 9297978751853001097240) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 8855365006862502707272) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 103363488743436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 846770192460890148) (lf 4630814725)) (node (lf 59926403964965) (lf 119857706909760) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793849485) (lf 927843783054671916) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657386792662171752) (lf 120959097602068) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13758472331) (lf 3506545) (lf 129753513033766) (lf 13758472331)) (node (lf 7852236853) (lf 1135043456478969976) (lf 7852236853) (lf 7852236853)) (node (lf 66526963769431) (lf 7600896326860307644468) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 108864469794886) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 878301993096364056) (lf 1062952873401057340) (lf 12282159251)) (node (lf 1548349) (lf 8265105194513416765456) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095537184) (lf 900822184887844922) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 115457138689183988937637950) (lf 8707754990291166740488) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1237135) (lf 981880387217866798) (lf 1237135) (lf 1237135)) (node (lf 8486466157489772093634) (lf 7527172385566955733016) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196222757368004680) (lf 9150593979034708475980) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3293461) (lf 7748542315054057996300) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3227987) (lf 1062947375842476068) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 1008916278633300040) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131405532717255) (lf 1117002666804314156) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 120959097602084) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892722831) (lf 3473789) (lf 8707755008982864412714) (lf 13892722831)) (node (lf 3691405335) (lf 783705503087034384) (lf 3691405335) (lf 3691405335)) (node (lf 51133398212635) (lf 7896107282434980642868) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255332411) (lf 852063) (lf 8255332411) (lf 8255332411))) (node (node (lf 10738671766) (lf 1008895936929988632) (lf 8707809066472044118084) (lf 10738671766)) (node (lf 1564735) (lf 1008889885857513496) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 927851479636181056) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 9395404812) (lf 8658067577) (lf 8658067577))) (node (node (lf 1335331) (lf 927848737702264884) (lf 1335331) (lf 1335331)) (node (lf 12101460469257547055112) (lf 8855364980474223640600) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9224444023324234301610) (lf 9298276025712291807322) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309863) (lf 93461307228180) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155655) (lf 3211577) (lf 945853783786012692) (lf 155655)) (node (lf 15503581351) (lf 927848737836482614) (lf 15503581351) (lf 15503581351)) (node (lf 129207314784459) (lf 900815587817930796) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091597) (lf 105012488110088) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13490004101) (lf 3318163) (lf 720932) (lf 13490004101)) (node (lf 32439284424723) (lf 1008919579315667022) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443482323) (lf 810743594733699118) (lf 16443482323) (lf 16443482323)) (node (lf 16980549875) (lf 909832140035276850) (lf 16980549875) (lf 16980549875))) (node (node (lf 720655664502898824) (lf 878300893047848976) (lf 11946229810) (lf 720655664502898824)) (node (lf 4362510361) (lf 7896017190651223769104) (lf 4362510361) (lf 4362510361)) (node (lf 139103322218715) (lf 9298140896832749518900) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672121417788) (lf 801715503818244104) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14832328845) (lf 109964249595948) (lf 8707809069770579001418) (lf 14832328845)) (node (lf 11953832472922519257092) (lf 8264952076524132401176) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693637) (lf 1117015860944044096) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 7231889365801174908940) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3195205) (lf 720916) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 1008913531397734458) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551710733) (lf 1116991671687872556) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194347) (lf 12818087956) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476885643) (lf 3309929) (lf 97867675353126) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 1080983768276009050) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215151126) (lf 9150593962542034059310) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896951) (lf 891820491177246788) (lf 7986896951) (lf 7986896951))) (node (node (lf 1243022085866012676) (lf 1080953530431176720) (lf 115461338054716) (lf 1243022085866012676)) (node (lf 103916399648939) (lf 1134986279256588304) (lf 103916399648939) (lf 103916399648939)) (node (lf 2072797) (lf 7527172402059630149686) (lf 2072797) (lf 2072797)) (node (lf 9445872513900345131228) (lf 91268592222216) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221199) (lf 878300895061114926) (lf 134156257230956) (lf 221199)) (node (lf 98530627489893313900199942) (lf 8264979098121896673304) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 8855401035659521736776) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 8707709956493916209164) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3293515) (lf 11408850980) (lf 1105927)) (node (lf 33538124849165) (lf 131952334995520) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 109955995140140) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194349) (lf 134153237331988) (lf 16175194349) (lf 16175194349))) (node (node (lf 13758472325) (lf 3195253) (lf 1098969576328855590) (lf 13758472325)) (node (lf 33538661720085) (lf 6715299469142098378768) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882073) (lf 9297996781644673400884) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121131097) (lf 13556768842) (lf 8121131097) (lf 8121131097))) (node (node (lf 14429905047) (lf 900827138058944536) (lf 891820484265033796) (lf 14429905047)) (node (lf 33539064504365) (lf 9150593946049359642640) (lf 33539064504365) (lf 33539064504365)) (node (lf 123709958095008) (lf 1008908577555349562) (lf 123709958095008) (lf 123709958095008)) (node (lf 2105567) (lf 120955406614536) (lf 2105567) (lf 2105567))) (node (node (lf 2214797329) (lf 1080959579020197934) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 8265042148516679974936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 9150548944137946316878) (lf 7315742795) (lf 7315742795)) (node (lf 3408159) (lf 9395961868) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3359063) (lf 103359999082532) (lf 1122313)) (node (lf 11745452175) (lf 1117002671837872200) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998018190) (lf 1080976068271767596) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 12819152934) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 3383707) (lf 11409227818) (lf 13892706439)) (node (lf 65424633159703) (lf 79169132527632) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439179) (lf 9298059832039456702516) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 16376127604) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 1080971123154092056) (lf 8707854102468317904964) (lf 1269787)) (node (lf 516143) (lf 6641611576436974796824) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 1080973869248479296) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 747674506507878412) (lf 8658034801) (lf 8658034801))) (node (node (lf 417827) (lf 1008905283517022260) (lf 417827) (lf 417827)) (node (lf 110514207752328) (lf 8265105198911463276568) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129722662957) (lf 12818571300) (lf 62129722662957) (lf 62129722662957)) (node (lf 3244331) (lf 294932) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 12616957972) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1116992774085738550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314768011) (lf 1116988373152940076) (lf 129207314768011) (lf 129207314768011)) (node (lf 1080994218402152652) (lf 105012755988492) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7379382255801213173892) (lf 3473761) (lf 16375513124) (lf 7379382255801213173892)) (node (lf 102816619602099) (lf 1135020366734786638) (lf 102816619602099) (lf 102816619602099)) (node (lf 14765670596) (lf 819750793988456494) (lf 14765670596) (lf 14765670596)) (node (lf 16980582645) (lf 105015306551346) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570453523) (lf 89619861864464) (lf 1062947375842787378) (lf 5570453523)) (node (lf 1405189058061565976) (lf 9150395787665754980368) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 1810651) (lf 9150666023434607001652) (lf 1810651) (lf 1810651)) (node (lf 139105067245757) (lf 74773770174472) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14832607393) (lf 113262784528428) (lf 14093582418) (lf 14832607393)) (node (lf 13758963909) (lf 819738699360550936) (lf 13758963909) (lf 13758963909)) (node (lf 6778560549) (lf 1135043453861691456) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 765688909446594572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 16375513108) (lf 1409359877)) (node (lf 129205167022219) (lf 109962102112320) (lf 129205167022219) (lf 129205167022219)) (node (lf 59929625468941) (lf 918834384642424876) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943791) (lf 107764957872148) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740152582149) (lf 3244397) (lf 882796792335859750) (lf 24740152582149)) (node (lf 3557187605) (lf 1080987066810892384) (lf 3557187605) (lf 3557187605)) (node (lf 118211661586583) (lf 7896026217641687826484) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 107764958167108) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677910023) (lf 83565836787736) (lf 129754989428796) (lf 1677910023)) (node (lf 138001394393259) (lf 8855337954478412857360) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 7896125297933001785398) (lf 778327) (lf 778327)) (node (lf 9335178535360133824700) (lf 8707628889501600137224) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319067) (lf 95668450885678) (lf 1099008059235991656) (lf 1319067)) (node (lf 118211393167559) (lf 918817891968090136) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 8855446071655795523656) (lf 15503777959) (lf 15503777959)) (node (lf 3408145) (lf 7748515293456293724172) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3490125) (lf 846774590507466788) (lf 4765048839)) (node (lf 11068316684945203691532) (lf 138549404860480) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1062962225558880396) (lf 131948912050220) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7852679251) (lf 107764957872164) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973575) (lf 3252619) (lf 103365502009386) (lf 1140973575)) (node (lf 134702859460787) (lf 7526956208386795044880) (lf 134702859460787) (lf 134702859460787)) (node (lf 66526426767385) (lf 963869282075672628) (lf 66526426767385) (lf 66526426767385)) (node (lf 140754200477940) (lf 14094426194) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 48929945346057) (lf 918841536568459288) (lf 909834882774548548) (lf 48929945346057)) (node (lf 68723839311925) (lf 819738698689380376) (lf 68723839311925) (lf 68723839311925)) (node (lf 843877) (lf 9150485882748046737466) (lf 843877) (lf 843877)) (node (lf 2056415) (lf 1062924286098604040) (lf 2056415) (lf 2056415))) (node (node (lf 6509830161) (lf 1135014320159031342) (lf 6509830161) (lf 6509830161)) (node (lf 40136939708425) (lf 7600977376260437671960) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 8265123247394833252438) (lf 16846266603) (lf 16846266603)) (node (lf 3178789) (lf 134149814779916) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9739988966106397196292) (lf 3490135) (lf 891820483057057828) (lf 9739988966106397196292)) (node (lf 16040452239) (lf 981896882039767116) (lf 16040452239) (lf 16040452239)) (node (lf 63228026183699) (lf 1117005965339246636) (lf 63228026183699) (lf 63228026183699)) (node (lf 2007157) (lf 891817740988891178) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 10939293740) (lf 134151828045866) (lf 9346855575561)) (node (lf 135801968320663) (lf 1008885487811002384) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191345281055680184474) (lf 8855355988668131672116) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250203) (lf 6980100184) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107127819) (lf 1135014318682636312) (lf 115462009143366) (lf 6107127819)) (node (lf 11806492703664705601568) (lf 7527055291976643887128) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990891) (lf 1008918473160097856) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 882782497342259212) (lf 8657969217) (lf 8657969217))) (node (node (lf 29140078338053) (lf 1116991671687872547) (lf 29140078338053) (lf 29140078338053)) (node (lf 13490487432) (lf 8265123213309972791320) (lf 13490487432) (lf 13490487432)) (node (lf 68726792233005) (lf 74773166194696) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391789) (lf 129749620129812) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 107758045659156) (lf 1138823)) (node (lf 32438747504683) (lf 102265520652346) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058123378647646346) (lf 98960341893164) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 891817738975625228) (lf 1957999) (lf 1957999))) (node (node (lf 2885902347) (lf 3162467) (lf 134148203937828) (lf 2885902347)) (node (lf 102816619585683) (lf 1008923975214694486) (lf 102816619585683) (lf 102816619585683)) (node (lf 16376365252) (lf 1008901980485582894) (lf 16376365252) (lf 16376365252)) (node (lf 16980549861) (lf 1062954527366152242) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 918823943845543952) (lf 7748515319844572790844) (lf 12013756563)) (node (lf 33539064487963) (lf 9150404794865009737744) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101305037) (lf 900819985864589366) (lf 15101305037) (lf 15101305037)) (node (lf 141304224719069) (lf 801715503818375176) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 120958896832666) (lf 123156241842220) (lf 852056) (lf 120958896832666)) (node (lf 13490495621) (lf 7896026202248525037592) (lf 13490495621) (lf 13490495621)) (node (lf 134156258156740) (lf 8855355999663247949896) (lf 134156258156740) (lf 134156258156740)) (node (lf 3178761) (lf 97865930522636) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 765703198936973348) (lf 2483134469)) (node (lf 1053944578863022218) (lf 113260637044800) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793849541) (lf 1135007169977434156) (lf 121509793849541) (lf 121509793849541)) (node (lf 8855513644349823500462) (lf 1564692) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81000834017446539126980612) (lf 3375473) (lf 115459861659686) (lf 81000834017446539126980612)) (node (lf 64324987412517) (lf 1135030262339436640) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951382) (lf 9297978767246163886132) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 13289119814) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893331) (lf 878297595049787416) (lf 103361073053756) (lf 10268893331)) (node (lf 9224227824150620029098) (lf 8265060158517142978576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 8265105215404137693238) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 7305793433487435923464) (lf 1007735) (lf 1007735))) (node (node (lf 1826977) (lf 918829992434565166) (lf 1826977) (lf 1826977)) (node (lf 118210990497927) (lf 1008889885857677336) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642313) (lf 9298239987019668127816) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522835) (lf 7453376395475658784780) (lf 3522835) (lf 3522835)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 11945787428) (lf 11208302727)) (node (lf 11068532865973856010252) (lf 927851485340483656) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1695823) (lf 927851479636181036) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 778276) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 3219847) (lf 107763548586026) (lf 5301985295)) (node (lf 16376045746) (lf 8264825971336519286800) (lf 16376045746) (lf 16376045746)) (node (lf 12691900407449987383320) (lf 1116991671687970868) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17181909236) (lf 1826904) (lf 17181909236) (lf 17181909236))) (node (node (lf 5972893705) (lf 963877532842246168) (lf 120959433146436) (lf 5972893705)) (node (lf 139100906021045) (lf 918817891967926296) (lf 139100906021045) (lf 139100906021045)) (node (lf 942183) (lf 9150566947541339553850) (lf 942183) (lf 942183)) (node (lf 1958111) (lf 765688905285664780) (lf 1958111) (lf 1958111))) (node (node (lf 1843361) (lf 98966985769012) (lf 1843361) (lf 1843361)) (node (lf 57730333745221) (lf 8855355973274968883224) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 9298167937122211463254) (lf 16040943787) (lf 16040943787)) (node (lf 3309861) (lf 1062926485121859596) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205143287027277828) (lf 3293529) (lf 107759119400996) (lf 9740205143287027277828)) (node (lf 1974447) (lf 1117004870861127756) (lf 1974447) (lf 1974447)) (node (lf 12470512453668770955282) (lf 1117010363385823276) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681444) (lf 105014769680426) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1224996691971784716) (lf 123156241842243) (lf 103366038880306) (lf 1224996691971784716)) (node (lf 1107989974220062870) (lf 6641611572038928285712) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810525) (lf 9298086853637220974644) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 1099008064269221996) (lf 2072701) (lf 2072701))) (node (node (lf 1532059) (lf 98966985670700) (lf 134153707094086) (lf 1532059)) (node (lf 614467) (lf 9297942723055982067736) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1008919572671742016) (lf 1990819) (lf 1990819)) (node (lf 17249050849) (lf 76971719819276) (lf 17249050849) (lf 17249050849))) (node (node (lf 10773348927598900822020) (lf 1135006070465789987) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233317385855918146) (lf 8855446045267516456984) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 110016824881924623630434348) (lf 801715506838388744) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3408175) (lf 1062940778772611092) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 286725) (lf 3195187) (lf 882803388063301652) (lf 286725)) (node (lf 10847144912192639614982) (lf 107214598045750) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410416455883) (lf 9298275989428408090648) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104127639757) (lf 9127583752) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731907717) (lf 3277149) (lf 13556596772) (lf 9731907717)) (node (lf 32439284441139) (lf 981897979403911246) (lf 32439284441139) (lf 32439284441139)) (node (lf 14698569875) (lf 1117024657037197356) (lf 14698569875) (lf 14698569875)) (node (lf 139104933028083) (lf 882810542271004722) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731940489) (lf 783715955024183312) (lf 7453376416366379712562) (lf 9731940489)) (node (lf 4362526745) (lf 7379508356586416799760) (lf 4362526745) (lf 4362526745)) (node (lf 12839492374438441861196) (lf 8265123228703135580212) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 114852675792889672658419804) (lf 630578720528236552) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111115) (lf 10939269164) (lf 13556842570) (lf 14698111115)) (node (lf 1728707) (lf 7600869289869380583448) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1008926169741606976) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 747674509863337996) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3522881) (lf 108858631045140) (lf 1335435)) (node (lf 90068884532267570048622626) (lf 927843788759089210) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 42336231399437) (lf 981883680853491756) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960495) (lf 105012756414476) (lf 7449960495) (lf 7449960495))) (node (node (lf 13624254603) (lf 3178857) (lf 6936741474914936373286) (lf 13624254603)) (node (lf 8929061901273753084066) (lf 1135024766928781398) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 65426915254343) (lf 9150485876150976970798) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 14966816828) (lf 2023543) (lf 2023543))) (node (node (lf 1243006692703223812) (lf 981891930814890000) (lf 111063291478076) (lf 1243006692703223812)) (node (lf 94905178124558541550665770) (lf 918813493921579024) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980386013) (lf 1080963973643763766) (lf 16980386013) (lf 16980386013)) (node (lf 139104664527037) (lf 74772696563720) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270351) (lf 136352529055788) (lf 134155183489116) (lf 270351)) (node (lf 47834058006599) (lf 837753097870065688) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274535) (lf 9150512912042392404040) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 7748479264659274694668) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 882798990016725028) (lf 9463472261)) (node (lf 33538124898317) (lf 119859854393408) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886871693) (lf 1008908577555300396) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657395039200723052) (lf 12818645012) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731940485) (lf 3539313) (lf 134151559610406) (lf 9731940485)) (node (lf 3557072917) (lf 1135043458626453624) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348761) (lf 8043618184630142189620) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147481) (lf 1062958376529264710) (lf 8121147481) (lf 8121147481))) (node (node (lf 14429642899) (lf 837753098071392280) (lf 1098981670956892220) (lf 14429642899)) (node (lf 35738222026805) (lf 9150548910053085855760) (lf 35738222026805) (lf 35738222026805)) (node (lf 12987084341976450695200) (lf 918836583665762362) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105595) (lf 111059801817096) (lf 2105595) (lf 2105595))) (node (node (lf 1564823) (lf 981891932828155950) (lf 1564823) (lf 1564823)) (node (lf 7896134315035445444742) (lf 7600959361861928157208) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196226605860044872) (lf 9150666036628746534988) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326229) (lf 8117477196528920117260) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 1098976173398310948) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 1008916280780783688) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998051014) (lf 1135017065582231596) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 12818645028) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 3506557) (lf 111062083518506) (lf 11745222795)) (node (lf 3691307031) (lf 810727101253910544) (lf 3691307031) (lf 3691307031)) (node (lf 104576584825608357357961290) (lf 8265042163909842763828) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255135803) (lf 1826920) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268885128) (lf 1008889885857701912) (lf 990899676335767620) (lf 10268885128)) (node (lf 532543) (lf 1080947480969183256) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 963880277192015936) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 76971719688204) (lf 8658067569) (lf 8658067569))) (node (node (lf 303139) (lf 963877534721294388) (lf 303139) (lf 303139)) (node (lf 12101532535098123534344) (lf 9150512885654113337368) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1941613) (lf 9150666047623862812768) (lf 1941613) (lf 1941613)) (node (lf 3326247) (lf 97859890610196) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3277113) (lf 97862440861716) (lf 155659)) (node (lf 12282290311) (lf 963877534855512118) (lf 12282290311) (lf 12282290311)) (node (lf 120410282221707) (lf 918829986595848236) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104127590605) (lf 1062954524547579912) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10268844169) (lf 3375457) (lf 14764703780) (lf 10268844169)) (node (lf 63225878470707) (lf 1080977171206242382) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443400389) (lf 7379508373079091216430) (lf 16443400389) (lf 16443400389)) (node (lf 139104664576181) (lf 12819251250) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1204243) (lf 819744752043212816) (lf 129754318340146) (lf 1204243)) (node (lf 8120705077) (lf 8043591143241168617488) (lf 8120705077) (lf 8120705077)) (node (lf 15101305051) (lf 8855446060660679245876) (lf 15101305051) (lf 15101305051)) (node (lf 114852565098911132447113276) (lf 882780298318872584) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14832607387) (lf 112161125400620) (lf 990902974870650954) (lf 14832607387)) (node (lf 97926681079912863791333380) (lf 8855247886883911794712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1135030259721961536) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 93467883945996) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 14764703764) (lf 7158066364012550996100)) (node (lf 102816082649227) (lf 1080966176089964602) (lf 102816082649227) (lf 102816082649227)) (node (lf 59929625468997) (lf 1135006070465789996) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194343) (lf 105014769303572) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 3342697) (lf 103365233573926) (lf 13624500363)) (node (lf 1482805) (lf 1117012565295038554) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 819754092523339828) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 13154902084) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243022086067363844) (lf 1116982327450206224) (lf 12617187388) (lf 1243022086067363844)) (node (lf 103916399648923) (lf 7896107262643771342864) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353229) (lf 8265042165009354391606) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131196) (lf 6936741458422261956616) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 188431) (lf 819750800632234030) (lf 1062964968028962898) (lf 188431)) (node (lf 98531217785703672605851654) (lf 9150422813661565763608) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 9150548940839411433544) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 7305793435686459179020) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1006706695) (lf 3342667) (lf 93464394285092) (lf 1006706695)) (node (lf 59927477723173) (lf 131954482479168) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960629901) (lf 112155286831148) (lf 130306960629901) (lf 130306960629901)) (node (lf 17248952557) (lf 105014769303588) (lf 17248952557) (lf 17248952557))) (node (node (lf 918813498284261508) (lf 3277173) (lf 6936777505910978658346) (lf 918813498284261508)) (node (lf 64325524299813) (lf 6862873421732043227152) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526963769417) (lf 900818886352961588) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121032793) (lf 111063493050442) (lf 8121032793) (lf 8121032793))) (node (node (lf 7896026202252887867526) (lf 918817891967852568) (lf 8707755023276515573828) (lf 7896026202252887867526)) (node (lf 68723570860085) (lf 9298167898639304491024) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564941984) (lf 1116994970222854202) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105535) (lf 9127657480) (lf 2105535) (lf 2105535))) (node (node (lf 4362346521) (lf 1080971124630487086) (lf 4362346521) (lf 4362346521)) (node (lf 1646665) (lf 8855337958876459368472) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 8265123242996786741326) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 120955675049996) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13745036271623) (lf 3408215) (lf 103361072824356) (lf 13745036271623)) (node (lf 16040452267) (lf 1135017068199903304) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092016033906830) (lf 1117004865827602476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 11140849702) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 3408255) (lf 120957688315946) (lf 13892968591)) (node (lf 93696104730988573316399126) (lf 900799095143497744) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138003542139091) (lf 7896125296833490157620) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 16375513183) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959644179) (lf 1116982327987077144) (lf 1062957271447568452) (lf 3959644179)) (node (lf 1564859) (lf 6715398552731947221016) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 1117002666804314176) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 765688905285795852) (lf 8658034785) (lf 8658034785))) (node (node (lf 1368227) (lf 1008913530995081268) (lf 1368227) (lf 1368227)) (node (lf 110514207752328) (lf 8855401009271242670104) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727060930637) (lf 134153237332063) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309867) (lf 115454224138260) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 891820483057057812) (lf 1204357)) (node (lf 1368201) (lf 1116999922186387510) (lf 1368201) (lf 1368201)) (node (lf 8634058124478226456770) (lf 1135002771930857516) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135039063399416012) (lf 860280996711710732) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1138699) (lf 3490145) (lf 115455700910116) (lf 1138699)) (node (lf 100617462112403) (lf 1135020368882270286) (lf 100617462112403) (lf 100617462112403)) (node (lf 16376365266) (lf 9150404811357684154414) (lf 16376365266) (lf 16376365266)) (node (lf 16712114405) (lf 990896933328093234) (lf 16712114405) (lf 16712114405))) (node (node (lf 82814444134824463330082835) (lf 107212047908880) (lf 1062947375842918450) (lf 82814444134824463330082835)) (node (lf 1405189058732654616) (lf 9297969740255699828752) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 139103053766861) (lf 9298239976024551850036) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105067180253) (lf 1062924286098046984) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14832607373) (lf 117658683621420) (lf 14093713490) (lf 14832607373)) (node (lf 125907840344261) (lf 7379517368183718068248) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 7600977402648716738632) (lf 16443613413) (lf 16443613413)) (node (lf 3482023) (lf 8707628891700623392780) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 6980042772) (lf 2483101701)) (node (lf 837765199679471754) (lf 109964249595968) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249124496039062568972) (lf 1008906378532012076) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911055) (lf 107758515421204) (lf 16040911055) (lf 16040911055))) (node (node (lf 42334217707533) (lf 3260781) (lf 108862791794726) (lf 42334217707533)) (node (lf 7852171315) (lf 1080987068958376032) (lf 7852171315) (lf 7852171315)) (node (lf 135804116066455) (lf 8264961099116549947444) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130743) (lf 1062957277017636932) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691192343) (lf 89620398571544) (lf 134153036005436) (lf 3691192343)) (node (lf 102816351084699) (lf 9150485859658302554128) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 8265060179407863906358) (lf 778319) (lf 778319)) (node (lf 9445872510601273245884) (lf 9002812823478508863496) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319063) (lf 107214061174830) (lf 1319063) (lf 1319063)) (node (lf 127007486189767) (lf 927825091357048856) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 9150593976835685220424) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457297) (lf 8117450174931155845132) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79187223900077411688054791) (lf 3359055) (lf 882803388063301668) (lf 79187223900077411688054791)) (node (lf 11068532865973856059428) (lf 138551552344128) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1062970472097464460) (lf 136347495432236) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7852679219) (lf 108864469516324) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 3424633) (lf 846770194340085802) (lf 3154255887)) (node (lf 12617949362) (lf 7600743184681767469072) (lf 12617949362) (lf 12617949362)) (node (lf 12691900407449987498056) (lf 981883680853590068) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 140754200477940) (lf 14093639762) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1677893641) (lf 927831143637172248) (lf 8117477227315245695044) (lf 1677893641)) (node (lf 68723839311917) (lf 837753097467297816) (lf 68723839311917) (lf 68723839311917)) (node (lf 876645) (lf 9298059835337991585850) (lf 876645) (lf 876645)) (node (lf 2056383) (lf 1062924286098735112) (lf 2056383) (lf 2056383))) (node (node (lf 6510092321) (lf 837768497676632116) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745223) (lf 7896125281440327368728) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726091) (lf 9150566962934502342742) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 945832894541742092) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205138888510980100) (lf 3178841) (lf 13153894436) (lf 9740205138888510980100)) (node (lf 131403384971431) (lf 1008918477656555596) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470512453668972421186) (lf 1135020364117164076) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727597867123) (lf 909832139498405930) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035172900632860393480) (lf 95668450910254) (lf 8707809052178392956970) (lf 10035172900632860393480)) (node (lf 855784546461073558) (lf 1080943082922672144) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029675162) (lf 9150503893848021368884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250171) (lf 134153237332056) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 95668450738220) (lf 13288276038) (lf 6107389979)) (node (lf 1597507) (lf 8264925054926368129048) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1080976068271767616) (lf 1925315) (lf 1925315)) (node (lf 8657838145) (lf 891789696731217932) (lf 8657838145) (lf 8657838145))) (node (node (lf 10773132750418740527108) (lf 1116991674574110772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663051) (lf 8855419023669752184856) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630988) (lf 105012487553032) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3457325) (lf 801731996492808212) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 107759119400980) (lf 1204359)) (node (lf 32438613270539) (lf 107214866481210) (lf 32438613270539) (lf 32438613270539)) (node (lf 8634058124478159274122) (lf 900818886352863276) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211051) (lf 909832137485139980) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033517067) (lf 3195235) (lf 129749620686884) (lf 5033517067)) (node (lf 133603213631667) (lf 1008923977362178134) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 1116988373153087534) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 1098983324385181746) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161240211) (lf 927831143100301328) (lf 8707746011679214305340) (lf 14161240211)) (node (lf 67624059232307) (lf 837748699823554576) (lf 67624059232307) (lf 67624059232307)) (node (lf 16980386013) (lf 918834384642506806) (lf 16980386013) (lf 16980386013)) (node (lf 141304224719037) (lf 846751500763168776) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 990895282853200012) (lf 123158389325868) (lf 15838576728) (lf 990895282853200012)) (node (lf 15369609413) (lf 8264961083723387158552) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 9150503904843137646664) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 801717705391882252) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 11140382756) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 113262784528448) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886871749) (lf 102258876825644) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974385) (lf 778260) (lf 1974385) (lf 1974385))) (node (node (lf 9887797121270128132100) (lf 3408241) (lf 11140792358) (lf 9887797121270128132100)) (node (lf 64324987412501) (lf 1135030264486920288) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553853078) (lf 837768491032854580) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781943) (lf 13288333382) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893319) (lf 878300893584719896) (lf 1062952873400926268) (lf 10268893319)) (node (lf 9224227824150620029082) (lf 9298077826646756917264) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 9150593966940080570422) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 107761266884616) (lf 1007727) (lf 1007727))) (node (node (lf 1269911) (lf 927837191689322542) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 1080947480969347096) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820872) (lf 9298276015816687157320) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3178773) (lf 108861046964236) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 945853783786012708) (lf 13355786375)) (node (lf 1433647) (lf 927851487487967304) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339946054) (lf 963880277192015916) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 111830139851395719213236274) (lf 1826852) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9731956875) (lf 3375485) (lf 7748515309948968140842) (lf 9731956875)) (node (lf 16376103093) (lf 8855121781696298680336) (lf 16376103093) (lf 16376103093)) (node (lf 1794139) (lf 1135006070465888308) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 14765514844) (lf 2056315) (lf 2056315))) (node (node (lf 84628054144109948558278664) (lf 981874339165716504) (lf 13154189380) (lf 84628054144109948558278664)) (node (lf 16980091067) (lf 927825091356885016) (lf 16980091067) (lf 16980091067)) (node (lf 942187) (lf 9298167921729048674362) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 801717702841499660) (lf 1958079) (lf 1958079))) (node (node (lf 10805780625) (lf 900827139937992756) (lf 10805780625) (lf 10805780625)) (node (lf 48933166948361) (lf 9150503878454858579992) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846250187) (lf 9150666042126304673878) (lf 16846250187) (lf 16846250187)) (node (lf 3326245) (lf 8707854071681992327180) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9731907719) (lf 3359067) (lf 1062957271447273508) (lf 9731907719)) (node (lf 16174669969) (lf 1135019267223158860) (lf 16174669969) (lf 16174669969)) (node (lf 14698602707) (lf 1135026961187029036) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250681396) (lf 990896932791222314) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1224996691971784712) (lf 138549404860483) (lf 8117414167024857743410) (lf 1224996691971784712)) (node (lf 9076653868811560468630) (lf 7379481334988652527632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817037) (lf 8265105214304626065460) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727732019261) (lf 630578715964833800) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1794203) (lf 98960543219756) (lf 108858631192646) (lf 1794203)) (node (lf 680003) (lf 6715425574329711493144) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1117005965339246656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 76972793561100) (lf 17249018097) (lf 17249018097))) (node (node (lf 88255274414894044026257412) (lf 1135006073083625524) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99739700883462732043010058) (lf 9150593950447406153752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110016824868412175078228012) (lf 882810539452432392) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3457327) (lf 882798990016725012) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548869) (lf 3309875) (lf 891810587452260372) (lf 548869)) (node (lf 12282355879) (lf 900827140072210486) (lf 12282355879) (lf 12282355879)) (node (lf 129206509478091) (lf 810743593928343596) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104396091621) (lf 945860934235734024) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268778629) (lf 3293533) (lf 945866977925742628) (lf 10268778629)) (node (lf 63225610018867) (lf 981897981551394894) (lf 63225610018867) (lf 63225610018867)) (node (lf 8929206034056095482002) (lf 1135039055815114796) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114419) (lf 882803389875388466) (lf 16712114419) (lf 16712114419))) (node (node (lf 10805715085) (lf 878297594512916496) (lf 7748524321546269409330) (lf 10805715085)) (node (lf 8120705079) (lf 7527082309176361648144) (lf 8120705079) (lf 8120705079)) (node (lf 1567305453124927564) (lf 8855419039062914973748) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 114852675792889672658419772) (lf 74769206771720) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698373275) (lf 13086752812) (lf 129755928952906) (lf 14698373275)) (node (lf 1613893) (lf 7896017195049270280216) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1135026961187029056) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 8707610877302113878028) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3547567) (lf 13556596756) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 981886984287633466) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59929625469003) (lf 1008905279020367916) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449927727) (lf 105012756545548) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 3211625) (lf 93469628776486) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 1008926174237950042) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151174) (lf 9298059828740921819182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 105015977771068) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243022086067363858) (lf 1008895936393117712) (lf 7748542341442337062972) (lf 1243022086067363858)) (node (lf 94905178124558541550665754) (lf 1008885487811166224) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353229) (lf 1116992771199598646) (lf 16980353229) (lf 16980353229)) (node (lf 139104664395965) (lf 1062924286098178056) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 778273) (lf 138549404860460) (lf 15838576744) (lf 778273)) (node (lf 56630687948871) (lf 7379535382582227583000) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798631) (lf 9298086864632337252424) (lf 7986798631) (lf 7986798631)) (node (lf 3178765) (lf 846753701665669132) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3244363) (lf 891806189405683748) (lf 13221568645)) (node (lf 59927477723179) (lf 123156241842240) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306960629957) (lf 1080966172666970156) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657395039200723048) (lf 6980100116) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 112709673787525) (lf 3424627) (lf 91266445148198) (lf 112709673787525)) (node (lf 7852171301) (lf 684626311150501904) (lf 7852171301) (lf 7852171301)) (node (lf 66526426882121) (lf 8264979113515059462196) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306077785) (lf 1098987173548294214) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159239) (lf 89620398735384) (lf 7453376426261984362564) (lf 12282159239)) (node (lf 35738222026797) (lf 8265123208911926280208) (lf 35738222026797) (lf 35738222026797)) (node (lf 12987084341976450662432) (lf 927843783054721082) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105591) (lf 115457848393736) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 1008901984982138926) (lf 1564815) (lf 1564815)) (node (lf 8486430125394151096454) (lf 7896107267041817853976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196226605860028488) (lf 9298276018015710412876) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3424537) (lf 8707773006888699510796) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3293523) (lf 882808885621522468) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 1080973872671359048) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 999912930287337614) (lf 963882476215304236) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 129755190755364) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 3539325) (lf 9002920928561263624234) (lf 13892706443)) (node (lf 30239992635415) (lf 819734300642869264) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 8855337974269622157364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 15839256684) (lf 16980599027) (lf 16980599027))) (node (node (lf 87971199107208) (lf 1008913529116033048) (lf 107759119564868) (lf 87971199107208)) (node (lf 516155) (lf 1116976278525018136) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 981894675969933376) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 76972793430028) (lf 8658067553) (lf 8658067553))) (node (node (lf 319523) (lf 981883685752750132) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 9298086838244058185752) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722712141) (lf 9298276029010826690656) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162411) (lf 107756703219732) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 97863514603540) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 1008913531129298998) (lf 15503646887) (lf 15503646887)) (node (lf 129207314800843) (lf 927837185984806956) (lf 129207314800843) (lf 129207314800843)) (node (lf 9298240007368016167116) (lf 1098983321566609416) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13490069641) (lf 3408225) (lf 852004) (lf 13490069641)) (node (lf 63225878437907) (lf 1080977173353726030) (lf 63225878437907) (lf 63225878437907)) (node (lf 16443482309) (lf 9150395804158429397038) (lf 16443482309) (lf 16443482309)) (node (lf 16443662517) (lf 11946156082) (lf 16443662517) (lf 16443662517))) (node (node (lf 3422724115) (lf 878301992559493136) (lf 134152364916786) (lf 3422724115)) (node (lf 8120606745) (lf 8264952072126085890064) (lf 8120606745) (lf 8120606745)) (node (lf 14832853197) (lf 9150593965840568942644) (lf 14832853197) (lf 14832853197)) (node (lf 139105067245805) (lf 891787497707831304) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12684894349) (lf 112163272884268) (lf 1062960569982320714) (lf 12684894349)) (node (lf 11953940559313576148996) (lf 9150395792063801491480) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564549) (lf 1117024657037197376) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 7748398199865981878284) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3260741) (lf 851988) (lf 1089541)) (node (lf 129205167055019) (lf 1116999922454822970) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132458639373) (lf 100059853537324) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194319) (lf 105015306240020) (lf 16175194319) (lf 16175194319))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 8117414160427787976742) (lf 7453250302387237781643)) (node (lf 4094074931) (lf 1117012567442522202) (lf 4094074931) (lf 4094074931)) (node (lf 103367511432038389123694614) (lf 7379517383576880857140) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130803) (lf 13154115652) (lf 16712130803) (lf 16712130803))) (node (node (lf 1237015) (lf 1134996725959720976) (lf 120958896275516) (lf 1237015)) (node (lf 138001394393267) (lf 8043681215233716191248) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 9150485880549023481910) (lf 794719) (lf 794719)) (node (lf 9445872513900345000124) (lf 93467615510536) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 778255) (lf 878301994572759086) (lf 1062970465587003480) (lf 778255)) (node (lf 98531217821732469624815622) (lf 9297996766251510611992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 9298122893429356281928) (lf 16577781959) (lf 16577781959)) (node (lf 3326221) (lf 7453367388276404027404) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 93465468026916) (lf 2617319431)) (node (lf 59926403915789) (lf 136350381572160) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464516) (lf 113254932676652) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140753663541484) (lf 105015306240036) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1171471) (lf 3309941) (lf 97867943788586) (lf 1171471)) (node (lf 64325524299797) (lf 684626312492679184) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332287234073) (lf 918833285130879028) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643749955258445950943320) (lf 1062960575552520266) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1253401) (lf 918823944382414872) (lf 111063828348996) (lf 1253401)) (node (lf 68723570860077) (lf 783709901133545496) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564941984) (lf 1135009369000771642) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056439) (lf 129751499767816) (lf 2056439) (lf 2056439))) (node (node (lf 6509830169) (lf 1116988376039227438) (lf 6509830169) (lf 6509830169)) (node (lf 48933166964805) (lf 9150485864056349065240) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181262891) (lf 8855419053356566134862) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 9396092940) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271621) (lf 3424599) (lf 1062952873400696868) (lf 13745036271621)) (node (lf 11745419407) (lf 1135017070347386952) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 1135019264605519916) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 860285396771553322) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 11409358890) (lf 7600842263877932630150)) (node (lf 100617327796375) (lf 918813493921415184) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 8043699249423435006004) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 1098993770618060882) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107127827) (lf 1116999920173121560) (lf 111063962566726) (lf 6107127827)) (node (lf 1564855) (lf 783709902341521432) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 1135017065582231616) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 801717702841630732) (lf 8658034753) (lf 8658034753))) (node (node (lf 1400995) (lf 1080962877555081268) (lf 1400995) (lf 1400995)) (node (lf 110514207752328) (lf 9150548914451132366872) (lf 110514207752328) (lf 110514207752328)) (node (lf 68727060930605) (lf 860264503768612872) (lf 68727060930605) (lf 68727060930605)) (node (lf 3326251) (lf 5905874964) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 909834881834975252) (lf 1335429)) (node (lf 1360008) (lf 1135007172595253302) (lf 1360008) (lf 1360008)) (node (lf 8043708269824413548682) (lf 819754091852234796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135037413930598604) (lf 860285394758287372) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2885787659) (lf 3514795) (lf 6980042788) (lf 2885787659)) (node (lf 133602945179827) (lf 981902377450422358) (lf 133602945179827) (lf 133602945179827)) (node (lf 16376283332) (lf 900815587818078254) (lf 16376283332) (lf 16376283332)) (node (lf 136905641205941) (lf 105015306682418) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013723795) (lf 900809545336029200) (lf 7305793462074738245692) (lf 12013723795)) (node (lf 1531963) (lf 819734301314039824) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 9298276004821570879540) (lf 14832853197) (lf 14832853197)) (node (lf 139105067180221) (lf 1098953083653881864) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 103364831690892) (lf 119857706909740) (lf 134154512400466) (lf 103364831690892)) (node (lf 112713432342661) (lf 7527091320773662916632) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 7896125307828606435400) (lf 15906676933) (lf 15906676933)) (node (lf 3383707) (lf 7231925394598193938444) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 129749620555796) (lf 4630585349)) (node (lf 1053944579064422562) (lf 112161125400640) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12249124504285601153036) (lf 1080963973643681836) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911023) (lf 108864469516308) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887652990688889487364) (lf 3342701) (lf 891803991590617126) (lf 9887652990688889487364)) (node (lf 33538661834789) (lf 1117015863829921888) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108007568553951430) (lf 8855256909476329340980) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880279) (lf 1098986074036666436) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 107212584615960) (lf 8117513251714218213436) (lf 5838675991)) (node (lf 138001260109995) (lf 9298059812248247402512) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843423) (lf 9150503894947532996662) (lf 1843423) (lf 1843423)) (node (lf 1056879) (lf 103363220307976) (lf 1056879) (lf 1056879))) (node (node (lf 1319055) (lf 900815593925050414) (lf 1319055) (lf 1319055)) (node (lf 113812943986823) (lf 963853888912883736) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642343) (lf 9298167929425630068808) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490065) (lf 882782499758440460) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3408207) (lf 891810587452260388) (lf 9597689991)) (node (lf 11068532857727317475340) (lf 918844286085726280) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854107422429315212) (lf 138546787123244) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986896947) (lf 111063492804644) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301739535) (lf 3449251) (lf 8707709972986590625834) (lf 5301739535)) (node (lf 134153036538034) (lf 7895891089861657165840) (lf 134153036538034) (lf 134153036538034)) (node (lf 12691792317210438467608) (lf 1008905279020466228) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712122612) (lf 1564760) (lf 16712122612) (lf 16712122612))) (node (node (lf 48929945329673) (lf 927848735823216664) (lf 8707773037675025088580) (lf 48929945329673)) (node (lf 68723570810925) (lf 83567179038744) (lf 68723570810925) (lf 68723570810925)) (node (lf 942181) (lf 9298077849736501100602) (lf 942181) (lf 942181)) (node (lf 2023663) (lf 76968230027276) (lf 2023663) (lf 2023663))) (node (node (lf 1319065) (lf 878304193998700596) (lf 1319065) (lf 1319065)) (node (lf 48933166964745) (lf 8043699234030272217112) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 8855446079352376918102) (lf 15906726059) (lf 15906726059)) (node (lf 3227941) (lf 8707809035685718540300) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205143286557491204) (lf 3211609) (lf 945863679390810148) (lf 9740205143286557491204)) (node (lf 8781505959233624260750) (lf 1008918479804039244) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470404365078690807826) (lf 1008923970718318636) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727329415221) (lf 12819185706) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10035172900632860393480) (lf 107214463729699) (lf 1062942977796276266) (lf 10035172900632860393480)) (node (lf 1107989974220161190) (lf 1116971880478507024) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029609626) (lf 9298077846437966217268) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846119099) (lf 129755190755432) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269907) (lf 107214061027372) (lf 13288407110) (lf 1269907)) (node (lf 565315) (lf 8855220865286147522584) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1117004865827602496) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 9395535884) (lf 17249050873) (lf 17249050873))) (node (node (lf 10773348927599370608674) (lf 1116991671687995444) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 50033081294923) (lf 9150566928849641881624) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016824881924623630630956) (lf 860280996443275272) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522861) (lf 882796790993436692) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1062957271447273492) (lf 1335431)) (node (lf 58827831877675) (lf 900822190994817082) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 918833285130780716) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 12818939916) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 3228003) (lf 134148204068900) (lf 9597722763)) (node (lf 133602945163411) (lf 1080981569252753494) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106587207) (lf 7527172397661583638574) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549813) (lf 882810542942093372) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161436819) (lf 927848735286345744) (lf 7453376421863937851452) (lf 14161436819)) (node (lf 32439015923739) (lf 7379535378184181071888) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843421) (lf 927841584031465526) (lf 1843421) (lf 1843421)) (node (lf 141304224653533) (lf 882780298319003656) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 120958896783500) (lf 131952334995500) (lf 16375513176) (lf 120958896783500)) (node (lf 13758931077) (lf 8855256894083166552088) (lf 13758931077) (lf 13758931077)) (node (lf 7449944167) (lf 9298077857433082495048) (lf 7449944167) (lf 7449944167)) (node (lf 3227913) (lf 801717706465624076) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3375433) (lf 91266444738596) (lf 2483200005)) (node (lf 33538124898341) (lf 117658683621440) (lf 33538124898341) (lf 33538124898341)) (node (lf 112713566560397) (lf 900822184887795756) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946281) (lf 1826836) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731940491) (lf 3457393) (lf 120957419880486) (lf 9731940491)) (node (lf 4094074917) (lf 1135039058432458864) (lf 4094074917) (lf 4094074917)) (node (lf 9076798001593970114710) (lf 7379535397975390371892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 945864786217418822) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282175639) (lf 819744752580083736) (lf 1098981670956761148) (lf 12282175639)) (node (lf 9224227824150619963546) (lf 8043708236831480463376) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 9150666024534118629430) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 8707745983091911983112) (lf 974959) (lf 974959))) (node (node (lf 1269903) (lf 927848737299611694) (lf 1269903) (lf 1269903)) (node (lf 127007486173319) (lf 1116976278525181976) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282196226605860044900) (lf 8265105227498765598796) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195157) (lf 8707754992490189996044) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3162451) (lf 97862440861732) (lf 11208351879)) (node (lf 61026049810471) (lf 963880284506996808) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920488879339945998) (lf 1008916274136809516) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577896691) (lf 115461539381284) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956871) (lf 3391869) (lf 8707746001783609655338) (lf 9731956871)) (node (lf 1499191) (lf 9150269686876188377104) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 7527172400960118521908) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 14764728412) (lf 8389615707) (lf 8389615707))) (node (node (lf 87971199107208) (lf 981891931351760920) (lf 129755526299716) (lf 87971199107208)) (node (lf 16980091061) (lf 963853888912719896) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 9298276008120105762874) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 882782497342128140) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15100813465) (lf 918833290969448500) (lf 15100813465) (lf 15100813465)) (node (lf 57729259970569) (lf 9298077831044803428376) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 9298276023513268551766) (lf 16846250155) (lf 16846250155)) (node (lf 3162407) (lf 1062926485121990668) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10268778631) (lf 3391835) (lf 909835981346619428) (lf 10268778631)) (node (lf 1974417) (lf 1135019269370642508) (lf 1974417) (lf 1974417)) (node (lf 16309215443) (lf 1080987063388209196) (lf 16309215443) (lf 16309215443)) (node (lf 13724918087124272316468) (lf 105014769811498) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1224996691971768328) (lf 734170311808974864) (lf 9002857882564526833714) (lf 1224996691971768328)) (node (lf 4362526773) (lf 6715425569931664982032) (lf 4362526773) (lf 4362526773)) (node (lf 68725987057755) (lf 8855401024664405458996) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 630578717038575624) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 107214463729708) (lf 1062958370959065158) (lf 12550627475)) (node (lf 1614019) (lf 810731500105793560) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1135020364117164096) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 1062926485121433612) (lf 17249018081) (lf 17249018081))) (node (node (lf 1368103) (lf 1135006070465912884) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 9298167903037351002136) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824881924623227781164) (lf 891817738707189768) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3506479) (lf 11408850964) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p35759 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14dc2a545498a6e15222a7c5370a9d4b0e1c092c2a52707bc94952038a76480a0d0c1f10341482e1b7920aa5ab111c30b47c79122235c3e347cb8f9606c2969c041071d4b4693b838ea59f15b43514873912e21ca404c8d710114b360bd8196a59719fc1c78831119d4b2613580a704714b1e3e188ce8b6316c436952c58c02181c2be52c380ce16cc1e552c181d20394016438f86ee0e3a95fc36f0d6a04fc17c52bd8a5e1dd42a1454d8a3a1532955c1d525554aee376833a8a8f14bc2a352b98c5a18ac2be52b786de04fc17a48d591ae235295ac269046d4ace3a3874f0e554ac61bb8041025249dc1c752af870a0dfc24b52ad8a761aec1dc84bc975b2efc5d6834716cd4aae29787750a8648e43cb52a9870617842be433d86da0cf2953c1df0a991fbe40c87eea54b4a8c0eb81bd033516b62d885ad0ebd0a460f58290a547075c0af52a18dda0cf2919c77924654a7e2d180510b864a7603b91e591561e8e44587a28ff347943fc529b81aa099a94cc1d906ba14b494a433f86da0cfa94bc36d0dda0cfa94ac17b03394a4e2f080ad04754a463b186790e114a3e2c285c2844707a404b8222a51b18dc319857c89b3127c26c528b83d2025c11445518f0215423c3c2490f0d4a262698da89fbb132c26284c91b693f160ad81551ec93ed66898d0924e2345a7d7cfaf1f8a3ed42118fdc9f8b3ebc7e284211f71474e1ef8585071d3f1e12480970856474a7e2c4271f5f3f1c7e2842d1f5d2df65c98b7d251232b41888cb8a5130c141848cda96fb2e4c5c78b7d060e2dfa943c74f250b1d1436c52838eca1c22940c1410975474e1bd85cf23a649fa8b5c429084a45aa93fc1e9013a08a21c8c58b07211e1e218858b0b9a0ddc0f48097007a1e1a418c88b106149f60d981bd02cd49ee8fd81288f87222c3e152798b2a1c94351527790661f1640c87c48df315ac2b686f8a4eb158c2b286f88ea71d443a983b308c911a629b80e308d149ce311836b01aa0992938c7650dbe17b4280870b0c8a237c47088bc86e71d9c1b281d506aa0dca937c6230bde1912936c52f0ee21512935c58d0b9a07a404b921d044e49a68ef87d2a4cf491c3bb875ea4cb09dc05480ed0831498e04e822690072364401526181c6042a0b4c16922be163c8d541698b12162c8b0416582ca06d40b4525f823e121a92ec79d1055496e01b838c853f00b48e2829f05f149668ac84311f95495e0528416a4ab05f40bc8416a4a714ec0a4802d02ee0722928c81b249f23ac3fc524d8372071c085524b8ee214bc31084610c8e49268f28854a48f1ba4373857ca48b029420c523da486457c91e914ea487490c21284231fa1490e8c384311f8149067a784231e8948fe37585190e6148f621584231f6147a629e80ed23d148ee052841a89071bbc24184f4a473208c44ac897112948de3728175064d48d61b686f5246718ac3af52318d261cba0d0c66f023e0a9a0cfc19f03660682917c2bd245b043c095522b8b0e07ea914c5a900a60eba913c07523e31f543cec8db0f39229e166824d03f91e264158789114e47c236dc6ed0ebd1b5e36d87470dad48963bc872aa44722cc3eb45fd8dfe10cc2fe5221906a20a21c4c3770711487e37f8680a43b079401d824f03f9486e2e585f8a433011408280cca42f0ddc1c852158b9a09242fc521383ae058a908c3310391483e41688b391a622ca906c7010d011e3e418878f0fcf1f6c0fc478b8f162334340478784521f9c3c388290721482e35f814b05f1210e42188d9105148262c780410721481e088812aa40b164416881fca4071afc0a584baa4030df4329811108f547fe46f88e10f6547f609591fb8fb21f0645c87c0a3f301241d051f78dd613d28f9c5370aa117fe1c191f28bf717fc2aa85faa3eb172c21385fca3e717840568418a3e3156c2e151ef8ab217028f6c0a304d208e28f0c4b50d811f7e40188d9119100162d280050b8647843ef51eb806a00cc7f551e98c7211a239ac53d0c7211b2399c7330e8a1cd28f3c06500591f9629e84688f271e4c3f251e591d622ea8f1c8d9108520d63c38834800b001400085a50405478646c88a490a3230442850498b9a172c82451df91b21f9a8eec141039121963c58864875b168c1d651db8b8647663c488a6a3af170c2ad867a906f1e2441b51d5908e234c43147e18fc2236c40251d387fe212c3f651d191b61f82425c78f1095473e3f088db0fd1473646c87de8fd7234c3f551cb8b4a170a8e4c0ff238f224c3dac8c10f6918660ec80c5033105260a281490059185630c85630c2947160a381430059470e09e813b00594706375817d09e946fe06a80fca37b17cc05a84369a4f14e420284688f2f0d941b947958c461dc429880d503a6151444688930f2e1e5443e87b5117e13a407d842b0c892e8603e808500592e4e5d08d27061e0c0c5c94d279742349c1808bbe97430c3417f830b174146ee0da81bd033946e65ee8dc3098a370287fc13f02cd41c60bc817d0835414e0db81bf033907e60f281f885870b0c8295065a0ca0abc15f905aa0cb43ec1589068a0a7414c83882b121fd0b0e16182af057e4192829c2b5058e414a031c05f00c607223a5c74b0e8a061c27a51b7827e05921c5c377071546d68da91b7006200d47ab51b7a36a3c1c01d8efca36b00cc01c803f1dfd) (ReplayFast.packedGroup 6 0x4dae92787b0a6d31b941fb84e8a6cf471417d536581b611829b1c5ef24614d8637b84f8a6bf04fc17c53038c424c0a9aec0d708c20f64323535b81aa4d663cb930f01f54d5e1278f8ca6ab05d437283289f233e4412790f6a6a71a2c395535187260faa9a7c39309214d360ba84e8a6970a6c17a5349880a34229a3c13f05f54d161da857ca68708dc11a92930c06030c22a534184720d0299fc7670a0617cc970d2e10a894cf60be84f6a677188422f53398bca116299bc5b307914cd60bd8360a66706fc08553318dbe13a2997c1db0a3e152a996c81911c94cae20284f6a6530e4c22c872509354c9e3108cf8a64b075c0cc52ff9a2e1d9461583610bde1bdc32284f70c424bfa991c40523d14c5e0e980d70c42191446187b710b603f4230806b07460faa979c765262e4b62474c6e111d2188c10d88bb249e203c9798264a643076c28d854ea63f12bc680531d830e1bdc27b46498eae12f2321c6490e6e190a98dc50d23454c5e4478893114622e498b53198ee61e5a98bc70b0e7a191298ac1e123e54c4e1c9845881c3033c0708c8f0c464c4610d8264a61f1edc411530d8a7611f48e0530b8a4a1522984c79704b61fd441053078eea1e5a982c7750f2e48e42a2530381ae117a980c7b501f94bfe2028cf8a5fb18841d28460a5f7209446252f983c2153a97bd2ed0a8d4bd60ca854ea5e706ac19452f18a3e0662977c54525db2254461522fa45e03f2975c8550f614ba63148266a5cf219441752e58dbe139a971c42520e94b8638592df9146223a96ed2d92597471c07e52b583be47ca94fc8310f914a6e44d888ca4df05f4684526b814e02b43f251c983a602d48e48544a4cb015c02c81c8a4c71fd412d525ba3924b62919c1b1113948c607d8645245f1ee4462522b8c5e11aa90fc58f25954816061802ca3db18bc32751d7876612f28e9c0d701f945ae10c832891e3047c33782a8853f0dbc14f48ef8b06475a3cac4fd0f2923b61ec929e91d70e0c93248e98eca49ba2fec589243d15362c485fc8a6f14dc2a648e1885645aa46fc03723a5236e374923291b307b495a48d786d64a6a1c8c3770721234e127926a919b0ddc92d48c78b9e498a1d6c3790759230601f9204917f07949154897808248ba445c777246122060f791ec83eb07940fa426586d60992112c1e9044908a60f48228845707a4115422783d2089a201c37b0805209e0e891be8a8b14bc2a243a986f20ea21d7c379075d08160f382048403079c100420383ce080a133c36b04cd09861b5826087ff0dec1ff42ed86d20bb2192c3670649098e1b5826283f707940fd41f783ca07da0fec1e503f90e361bb838c88f30df423c43ab86f20eaa1d8c379076111d61be847488ef0df423b44e98a6213a222fc53508bd139629884e48f33209c3cc4115904e0452412c8271049200641388008fef209c3fb47b9904e1ee20d8c8970361015644b805490a7225c429485b912e216a40cc89711011ede44b87b6801f206400747dd90321f723d7c8190f5d1e9640c87a48f1b222c3c648879116221a43dc88b10f51eb644587ac90cf222c43348b9918222fa42cc8c110b1210646088408ffb23043fe47f591821fd232ec8d70cb921be46b886e9147238446f487f91c221fa427c8e1109d204647088108fe723843f9489b91d6226a3c8c8eb0f2121f6475887c90d723ac435485591d62152407c8eb101d228645c88cc910b22e44424879917221e2406c8b91019211e46988468f57234c3d5487791b621da405c8db10151f3e46c87ce8f0b23643c2485f91b2217a3a1c8f10e85227e4768742913b23bc3a1489b91d21d0a32ec8c70cb9157e44f855e8fa322742af47cf9136157a3e6c8a30abd1f26450855e83631f3c0d847bb8f9a06c23ccc7d103611e463e481b0822b1eec08a40558f320152007c791001d1e363c6800e8f0b1e1400752db88b2106a453c1e50b12229a191c36706450c9e1b3832686530d9c19444e78a62139a253c533094d12ae29984aa895f14cc25744a98a6612a2256c5330959117629a845c88c314d423043fd86f60ff2200c37b08010fee1bd83fa88f70df423d45438a5e150a2a0c52f0a814b260f792c8a57b075495e52bb86da4aea8fbc53923ed154629b8550a54f14dc95352818a764a02954c1ef25514a861b692a0a533032494c52d983a649b293fc5cf24fd49561c19254a4af0e0c92b525f8cde497a91dc383247548261bb9208a43b163490e52d783b647ca91bc367246d49161c19244a4530de491451f986fe47e2241c5390905470628c91c084ef0dc413b446d8a7a11b211ac1ef046908e60f78238846f07bc11b43a186fe0e82278c53909e110761c1841c882f0e0c20b441587061052233c53d08cd119629e846488d714f423542f786de0bda17dc36f05f50bf61b782fc86830db41a0433b86da0cea19cc36d0671084e0f68212847707bc11d42a383e20a8a153c1f1054d121e1c2848687930e041e444bf8a7612fa25ec53b097912ee29d84ba85eb0dbc17a42f986de0be2155c1f105550a960f882a4855307c4154423d83de08f21e5c38107950f1e1c083c687870e041e143c587020f1220cc3830831106e1c1841a896f14ec25b44b98a7612e2693c62f1a4d13e629c84f889eb14e427a44f38a7213ca27bc53909ed41c61c190708a97)) (q (ReplayFast.packedGroup 6 0x1bb419f826904da08bc19e93e12712343c3ba93b901622c4c0e989f913ea1ccc398866503361d1c0eb869b171e15f49b88ce907264c5c2da83b519f14f8e9f193ad01c24d246158cdb268a0d1c66486ed067e09a4136822f067a4f8406193891a1e1dd49dc80b11626074c4fc89f50bca1ccc39886650e8e066c0eb8b8f26e233a434d83930afa113c2da83b508394f8e9a48c2b19b64d141a38cc90dda4ee49f080b116264e2468781d3270a13dc67c83f50c42035c9c6d38d08bd4d169d693492712343c66d877527724f840588b1303a603844fc89f5260e4d6441180cf01ae22543db8cf90a8e03fc8f4863908d6101c222843f0e6644641ee8ce90d361a2c9a253ada6924e246878cdb0eea4ee49f080b11626074c9d68280a7734ee466d53e181c2336c0cf93b9a6924e2468787751626074c61580e109f614b428c93050a8a33d41a38893016a33243da93b902f61bb419f80fb191e08bc11680d7083647a467c534998562c4c0708d1719b607443b4835527c202c49ad9359191e035c67c91e92692343c0ed93e30a9e1e0468985ef2266111430a53e39a2e336c58981d118560d543b493e101624d6406b8cf926b6323c8f493491a1e0fd43cb882310a613ec29191bd19e94d26982850309fe4d2467a53e19856345c66d835516260744070926f1f46343c05a932919e94f7e684817d03351486290854ea7bb471c9c5487f90fe223a9edc1db0aa14f660eb8196a7af076c2919382a7ab035c07d53d3a6e60e3a9e8c44523d233e49e7c62101ae48c29e6c5ed271d4f2e44a8544a79305dc0bc8ba0a4a7031492953c7a38a06829e2c17702f200b29e1c46107aa191a9e0c17d03394efe31083f7277d1eee3da87baa77f1914924845ea77b21fc42b53bb917619129dcc1d301c2035407d87b10f6a493c44985450e6e1d9c1328d170432086c66493b782f64a5a9dac1770335210e421838ea73b188c06a888d1126493c3da88b924e64e7407d479582ea1b943ca53b38e8e1d3c39853b18f5e22da9d7c76906aa3ed2993c0cf01da4c9c91853ad8ef230ac0708c8f26b60d1c664817b0dda4a5c39880a30c0208e29d5c77901c24eac3058730a4df1dd493753ab89f614b498283551a2d4ea635b875ea74f0fdc9d2c62908bd4e8e334875ea74318a4132539f8be21dc496c888f11261fcc42788b904ae10e432286430b26187c0fd9399251d4e761248644a4df0d541b9926f26094e6e2e19399a3b21f529cbc7d30caa1f3a937d26f272b208c44a8546a72700f405e526f81c213ec8dd926f09fe06cc0eb8d09171e1314680939188fa13d43a784baa4df038427d84ff24de067229bc77b0a6d4e3e06a862324614e3697580faa717035407d538783420cf29c1c7810a9d27de2eb823681c3038413f89f6a3bb14ec8ee530b8ed24db24fbcb1301c20d0c4fb878103b6336c0e8854f261613ec291850d1a2e33d468487690dbe30ac2f9936d8f2e1c2c451881c9f6b074405a935893ef2c4c4fb8d0e9083210444949f783a60d0c66d8775260a4c1c27d8823112a151c7da8d170a0613fc4fb8cf51a12063c0eb9383171e33a426283931a0211f42494fb599b61dd40e98343260e208c44a854710b61edc98284fb01c21de46158fb519f2035c9ac80fd016202d4035938319ea33a430583f10c9e0e8c30d84609f6b30ac070834303a6336c983881b101e4c1427d87751f6a33d405a935b04f6323a7dacc2b06ba33240708343270a342413d86e502ea323c65cc21b065127de66d877503a60d0c9838823112a151c3db930509f603844fc89f50a0613fc67a8d0902fa4df41458cf901ae4d6407e80b100d64e0c67489f387260fca145cd27080a03ac07384f3090a00b2070c0e1271203840ed854b05162c4c9c38cf501c2344c1a1850d1f6a188c13c8c8e85174e1c67a8d13068627dc4f9938b06ba336c6648c2b0ee607442f880b526324db49ac8823103620744108c8f019e06ac06980d101ae1edc40787f3117233e407f825904b61914321863923d6086445f873d04ee1f4c19382070f0a0a2c65c538ba70e33d407081db1a260d0c68b87650bda336c0e89319103a208445188b90c8a1cf438584fb0a954e263bd930aa70f0384994c52325ff076c2a540e19a260d0c687877125fe0d7466d8c2b03aa4c649828823104213ec44a88b90a8e038467a85f109fa1914684861b0c42188c29c86eb238205f427b8cf9191e11f494980ed1a0209dc262821502ca2e3a070cd131a1e1dc497f8cdb03aa0d0c6159319104622542a3881b249e4c1427d835d19924ca40ec80c901c24e0c674808f02154ca66898d0f0ee2336c0ea83432632208c44a85470f6e27e44fa8b1305020dc499480b101960624061818f01f6033c06b8cf90a7a07240a491c31a0213145c753299a26343c97f834319b6075498284fb0ee24c6441188950a8e4e0c9948ce8a70b1bac995c17d26554e0e4fc89f5099e2e3c992817702f249f4043807f00594bfe68b8d0f06864bfc67a850319b64e060ea9304a5ff345c6878d130686336c0ea92fea6ff07541a19304a5ef4bdc32252ffa60a13ec27f93191a1220840be88b925fd4df60658198a6f71dec2908548a6f34764458537787ea117a9bac77b0a424be29b9c7dd10654dc603884cf01fe4dbe8e38546a6db035410d80fb24e6) (q (ReplayFast.packedGroup 6 0x528c77a86c91de1528e36686cb1df147ee01f82c502aa47eaa50c56b0036084aa4fc5d5247552762d183a8a93713ac91d549980ba0f22a4bc09d0b9e1002a4ac6c70cfd324e649830916dd524e1b6836f2923047c33782aaa91f1754307548d808e0e82a45c8b30bed5226a3980baa90f112c1d054859b1e0c24692548390021d0aa40c36d06e251aaa3fcc55060a30e2a3ec36d06e227daa3dc655021e51ec148880710061f0c4648129062219faa3dc307060a04a4963867ea8f319941525477a76202f2a3ac097017951ce3d587d6a8e3178411e546f87ba0e3aa36c36d06c151ae0518234a3f704a48fd88bea8d300fc09491fb03f5519e3a687590db151961e885a3251d507e021941ea8c7196c0898478a8c30564094545f97162e265c484ff172151766578b81060a3332a2dc67f28b322843ec54578e4a0d82a2ac6230c89508e2659422a8a70d9c370889aa8a31dcc9acc1d126b1513e021878f07115136021803f1ff94e8e33693a2a8971b843855449807e07d2a23c59923f15116345869b2519342668483eea74b036c9d254438862406aa20c70527962392a1fc895103215140d184e8a773074c06b93b90a8d067606481d9033950f603b943ba3e207ea8f3c1c90232479aa1cc1870dee13d296fc76725bd50de3bf86d4a86b037406f802ca867147ca18c77f0a9114863bd8520a85f1d9c27f8544a85b13f41fb9182a8571dfc8f954298eea5092a13c1d327a950960e98546a84704dc35384aaa8431f743e6541f8b260e3a6efc4d1098a377a944d1c5005a0a5417c4fdd9fba2ff45e584c717d53f767ee92891bb12fbe6408c5f09a62d8a5e3cbc7099e2fbaa0ec14b097d506e36f92e0978f506c6d684d1178d506e26184c5179d2fbe26684c117dd50660bb8196a2ab3ebc47091550862464208ec4d12371046608e81190391505e2f885ed191150565b485ed16c9504e2f88c02a82311f425b540f82f60d640cb540d8ed21b7c280936ca8170db40bd81c8a81305ec19f440b82fa102c27b54078a52032c1cf8458a80b075c9028160a80714a49be9387005950063b885ef0dbe13fc38553ff840e09da0ddc2390c6206ea9fec63927f703b423553f9868e4fde10d9354a7eb0ca49fa8796a60f075410d83470dca05d4983832927eb204440e53f381464fc25c7cb8f07194fc62eb82388fe3188c1a3821b04b21fc43fa924f104209940d29318a7df494413253b786ba4eda9f6c1d5260d4fae3728175101e0ca29c2c51527094fa610d834704b21fc43fa924f1042099439b8796a7cf05ec9504cf58dca33d29ddc89b27754f968e380faa79f1dc40e993ce8e971d143a547bb8f7603ea9f1c47d09754f0e9e1818105454f862ca86a2a7bf013c10253c383424f0c15253d18bbe08ea9e3c6df0e154f0e33684f4a77f050c17a53b988be4eb642c8892a73f0d840cd538782ee06629c1c285246d4d264079236a68b052c25e5327828212f296fc54325be1c22654c0d701aa32a2970c76725c13a96752847d0e9e13d2979c385070613ca94ac4c51ba933d610d927319ea0ca2902c529037a04f409d932526fa4812752c47d09e612ec20681489ab710340c284f69a2f059404391c302c5344e31087b10f6e215446193c29a0310146804d0f8f322172684c06b01f934063a2874909ee06fc3f24cf98dc21b7c6ad4cf590221fea66dc5ef25e533268ec87d08e97061c9c3874a991f1f0c3f64c2b88fa480a193c16d064d1ebe3d78832971f170c4fcd1d9105527d60ed9382837717843f240e18376038413f8d1281c32e3c9c48d0f0376323c0648cf50202031405f8cdb1856076407089f913ea17c467c8d01068e33241b6817b25424a5c68b84fd1a1214e48e093c70391345e8d185d704f208e2680ccf90376323c0648cf519b62e3c9c48d0f03b203849c084fd27bd33e60dd8c8f019233d461585f119b62e3c9c48d0f0eea075408080b109f614642a28d09111e224c42788b9086e19141fa83f70c361f9467c4b8f8376323c0648cf519b630ac0708d1706aa2e3a647ccdb185606ec0ec80e11a02344c13e8c8f264e4a540ce8cc902f20d1c10d823521a5340675281bb03b203844fc89f51a024c9c9e4819ca64f14ac752c1bb03b2345c7528d0f264e154468953279a2e3a946878cdb18560d54070863d0bde44cc937d3290c293a9666d8c2b03aa49ba680d3891a1e1dc461581bb03b203840859261019e414c67c852d0a3233d468485f1277d33a609f81628a6f078429b4b8f8be644cc589c27f0c2906ee5898c2b26924e2468781d319b64d1467a81bb02fa05ec6848cc909fa0d1c98241bba75a06ec13d8d1283774d1467a93ad26924e246878cdb0eea4ee49f080b11626074c61580e10be24c9c752834719921bb419f8219014609b4066802f0092066c0dd81d7171e4dc4674939f262e13f467c8d0908d647041d183b308de34049d5c4c5026e151c254931f90de2242752cb1326924e2468781d3275a4f840588cdb0eea4d1467a8c2b0be24c9c0708ea5260e4c147da881f104213f40d680d710de22e46848cf90c8a470431c846b0e7e11bc23e83a3263d4d1666d8b1326924e2468781d318564d141a38cc90dda4eac689817b275a4d249c48d0f19b61dd49f080b11626074c9f193d127c64eb407093491856336c9a283471992) (ReplayFast.packedGroup 6 0x90ca538ec307a6014402181f90fb61e8c03b81551c89196604b80ba875f0ebc70486591c1b08546fe46598cb2380610a8e0c8cb30a1c32c8df7842a380268cd1d90b8119666648043294e08546ff8df707a219623e6c04306ee39ec0f587cd0fba0ac445f428780860ddc73d81eb07ea108c2e58e631a320a1c3e68ecf8fba07e273dd4a706de0dc42ce85a30426016c6ff4e638eaa0db43ae836f06e2398c2b585e30426006c11a4d198846010ca5381fd0fb620c41c683d1051308546ff428786da0dbc14482871a31398e1b68371048608dc71bc2151bed38261d78945842a37d21d7d4a7128a0ebc7558e551d8a010c1ef88731d72108c1c688330fba22fc15c8e3690e70f7c02194a7199239cc32cc2430c7f4f4c0fc43af86c638247298deb1cce08841d78e56844300dc2d183d900a20de40f584230b960e344148833105620d43e787a504410ebe01b8deb0b460f64028837903d60d8c6648e4d0b9a384c45587c90b82170c32d86590cae1dac31f8e5f113a21cc731838d105220cc41a87a5075e508c03b4e63885a122c7314e418ad6084a709c03707b220c41c74ded806e0f643ed8831119a10c42118dec9c133ab41d6cdf107b20eb44664df1806a168c1ec805106e220cc41587a523b201d42e080f10c7a0a021d6c0350b460f64028837911be20a4419882b106a1e943ee91d9075a01dc03a81f90b82170c0e580d7016a1dac2f88621246137b62d183d900a21f4c3ed87d5106a1e8c8ec83ad00ee01d42e081cb01ae18fc9c64dad917e0ae47244cc986da0dc4534c5e1015a08f24a2c36d06c60dc475b8ec71bda39a477d837700860f7c02885a3128a3a0453488cd0862108c7148ed1014a51c2534c83310561e943ee91d900ee22fc18785c2928b168c02881eb0b9a090c0fc87d30fb61f5441a87cf0f4608868ec83ad075e196c32c865700ee17042e1862128461dac439889c82cf059c1cc822091db00d415d88be89b3168c1bc8944844339aca5381670afe16642cb837106de1584109805b06da158c00d823d0aca007415584d9009608847788ec106da0dc411e88ed1cf517f6a2c85fc91db39841ec80351dea07a42d1837911da3a4c15d88bf0fa6251641a87cf075a173c2e6845b08323b3a476c6551d2513667078e0d1bfe382c6fa8df71bf217341bc85a303ca090c32a82bb0f9e1f4c0fb422186da0dc411e94a70442383c7068dff1c1637d46fb8df90b9a0de42d183d50d8e079432a828d9992170a110d4a709b21d640e284bd128a528c1104285a7321702110c3d70e9a1d64368836d06e208f40e281b906de36b45348ca51aa634bc24f828d1cca39fc74b803504420584722815705090a361eb837906da0dc411e85a30b86229441a83ad08b610644768e9d1df63a0414685cd0f9d23b61eb85a30b8622a445088ed1cbe395c7338e4f0912109c70e8e4291db00d40ad88ec928b3b0c72a8e891d8e00d432a82bb0d8e19fca2c88be89b31d343ac86d1038a12f426c89451d863b1c1f086c71b3925161eb8e411b2d13663a687590da2383c6ff8e0b0d8e0f546ce41679cd6529c0b38e09128a47e41d080471bfe382c6f88def07aa13624a2c9450122384a4a2ce6b0eb2529c0e28e09097a25143a681b923721b0c8f9811d893a36fc08e8bd4a3731d64a5381c5097a1d340dc86d923e646e2704c1671c1239aaa55c5cf07fd382610a8e0882cf2514a558166a95b2f74699cd331a6d39060dc806b038a05843a683d7093e2f0c26281571b323904244854ea95701ac0e2874d03721d648f981610db23b5c24ec49d2372130c2658bd89a670c141848d7682cf01ac4a28e6b294e07140dc836f0eb212f46b88d3302ce0c145ea4e13838a06e40b049459cd6384c1d08215128938762c182bd1c395256432883a9df3161c9cd88be9d232fdc27e8bfc968b164415d81fa928b529c1f84941899613445a147bf968a2b7c2628b4a8f4347c40fc44d982b200e40588e0b1c1206e40e084d91c0e12240cc44d983720704088812503321efc24788771c1e1b1c26c4285821e07ac1b6836f00ee1e6c3d087850f8225044a2828502513a2e5658307159d39d611a8e6e9c2b08dc7374e13a94e0db41b783710022004c00a802f008e01241cd82130ad615b42ce823d0556384c70a8ec31ce637fc71b8e551d12161c120810f057207e43ed87c30252055c7604e159c760db41b782ab06e208f470a8df51bee37e4120810f057247f40fa4e1d8caa525270ac36d06de0aac1b8823d1c2a106c70e842901323a2c73a83d707b23bc273ac1e500a20de41b6836f055639d441a8785075e0444087849d090e3a42745c1c50e9a06e43ac8e651cc60f6424786d11cd205847458e609c2b07143a681b90eb252ac0b086d1295a38547328e611df239a2a56c74d0eb21b4474b8e931d3a3be61f08e8b82ae1b1c5e74e158572043c8fe88bf03f6164477c4e1386da0dc411e8e271c22386c70b8def1c2638541ec82b900a2106445f845b0fa620d41d64e758f361f4c03a80b5289207e415c85871d2d387671c8eb91cea380472b8e8b06f207a4120809700a20ae408794ad289138567138e111c36385c70e8def1c2638541bc81eb0572043c028809d117e52b63c687daa9571d540e0848d091e13d2a54c21507e1529e1b78371294b16cc0338212a947)))) (q (q (ReplayFast.packedGroup 6 0x37c470641679cd60de46648df5055e3964770858702ce107c7738e8d1cee528c12082ad1c3e22fc22582150fb63ab4701883107be0e32727c7dd03ed0de673594a706f23aea6face6b294e37d475d4e3783ee380691185f89beb396473583790486332473b43799cd60abc74694a3055a3b8472c858703ee1f6c3d18e3b042a00fc701815507b221ca157ce591dc2161c0f281671c9e0abc6fa8e01087e112471b83790b4607e43e987d7116639447648edd0b9647d43e786ff0cb63bac2468ed29ca30abc0b38e0108963b9a720c5f91d9e22da71bce6b294e3aea70dc371050138060b38df51c9e39647708587083e39ac1b88215249a332473b82810c7a07e43ed87d50f5a4764a3a8e591dc2161c73594a71c3639047264df59cb239ac6648df51c3e090473b4df59cb20abc7358cc902ce112c77382431ced37c672c81671cd637c4728844b087e398c7004df19cd6332472c82411c6d36b636685c2855f3ab41578e4f1cb23b842c381f91cb23b842c38167083e39aca5387db10623bd41c642af9cd608547278ead1cd63964770858702ce107ca538df5071a380c41987dd1cd633247278e591dc2161ca538df1117e39cc15782431b59394673582151bdd393e73582151cb200d47014e4d8b461702720cdef07b2386a715c1fb26e60e3270acd1b061235b2709c11106da0dbca4982ab0cca3bba704d25d071d37fe16381fa9bfb20d46fcc829071d37de1848311185d37d61e883df1bfd37b62b5861699930db41b78371046e528411a42218f4621ca0b3c16704420a1e14385870b0a394a143ceb30b263992110c1671cd608841578e59050e3acc02194a71d8607ec3ed8831042a382c1e9838e850f39ac0b38e5904420abc1438cc906ee010c0fd87db1062237c6f6485990b221c26f6c221055e396402181fb0faa47641b783711cf637b402d82130ac215ac6fa863d0c2537b602181fb0fb620c4a538dff07a20e3a664ce6b02ce37b466481fa9bdb39aca5381671d56168c3ea91d91bda37d636485be9bdb1f548ec8e6b294e059c75585a306de0dc431e86c90b860f646fe805b042637ae2b0856b0c250a1e7358167294e3bdc73581671cb20a1c11082af1c1e059c75b85950d3e39aca5381671d56168c6f587d523b2170431e86149bd70dbc1b881fb006a37f430b805b1c81332601a8e0c8f9b1754922428784421d343ac82870db20abc0708e650d9a3982143c221055e529c3a68759050e1f347618ec70da6529c07086c71d811f363e68ded008607ec3ed8831071e0f3c77848ed8e9a1d6436945e9808617a40fd487380a201da3e6c74d0eb23acc75b86d305131b24070428784420abca5387cd050e00fc11082af294e0ddc4398ec3051207ec3ed883111bd0a26a53828890e721cc1e883d31bd521ce01f8944875b00fc0aa943c850f088415788ed19920a1c1d68e44850f01ac3398287055e529c76183df28fa39cca538df510e63a826fac36d06320fbc65f4cc9a94e37ac66482889bd708547054cc99bda23b6a5387cd9d563acc70685a306de00d41ec805103f61f6c3ea87a323b201dc2e1814f0d862df21d7c5730d450abe1b682ad29460abc7298e850f9a0adc75b94571d3d0abe15694a3075e0abc72748738e4a51b2157c2ad06da0ad41578e6928ae39421d7c2ad058e0ac4143d4a3294e3a74a2c8e97075e010c14381f8875f0db4a3e8e6f047e515c741428787a24f4a110c3af050e0ab4a5187cd0442399415d8e9684430ab4a5194a7058e39547338e4f0caa08823e6ce5305763a12143c3af294e0a1c7558eb31ca6168c10a8dfd07b200d40fd87d523b21b242e144d98d9207dc1b1d3990b7d0a1e1d794a709b2195470483631caa3b1414383df10e623b475c87db084620c44664287a94e3b1414387cd1bee17346648e7286c738241b18e67008607ec36485e98faa4764a3243639c1219546f68221842a37d46f585a303d60ddc1b182211cae332472685cd1c261f2226cc3af1dc20ddca5384d91caa3a2476281e50086524c75f865303f61f4c3ed87d91062228446f83910d0239ec2f487ce89b30f446fc84d91cce383e021894489b3524c1e885a306ee0db41b783711bda397c32984d9042615ac2b682ab004608f47158e4d008207a42e6929f071d13661e8837706da0dbc1b8804b0036007402d82ab1bea15cc46f823d105239340f484d89bdb010c1e88945a7a607ea1d7d4a706da0dbc1d78ee1237238541568df9128a007402d82ab0cca3adc7638e0f1cd23bec01b8ded03f5251670a82ad1bf2529c4a28eab1ca64e3471981f7007e1f6c3d182151bfa39d6028815500ed25161b6836f06e2084c2b682ab021a0ab473a8e2b256205544a24e7580864f4c45f4df9a94e3a147448e4f1d36010c6fc88be9c2b529c1b6837128b251c4a518e4f1d36010c73a856b1bf207e41218e149bf337b410a8df89ceb010c1b6836f06e2084c00d805b1bf237b40fc82431ce9528e1b6836f06e20a94151856d003a084aa38c36d06de3adca3c8e84a8b30db41b78e8928f23b1a9c6c36d06de3adc7298eb51d0a093433282a505a63a7a8dcd4a71def3bdc75583d91c193bdea538ef587a20f7c14443af875e3acc704ce651dee085470594a71d860f4c0218e091d9a108c46688330fba0ac40fd4e7f814608f2704ccc91cfe) (ReplayFast.packedGroup 6 0x457255bcab71e793ceea668ab71e755336a649148a9970f4484048d39e5e3c0c7a788d31e45443ea6582b905a2443aa65d03305764022a64c3df07a645da55bcf4d07a23d024add3a3055114f629e80e3039125664ac895b0af91276361849d1b7e13445ea4aa19542131455b54c783aa07345fe54c58bc202b4296851908354d7631080d7104620843db885b11724d7407e54c38c6215f2284c509080a34042a781b3036e13dc3a887e4a98303549f292d8a97f17bc3b28644a97b035c3108460a977028c11d54b98e921d4439554b78eee1b42a5ac4fd25b152ce34c86d6a963074ca1754af860e0c145fe54a78caa0a42a51c3d125a5528627f8bde9c270444709549f8cc6121aa4dc11128d1524e33286a29cc700fc73154878b2a175ca324e9b858a07ea157c4df1d360abaa40c001071d47ee1c980cc9ceb00cc73a43ad8b0e0b148fd800b075951c614281faa8db14a40cc4e0d807e3832a32c7250c213b3e01f8ecea8c30444a305459890e125aa2bc03f025120b6416943d916617d24a2c04307b62512a0ec0a3047122062eb88809da74fbc7698b8aa7df130c2688b86a7bf165c0249486a7431794227528fa51e0e2292dc1d324b54a3e4fc928ea71b194c33f536d93f20e3a92fd25f10554cde2eb823a8f5f1ebc1c644738f0a11cc3e74d0f9a1e117a999c0d703a64b1e9b780fca3b7476c465529f8bae1842945d2ed0c8939c626f8e70a4bf47642de4cc98b2633226e5c4d11b9548b62e5842709be0fea3c5c78b105d37b62b08deca41b109490b437984920de2904c0ad0bc210728fec665055147d619583608f1f010c3c751b98d3e1cba78dd2c70d013c2e17c82fb052e3c06107857c9df7036c9d04ef7a4ee049277ac4d710ee20aa778c0db0c524fba777d2ed0c8d3bae3d0807a9da7132c67e4ed1870a497a767c2d103f53b1e2ea84149d8b01741e24ec18dee061c19f4ebf8ed21b7c9b64ebb8b96389e2c58e269d73019c99b4eb786b64a8275ac77d0db11b6e3bc86da9d6727e42e04dad87b616146d6494183664cca3dfc9410f7d3ac60f0942a9d571f0c4338129099611e2754c05304053a8613d8238855f026421482ae9d3f093c4604e9d9d3a0aec15e8f069d3b3c2c1688f1a9d37157423d47e78f5a1f9a706c24b1c193a561959292900f219c4034e938efa1b44746c7570c9d3a26166824b03f93a1637584f09d03175c30b4e7f8bae184a73ec26927e139ce2c381f89c1b0b2c7064e6f8bc2106a729d39903f102ee04c842b0175392e19582a887ff02642e583fe9c931734124928a9c8716949ef43ff88560ffa71dc7c5025138e693d921c9c5b1afca0e4e1187860f2c02e83f29993010c0fe4803807600d478047e1a5ce485a15bce5919921f8440182b69c1b47f40fe42b79c1a384415b82b91c61385e76b83db1dc13846021859303f61f6c3e18e0d245a38ea706c593008638bc74182cb03f61f6c3e18e4890071f8472c8cc910060b6c7168e330fb222843ed87c30b26010c1b6836f1c760d8437d812b025a043c0a78e9d16fa1b0c34148038b26010c1b68e1129023834156819528ae200a706c593008638cc3ed8831242e385c0ca8e431c1a10847298e389c2f010c71987db0f86385c724c12d02b23a4a719c5931c4b010c0fd4e17821e010c8fe4e119c2e384408782b903f61f6c3e1812902b23892716ce4b1c5e0b4474e48039006392415c8e9a9007164c0218803242e20cc3ee8e331c5a090c73d4e33857238cc73748039c1a200c15c8e729c67090c7394e0d9c8610b47244803848610b473e47e19cb233247428e331d6200fc15c810f050e07ec3ed87c328c1080640187d303f6155c2a982910fc20802401d1cd10063832725c2bb0572392a729c7251ca539c60898e709cf7164c02181f89ce7164c0218e95085a1e3e3c792169ce3196c23d4e6b82ae01da729c595088a38a62ea86169c470d2460d4e198886526a709c4df08f53836100855b052133266648e589c0f1e143de4defa39a080a664c2831bde164c2c8858d1c3251c475b8eb5055a0b4c6648e9f1c6639c401f8e13047e51243ed87c3025205647584defa9260db41b78ead008638347038e231c2204447298e290cca0aac1628015003a07ec3ed87c3106204a41c7814f02aa0f340498dee9ca73ab47068e071c22524c71180431ca5381e7038e3a9cd3005401180cc9ccb17342fc4e078086524c73282d103f61f6c3e1883124120e3c20f83cd240e04b40a781551c0e01140498e6780360332732c0431c260b14731d1fd03f5389e90b920f0bf1383671d8ead1c1a389c0b3804301e20b140fd87db0f46398c3e18e649c2704347094e65858a010ca498105240e381a729c2d11ca607ea731c04f02aa01ca730c6532419397e25683a308d52db6183831116d9395e2b285730c2d3956364867e9c1b38ec75680432926383445f87db0f86481c7694e538fb61f0c9034e0d9d5a010c0b385a529260db41b78371055a0b4416582a3054a043401186510ae6199411e8e291d023bbc7548e0d03f2090c1b08efb1ca31ca424c4e0d86ee059c0f387d30fb6217c3e7883108f617342e7921709ba3bec768841f293d37d6222949e9be30dc4082828099930db41b885d71cfd153612781f886f317342a642af89be10020b3ce591cd60de40b38043006a)) (q (ReplayFast.packedGroup 6 0x530c3e355f5a2b2467421191808f7f053c3df55f3861e3332af8c1b505f5574eae98f48a6a71d443a49352a7334e640fb55ef87a23932af6d5a1060e250aaf5cfef00763d92a9ac7631b195466528830514291d6e3ae875b022e54d20c1c1832a3153f6a7e83e4abd3010c01f901aabcf1d443a485112371547ea8f95e92bce2feaaf4c4d10996375aaf3c4c317d957962d583caabc717b497055e18cca0a9aaefc0e308cd55465cf830717795216aa89484abbb120425d55db9e9245d41ec919aabb335ac6dc83111799575e995928887a73d248ac83d322e957567a4915907be466aae9c155205557469a28bc6aa2f545c66c55cf8b560f0aae6d0272062108c80c55c997960c446da5563862236927eed56317b12f1e5e38fdc853f4cac14f5573a8fe55ca85bc5a5216d571e188830d1701297eae495c72b9a130c52f55c9ab922ae2ae6c4cd2b8d572e1868d2e994313342618ca0ab932a8c2608a6aab8f2a742638a64ab8b13342618d64ab871a6ca5c55c18bb21062adfc0a1013e0722908c75d0eb656a4ab39210ab7b01841e355bb8bb608e2adcc0ab03913776adc8ddd098236e2adcc4cd098636aaadbc09102c956d60eb92a50336021c03f817702f200b4ad9c1f105a93ade1498eb72b6306f417c55af870a0dfc24855ad83de07c4521950d143556ae00d83c685fb04bc17e4cef8a0613fc67755a98bb608daad3c3f7230d56962f785f119ed568ea6c8895180650bc5fa55a192920c245024e119c220fa2617c301185d567e1d28547275a4d92acec01f078d566e06a8c0eab330c2c07055978d460b0aacac1830471564e23f84baab23182c395558f8d3250daac6c3930935562e1d984b6ab131744308558782f60d64149833cab0b14a40cf558383da07c417b55818ea21d241af872caaff174430954c3876655ba3e3c635298505763e3815caafb51fc2be4c3b860a30eaabdcc4b060a30c2a3fc385070212da6fbcdf728fd55e649a89370af926964d189a50af926764cd899d0af955de14b82f8aaeb55d464084c118f555d626684c718ed19be3378496aae7052425e557188fe4a02a21d03728863d92ab7c47f096d55b60ef8550aad703bc0e4556986560ad2ab3c0a7047155968cd915907a245d2ab1cd9909a6370a9ded369277a4e9a3e5c8110f950c963708324aac314a422c555faabe0c441868b50aabf2d5c1878c1aaabb0444731555b8a324cf2aacc76d0a8d443e149920aa1b743bc1ef90da9e53052c17e44ab827212aa15ad10f05693a7674e8f28aaaf3f3c3648fd2aaab017423355538e921d5c369555186220c1469f554f8b4a16faa65d4cb211d408e80d902307a240d2a65d4cb20e955361498eb6aa971a9c25655498ee2151aaa3c7710a81551628584f6aa873c8c83a83df211d50eea1d8072aa83168c77c553f8086485a8f2c05123ca3932a9ec335039154ee26784d11ad954e61cc859b8d42166a775c0351dd554de1ce859aaa6b046c0e45533899231eaa98c30b060a305aa97cc0906222d3a1d8c5a9076154b60a582fa9bdf37bc3e9552b803a024a8bfd16907a245faa94cf4f234e0f648bc5527899e5092a92c35d0e61522ea4587d681ef471c07b4ea98b523aa2a91c1b523e5542e86d90e107a63cbaa83c3d722ed3cfea8395049e6b046ca8547e78a524c9232cc03b0fce196278bcf171ea63d0c1e78f3e9e2f3c5c8a683d722d13c5e1e983dd22fd3a7674e8f1705723cd2a90c32b05b5547e6f28c01098a3772a8ecbc31ac20c446ce551b8a52115aa8cc17f1741545e5de830f1b1d392e1698e4aaa2b011c049551380b212faa88c5ef1af1543e2f785f11b3d54360c383409e533a74794550b865a0aa2a7cc76d039e13442a342b5a1260ad482d4c39a9f230e417f8c54aa132d8c2618b5eaa0f13442658c76aa0b2d9c64084c518f5540e21188cca9d7004ca75483f90d620faa80cc630622312aa7fc30716a553f64208546a9f700cc78f54f986060c3461754f7899a2d62a7acc2d0bda307aa79c3a5095947968f28074a9e3046424351918a020fdc8c8525d840e0bea624c207268d02ee3d680ba987b49744664641912622e4320434d869a0d4c1a28c48869b30f41a68c56a9df028c06654ed98de31041a48c4c9c0f381c09554eb8036024aa74c0450199539e02e83c69d673acc1c654a7821e529a71bc58d1c6d38e601d8e38a8f70b24a3d537183964dc296dc5d925b50a7e2bc829e9cab160c72a520d808248324a2c585128939861678e609d77108c75d541b89fe506a2f4c5850bd148160da920491d30d3c47452f583b64bd29adc1d126b523ae1b888eaa983074ca60454d8076153274dc03f1d3551962ca9464a9cb00f490654a38b0a528a36dc36d0db53a7e0f28e9e9b5b16946d653a781b64e9a9b4c17526d14df6294937ca99307449c5530583a64c12995c1472991200e02188028817145c20548df8a2e4caa1bbc37711bd231e0f488c69183079446051c181c648aa29cc539238142d62d185a52169538e0f881ef29c30d84a6fc17b06815376275841a9c4b161471253458d7e4d12a6cc51329b1536e28689f4a9b311f4a6bc17d09e93c3e79082c51e1d535603283c4a9a706f40da8198a9a3176420e54cf8b560f1aa66c0610391532610682fa9e77076406f81c8956f3cec55b94c907b2) (q (ReplayFast.packedGroup 6 0x8a40b687848523196c14856d38d9a0f842e3531f8b961002256d549263e12b2935c62f24d64fc2b68c7010b1217dab38c0db2ce156a6ad48a690fc95b3e1b786b50ebd39be0568e6ead93019cb6456cd86be1ccab65c017004a0332031c06304255b16b6282d105764012b64c5b3078d5b1e35d84bca7a30ccc9e856c59fce0af482a466ba7460a92333c66b0cce1d7ab61c6b70ebe19ac25f46618cc2197c3af56c18dda0d02b5fc1d12d7b0d543cb56bb83a20d1c3cb52e981b64ba2b5cc823112a5092b5bc6b10d5e15f2b5ac3a327f95ace2eb94baad63188432246d18d661b42b57c6b323af0ecc8eb81c308d5552e09b84cb2a955ab614080ed0c725a5c8f456ab8ee25092b54c7770e5523561d993fc8d9f1daca1288911126235445c86cf0e7e191ab53c19901620adab52c4b300ca0f2203dc6b3097901e603d800100f1225e2c788970caa3c6ab51c35928115a86065819ead3f175420e569d8786573cb4dc5af0ebd5a660f68276ad2f4a4c13b569583a24beaa4fc49b293e124a030c06107895a4e0e88796a6bb07443b9935d0f2d1fe631186450ff2099aad0c76b2b4159c631493a52ce2099aa41c53506d618a4a418266ad230e0c1bf85750ace18442275683ad061192acec5712b395a3eb468c1d18960d4c632568dad1a33341aa8ceaad1b0d441ab8d6ead170e14249498b8c424bea4c4c989131600b2b44c6e127e95a1e2b0856b0c215a161e19683879201843f24e239832388c61656818a561ccab3fc7510e8a193ab3ed20b11e2480ab04c76b2c1159ee10a815eacf314acb3bc69f0e6559d634994b6a7eb0d1c10d87730c4659d413281a503564fd2b3ac7fb249e204440d832903464c62b39cefb274a59c642d87fea937077ca15412d8b26526a093c12d0006049ab31c1ab08bd595e088810f220551be019946e9cc3162473056378b26595aa9ac76d2a69564e3769636aaef1adcac955458dd65512ab8c6b92aed55be35b956ea6cb18a49b2555b806a22fa2a6c58d0a9954b6375955aaa271adcab855098d7e54b2205c6f308154f9e1ae93e688e70df423951e78702479a687c5351a1d3aae0888eaa9d4b4bcc752428ba5e60a2aa82c05d2a2543e634f82dc9e7f0b5439282da9543541479f9508953717d4907838882bb073c0ae496392c62a844b64963a1f2258c2658a9aa1f313442618958a1af3db486b4f8ba6ae598c7e8824121213dc67b8824f049241127b8cf8b04863dca7b6cf6d1ee13e2684e90f91fbd3db61288247049a3db27b8d0431ee2090c7c45043849e410a8a4d67122920f548ae54cf80ba533ab38c3cf07b645dab37cfcb230210948ac566da1163f2c8758659233559ae1d99344acd34a4c22844638b56118ca735667837a13d27e0c4211f81599612090d29c57164c0218e2aa95701040218fea9f233e44a555663a6ae43c2945c7712516551a6b8cbb3098a35c2b19d6331b154bbe3b892ef0c89598614992ba8c831dc43208544a6af59841219356acc33ddc124904aacbf161c1ec8051244d410e124825120853e467c8904d04923deab2ec249049e412aa55d0f71fb6090484c52fba6324becb0a53d3813a52aa664ccc90b26010c9e94a9f92d22a7c2628ab2acb71cb42478730acb3161c8d956578b16161484e56558b0e16342c9916caca742442119084aca31954340564f8ca61a02b26c6312476577ab08d6111b39436e86d8f2eac973cdc89883df22312e661838b98a1f3090487c4f9184863e4213ac2752b7559260aa8feea44f00d491381faac8f41f486f823f2239591611f913ca8e751cc0fa4f0d807e3c32b21c58d03f559061888bd8ac7f37dc5ab563d901e4fe268fc3091a3d53fe6fb94ff16cd58de1ad833ea0db1dc4b1b4fa99f52093c83650d79f56435c120906eac771d2498a5639860e0c445cf56378be24bdab1ac21b1df55826aa485bb1ddd56862dd8646a3731a7c8dc558183aa07344b151b9a3725602a57d4af2c120c445ce5501aa022d62a8cd5a12a3119662c38658ac6736042658bbaa89f164ca275631897a2f1aaf6c30706222e5aad0d5ed06225682b17d54725db4bb4321562d8436098ab15c1ed042d46e6b1587510e920d7c29691b8ac57174413f86130d3a58a61af82dcac4f165c1f956258ee24bdab11c86d0fe60962b10c4d109a635a2b0fc311060e24fab0ec1d524731dd42a3923927d9586e04789f2ac33169477c559596ce133c63140c78182031c8e24f0bab063c2a780d583029654b4abb8f008cb3090432c52a1a57656549505617836a070c08556158ee61912b09c08f07e558462688bc2ac1f1a9c25354f797de1344a7b560d87020dfc1f5560b823e125a3adc75102fe1d6c1a05609a95e34f2a8cd51912dd350660283051a81581e2ca9492aafb55c4abe51578a0615128aac1bd038602bc8e14faf82fa4c92470cfaf22aa2384219842f22ad4cb63b4834926d24cb4a25560580a60812b01c50d267954d63b79534ac030b2c81955ffa33e1b248cd4d498dbe3522afec1d50a8d57ee04892a281ef03dc2a255f3abe62ec2afcd5f92bf62ca41878aceabf70c2c1868adeabf303845818311159156c614995b106790ec602983b09d1701140494b1b96363a2c1888309162d2c6e5948adf060a2c6aafbc1b30a9d1e863d08076a8b3143ca2c54c38eae) (ReplayFast.packedGroup 6 0x512a492d2f312494c6e1bf968aa307108c8c14e8587060e1474253178c425892502c381070a1aa43538a051c5a29021f7c27b07dd252614982d68de70e1426684cf098229444a4975914810fbe48a8a4d07de4c5c98d86f30eca4cee9c48a548a1b1434979531b947229342b3857506fe261c30985f122bd1bce51c978f147a293406b83832f325ac4461885b26760fdc2108a450de6183c98d531787de28e448a978f147a29341bf8a490ee25e5c98b97998be2261abcbc91503a6188451a979714a258262669608af2f245451a92fd2f3629021f7c37f07020fbc0359797156e28d2bcbc06b2c1934263da8d08ab5f0e041c294b1828212e21f7ca4d07de1dc43b28a4926f629521f7d78f147a293448a83ef296229521f7c915149a0fbcbc78a3d2f2e035c0e980fd0f6a224cb5592d91a2613ec51a80912b5e252434994f914a10fbebc78a3d01ae0dfc1c0979914aa4dec52481d301fa1ed444996ab1a260fbc51a579b8d6651fabccd78f147a52c6a589797a6522922bc7c6392f1d5e5650e86df2f274d8452254b181ae074c07e87b511264b64a5884fb2f234bcc522578f87020e0c076846caf1b06f40da819aaf170e041c1862f08d95e263178464a5e705f497957878ea211b2bc2d42726d63beab48d3d72d211cd60768734af07075c0cd572f85265cba8fbd1fd11e2046c8fb57818bda4bbaa90d52105b95dfe0eb940aaefb05040b1471f8e3e1c543af577baef6134c2668b8aaef733942688b80aef311043f25777839e07545de5775827e0becbb9c5af0d7e5262bb8c7171bd95dbe3b885bb099a53f2bb6c34928955dae2d786b329315d7631794ce9d4b143c752556b8ba2174c3af54ddab7e55aa31fc5930c7d4ea62ea94dd0b2a5d74b7f84930d164ea2a9ec2ef2a795da6387871509355376a6e97678882126a1d7c563075d59562408492973f2e7cbb3830506023362aeec2c51c1d4eb60a293aca0fb1accaee507b8eae1d2436c441181ce1042348d6552c6e41f42c0907a8d0b1a14348857c8c7f010c31f4d198faa156468c509ba12e1b2484d5767971a0bfc5de4b9f996e2e7c1858d24aecb16bc35983caadd307bc02e8381008a5ba2bb1d69f1f9d1f3622287ccaec3038c06e8418aebf16142d28eb2aebb198cb7f441188221f92707c5931c1d579631795e4aeb7038cb81575982824eb635984baa5fb035c26092fd275a5aaababd2c307d55d56b329068aea71a1c368555983a65562968d2d1024d3ca635f8f28adbb16cc90582128bc302b42f0823890775b7441d4e3985a238e2110c2210fb55d4635a9346ab5308d407395a8a753110430b53779046216c31080d726ee035c41188210f6e22e407d96b10162179422a453b8a764ea2ba7c50325c15d369d182aaa9bb126ca6e84968303060424284f2871710941c5563b896a0f2a196c32d05553a262c88e8888d358ec234574b8be25852ba4c1d903351e66a428c0081f303e40d280fe826b0da409a8798ae8f06f419e487f81ae5142274c54510fe13a2ba2c0b1279d4bb697692d8ae871dc49e557418a5a5b32adcc235014e56e2b9fc6b50db15cf626785469ddf188c3b88eef2d555cee3b8939d2d555ce651c8a370059254e4a9894f00595cde10a950885230a44acc8bdc85230c341888b828227044c14852e3a5c64212b4fd15d0862469ab1fc5d508353e565d98d1d0602333a7bfc5770ad2185a6abcf7f047e3e52637c4512d3e1162620cd5718de0d246204d5786aa0d1c6ab54ffa9fe58fab9ac43121215cce8ce918108563f2a6f4d417190a17cc6f4460f8aea159c30757318ac20f22b4cc1ef2d315cbe35a82f8a1bf0a5417a4fb9a78a065a7b8cf7121be41f41208fb8ae5b1634700854c817702ec3ed572b986631341838c6cae5316942e05727820a3a2ab92c1cd03a22b6ab91c4d10eda5ae29d8d3b128e911ee329847aae43010c0208fe4a91f165ca474def9bde07e2b8fc1df02c55c760be81db0a1a066a343c6950d0e15f2b8dc3710c6e1d7ab8cc2d324155c5e3bd850b0a9155be0c2956eadd70114b75571582824a8ab89c7250c2d5c464738706ae1f1bdca6c570d906a0ea2b85c51b289307842a5440f8dde15f420784f6a4f7512401f810f24f55c26202844e91cf239c4128796ae0f18d41de846aadff0e0c2ca96fea3af1d243a391d6aadf0604016441388fa55bca0884b90e9e1aec0de81490afa104c27c526183b24982b82c3b50c6a11aa25fc46508ce1d5c0e184beabef03242285361830e4d82aa2c1bf08cd1bce3bd850b2bee5512377c6ef0de615f2b81c62f0fc956463bc9590ae03038c23552e78b1e4b9a278c5d30baa13c2b7fc5d50af95bf6325875e90cf219c467409d8a6a14c404e85cf0805220e1648e5487f70fec44196e6adf718bcb7cc77d0c9d5bde0529218adeb1114b79c0a501995bc6168955a87fb14d429883fcaddf0b4409352e7871e4b9cb76c6530a6214cc23a56e78a6214bcb7356eb814a00b2b74c0a300595b9629885330ca65b941c856e78dfe1412b72d2e708e95b8e299852f02ae135cb6d885f10e95b8643c883aadbf027c05287e487f714d429885cb07f5527629a853329395b7643c84d687fb02641fe51d5a3aa5b6e2988533022211da441d1e311055b663c091ecadaf01441d556d58612170a04dd1df0136))))) (q (q (q (ReplayFast.packedGroup 6 0x154156812d2f361e1c39384968f0f15e42b3837f070a1a8c24b45cf8a3e2a72251c6df0ed21c2223cc5790ace15d42b7830b12b108a604c82410b9e08a2096c12d00aa0ab42bc85670aea15bc0c985290a3e144c29584a308f22564386cce9141a0bfc0d144a3868615e401580210ace009c2ba856f00320a9c674895f12e6254c4b381a32af21b7c0ea933e88f30e2c162847187020e1482e849f20ad0e2e1c083852016127c803412d80aa0c2c0d14055a55e15e401585670ce61c9c3e086a308f20a9c154832b14020e141c1936113d21b7c18b979b13ca23dc1a184fb06ea0e041c5849f094611c4647812d1eea3fa483f9047007a056404c87870b9e518449e870d0f7a0594ba888e523be1e1403581ff00aa0364115412daf36279424f83811ede3d840ac812c9edf1ad4bcd89e5070238ec49e84c5099227b4664851b1d6a0904127861521c538ee0eb8ce8991f0dfc1c083831f5a41cc86c9147202a056401d82410252323c93f438b870a0e0c9b089e906860dfc1c590dd1f6641dc120897e8717280436f86b509f60e0c1c28f971d6a27c49418f6f11ca3de48438fed1032056401e838b09ce20cc0b78e3a9edf3ad42b38575070a33247b78f8f0c22090c7eb4f9787020e141e791729edf159c2ba838519923ad4120824f0c2243d23e0c2d308f30dfc1c291031f32127c7b790551f2e401401d965728c21ef43e0885f0fb211e42ab8e9a9edf440c7cc9721079e3dbc7078fe49edf0f3c1c1811122023dbc82c946124ee0e2a880c3cf0b2605649584f9986fe0e041c191052202415c8038f992e42164c906927728c1440e1bf8381070a440c82e910720160f3caee533ba4323e428a5d0eb04823f2a859c24f20d51f8602185930fc141e6a1989ec8fc310843f08e70a0db1ad417b480585c2044c40291d11229406e8f1882929c93a160bd8338948329041bf83812ac93906007884d080529560f2858d0b9650840fe478f8b261e3a520ca551482466497985790ace15d42b78999265e13f44ce4a41948225fc845837f1c820b2c31f901a9c8339040ca912c9c8329541bf83832cdd295652a898e987b15e42b394330d4529561bf838514a314a42494a4d8a521242524c60f13c5290652082ad1992422a522c37f07020fa2520c37f20f20dfc520858722cd29061bf82ad07a6290410a90b294830dfc1c0914b0b52009c0158021003226241e985790ace15d42b781f701221f4c3ea91672af247348ec96d5122928f601a858d1c8128d62e584230bf10f4e1bf838107a628d251cc29305ee0bd43a79746946b58340b295d31295287624b87270925281635a8eb4936b162ca814987987a01da492c74f0e8a1b5248ac5a92c0923863a7872c90af074c3ba85471132209444987b5111a493c42b806b11c2546c3ba80270aea0dfc1c0827b04725a4c48a89bf13262974a6482452a1524561bf8381284e2adc0158021004e00644c489b9048a3bea470c1d307020dfc1f6806b10af209ca8d827b23a626fa379d2ab0a2b13ec27f89248943188c83643ef89fa4ef20d1c3ef034629540158021004e006430784a12e721454013837f0a5a032463745158a2a3a12307c3810706577a250c1a314aa128452285111d0912862508a3d1492068c52a827d136a13f41fb93bd143a4edc10c96728943068c99d43ef84fa0a040d18a5500420064015802709425ce430583ee894312843078a49122a074c13e89b507060e144c380b527165e143d8821b10aa28749d397928c1f183c0d1851d14a9183e0d18a551d0a291442b9389149114360e980fa8347068c2868a4909f613fcbc844a1aa3628f20d1c1a30c1e14a4250460f834617942868a490ece09f44da88e10162183cbd189148c1f068c06484a1947217cc4c341a38a1a29243b3979504fa26d41b595a70c1e4bcc52284ff146a2814528979b14821bcc38288e5112a20642a285410346128427346f38c1e0dfc1c286f2946b1d9c297837f070a226c46e87050de719cc248460f8a5214345248a390c1e293437992f3148a215e1c1951b285a28f2379c50d149228e4281860f149a09f44da95f70de602c4a8d8a3d274e0fdc42b884f086d1bce2868a4906fe0e041c1966f0de60fa451a57a381aa5e860e993e5a7ca1512afbc5131489183e2868a490c1e13ec13e89b50c461d9cbca8645117a228c3828673255d183e31e850d14921bec9798a4509fe5e841bf8383234657dc30757a184fa26d431189152d23074c977450d8df614342919690af330dfc1c1844e8a1b147c2868a451472140437d89f5149a183c2f691a2af2b0e0c1c286e12f29569e13e89b507020e0c30d862908ca28f2a8dc38107065e228c8c08f07d90fbe1bf83830a4e113a13ec3ef04fa0fbc4c3979914aa29342f7978f147a159c2ba861107060e14a8d9361148a46442948a390bde0e0cad3551b930e295452687650c4228741a7951b147252fc93888bd148a228c97984fb2d15546e2ba85670c220dfc1c180c92a355e661f783832a5a29144c3978f147a09f452697a12f3228e42f895a6af43159c2ba837f0706184c064979f8a5a1142bcec51325e55e661bf8383019214b422b5191870623840649191147123861bf838308ae238451c54b18bde17b44c74a8387020e14299853512ae52c45415797941e38b454e568b8bde) (ReplayFast.packedGroup 6 0x6f4236875126811f060b58a230d6a183c28a89c92b1e26aa28ac16b0d6a036c545958f13c501560b5802713a6280449880db2e5e0a4c54a81bd00aa41b213aca2302d6009c28a87c113e22734b97829301b606f48368a8f00ab01543a88275068114560b586b5019e00ac1c08383120e242c28a92ab01b60d0c48f97872b611f06511838507064d8451589c509fe183c3e0802b257a224c45c94bf12ed28ae06d8a490c460e141c1936102d600acb978293037a41b40ff860f150e13fc95e92ab111a0d0c92783390432098a511c381070626bc06a80db121e577c5054a198d6a0bea2a1c7670a85261e01b8986942b1bb4ac34a078e9e1cba3e0ca070f8226fa506c1d32ab202d49ee4a078c4218a44e649e18bca4c2a4ebc85f28c526860158a4082d705ac4ccc37f070a14ac249405587020e0c02a497f83a65cea3c3d51b13e111c61a9835512fd0fae0e992ca83bb00ac1e9416b8f0e0dfc1c2816b0a3e124a0b5c02b08e205ac0d183eb12a607724c9c7672d725afa4a9c1d50ece4e541b941dd8056077495543eb80560d5452041dd89f60faa0b5c1a302d656dc53795af154a2b14238802b12a62b042dd81dd12623bbc97e895f952a5e3c4e9495382d6075c2388ac50eda00ac0ee830712622864a1290ff112601ac3da882704f6274a0eecac503ba023487f8a19060e068a2e7c6292b3d11c655c931b157a5e7455489530ec613ec2948a7708e2173c55a4471834614a427d979d155229dc55e85790ace15d42b78383133a11c42f9975b15160fdc996895f06b228aa0b5c16b08f22ae44f0896692bf29dc55e85790ace15d42b78383133a185c2f98355225111c6494847114ee2af42bc85670aea15bc9d7899c92a70e041c286a70d525e5a2e7c6df0a6217b44a189531136227445d85cf15165e3ca2a89c88b9f216c40c83f72cc64cc22a0c5330a622a6200cc01901260f4a23cc51f263511c606b80d508e109f628d845682d74abc0b5897313c22b120b5c6730056159c013857502d613ec29483d31482185c23c827d04724cea23cc355255505ae979816b09fe2abc4f0895e82d71d9c015816b0a824bcc3b3888f114611e40d183550622128c5574479a5e6257c36f870906aa068a0b5d2f30ece00ac2bc8567004e15d42b78019070255e44cc81cf0dbe150c96f888f0686228c0cf87050bca5e64a5880cd131e26848e081d91326066c1fb816b09d10fae97984ff133100ae98d85cf08f20fac01589d7098a13044a549d780560fac28f85cf08f2259c2648a648057173c28f83eb14be00ac4eb8fa113da068c50a82ff141d275e28f85cf07d6297c23c802b0982068c7d08a1513ad2566ba188c292771dd43b48abc91bb0dfc1c091908b9f147c2e783eb86fe0e041f585290056009c90c45cf91ba56bcbcd893b129511e60d18a070b9e3e8423c89e48b9f15d42b785670af2281c4ac8aa309a2173a503ca070056279417f8a0d142b06446744a078a3e3e84adb8a5e93af277417f8a06825b186c232405581c611b2015c02b025a015420f85670aea14ac30b496f8ce61b5a4a9c36506d609f44e449438c42188c238ca8b2f1e2722096c5290a3e00ac53b84c1148a296202ac37f07020e14096805508e210ac4a18fb2825b0e041c2812d1ede10947eb849f1f7d250e24f8fac88e30dfc1c08383070a3e3a02ac43108460152096c37f07020e148b1849f229901561c08383070a3eec24f8fc2805711c4bcd95af00aa147c0158021004e0064294812d12a524ee53284d114d519063108640825b29dc2688a7a80ab11c402a812d128611c2096c38128fe1d5c1c183850972070c23681bd0e9e13e409683690d4a56bcbcd84fb13ae259c4b7895f12ae2a0c3b6852b07ee25cc36f943f113a18a449d830704f9275e14189d713c30c440d149d7870251fc3ab8383070a12e40e1846d037a1d3c27c95af2f3638b427d8ab9155e2a4450a888d10fa4da4517833d127b0d645be48ddaf36237426784d315712376ad7979b12ce13344b744718af2159c2ba856f08e22a8c28f8a9d14be1344adb895888e301541bf83851ec2068c14189e508f24afc238470d8d320b5a1c5c239067101562bc85670aea15bc02a8c8f0716147c54e870d154613447cb89588e1b3e844f2870d08f2068a386cfa113ca075c386447185fe28321c5c471071614a42958a7e8717015428f8471127a237437d814f0a523e649578a7b0d320e2c4f0493d8056008401380190a5229dc262895291bb13ec0eb85290a2629dc53992af032e1d9c36f867302f61c24511934911b911c602a851f08e214ac7cc8fa5098a24f47cb896e927b14ac02a84711f420e2c49e8a0103ae065c0d1817b0692275a1c5cfa10af200ac1c582a703460d4c71d89729f4b15e42b385750ade2ae455e8fa113da0d5c4ce4fa18d324aba7ccc4cb0986259c7cbc1d7032e3de60de81629edf0e041c183852316127c8b84f618d32125a238cf611ede10947bc438b87160b2c2384f8fa2a2127c8a34f7986fe0e041c2911b093e445a7bac3810706119a7b7c381070a3e8424f8fa49ec30e041c18385223e127c8934c8f87020e14716979b2b5e546250ac1cf0a5650bc5624943a8fe1d1c1c083852a4612e23e0c623151d04b61c0838528fe1d1cad7979b1c5a250c50a84d125ae283a02ac37f070a)) (q (ReplayFast.packedGroup 6 0x13f44e889c3261a05f44e09325098a24e210fc9750b9e26ec13f8905016a21ac2bc88f503e2078c0f681ef0f0223dc37d89010e4a1ca47bb8f8d1f363e0c7e9854f0b22195415d81b31f9e1a04b6085a5119226c410f87ce920325d443587c091ef21ac2e7897503de23767bf8f8a90d7173c13f96ca90af182c7c545cf8b9e15d42bc482d8c4258523e0c1ef1f15173e41689c713a21f044e1818713621b8428b817d13661da42b388570f2e20744518823112a173c9928939033207644829527136e0e4c24d867326721c1a416c9d10f8221ac4e147c193a21f0427f882c8f8327444d987690ace215c3cb881d1146208c40c857912ea3afc25185e50bde19cc4e593d7138e4aac3e088dd13620d64a7187510c9d23764e886df0b9e4d341fa852908a91f069eb89c70efa273c26689b70a5256322e7c5790b9e15d61af85751351173e4ba89b30192241405888570ace27443e087692d7e208c3db886b138e509c4de82810b9e349a435c8570ace25d44d993d70a12272c4de85ef1315215e4d981d5105b4ca44e347c193a2270c4ba87c10bde272c4e189b30ace4f5c4e3880b89fe4e023e0c9b30ace032475f84ff138e183e9eb82808af3183c2bc85690aee1f0406487f784fe184a3e0c56712ea07bcbaa87c08fdb18840ea92fa8f83159c7d1460f8af2159c4ba8281120a183c30589bb2d961e1e05a8fa28c1f159c4ba81ef0c1e41a4379d6651f45183e4ba89b313a21da448296bf10461edc14085791efe4f5c4e3864b0ace02c42229427137a1f942e7c0cf26b115e62b390690ace25d42bc8243226515e60f790d30acf25d44d9834706aa0d444d889d10ace26a22bac9b303da0c2c18682ff1272273cba889ac8adf1d942f7870683bb1d94b454187830e07722b3c1f103de0d6c95d45418c6609da28ac1db25e10e961d2885510d6118439f94f280ab0154a1444798032250406293c488e305d4372832904b21fd440a43d38d261d3ca5b433d867a0ce42ef941c87171564416438586ba066a1c1c5a50b0e170a1bfc04106fd0e0635885b486ff3bdc1c74375836e06fc9cf41dd83e207bc37b83408347070c0b1416b8b1e0e3a015c1d3271d00660d181dd0032159c2ba837f0702266423c838b0c2226840b5837506aa00ac4b38ab5011a17bc78b402b834600acb0e4375803200ac1ba897282d726841c581a3133211e449d81dd02d600ac1c283832eb20f4c55e8931154a2b0497e897f12bd0f4e0d1802b06aa0f4cb0e892887a7068c01596bf1046208444a88b928522ad44a194be871709fc4d084791332068c015838b157a215c498438b88f2068c015835507161bcc494438b82d60e141c597590346266423c893b03ba00acb5f8823112a216ca148a9d2a362a2c1d2936504f627221c5c4791332068c00c802b126e259c4a989728707068c00c8901126e25cc4b581d106aa17bc4c589572f1e0a020eec1dd11ba077400c894b00560dd604683d2847b1fdc44c41dd803229144a581a300560f4c035816b03ba526c53241dd9232074401587750a8e0dd44498a5d0f6a5e3c41389b8803300640ee40278efa1b4a010c3472471006600c8021004e15d4082827904fe08f42b3857506fe0e0c1c586132f3e18421c5c37f070648f42298f8b131d0066522801886eb035c9634275904e4dac46b417390161f52096c7510e5d01568e388268043291402a80198042053c015801880ab068c1828055062e09e44d7812d04fe2842096c60f141607340b5802b025a3ac4507412d8ee618a497b9549111a22649278855104a4ba477d9365274a4c6448a8247239e49fa02ac1a306160154096890b0c1e242c13c89e307020e1471689e51216073401589ab08f227b43ba85cf11ba2772096c16b052641b4103838a80ab05ac02a81a306160734096851502d61ad4015827b13e21dcc0b9806b01fa09d43da89ed112650920b9c207042d04b6096805503460c2c0b9816b052641b40ff86b51d6e00ac1ba893b08e25094446924f25d2274c4c9897688e305ac35a8eb712760a4c83681ff0af2159c2ba856f13922af4974924f10365afc4ce437582d61ad4ac742758efe1b620b9c16b135605cc3b98a0513e105ce0b5838507064d841c08e2d0a82279409b89e90d6a00ac238816f02e60dd477d87ff112a09d21bac31702d600ac10c93b706ea224c13a4375940218a447b802b06ea1ed43c389ed2772264c93f88270fda01b4037878c8f0f05ac61e943688e307341b2816b00561e444468275a84a41e2096c05503460c2c13a838307021f044d589e32a8a1e1c1c0838302d63dd40e18a1903fe11c440d924f025a099a3c3c7730f0d11c67ba81b702d600acb4984710ffe2254a8d89f12d5650ac4f644718686098410c929708e228023e0c16b05260e2eb9781bd004e15d41ac838a84eb05acbc787c080ab068c185830502d60154bc7827501ae282c3e0c51513c509d60d183050616015413a8279121d09d60d18305061601540b582750a2b0a4c103906c84eb068c182830b00aa09e44854055870605ac1c08a230d6a09d402a8eb71356242c06d95df13c509d6067816b004e15d41c0838301aa035c4d589bf2e5e0a4c4e240559446033c02a82752f1609fc48380db123d09d651180cf02d6009c2ba8381070609d43e0890712165cbc1498515138b) (q (ReplayFast.packedGroup 6 0x209447b49739262032449081f103de1eec95d860b21ae260a498c1f103de1eec95d8931004207c40f787bb257609fc5168a1b0c46288449081d525f617c44c149718a5a067a1b4c369134925ae13f899e92cf14ac3dd495f8a56067a4abc0e30fc9250e8dd82f4924324844a18347068a56cc4bd494b8f761de4305923f132d250e4908985069656cc4ed4939a7121eea49bd3d7133524860f881ef0f764aec50d95b3124124c69c48a28924327541a8898280571dc4015487fac3e21fc5094657949e169c5014321a56e251a17ed3ed24a2099a174c52f00420dac0f881ed0eea4fb4411881b03620bf444d425f8042097c48180d50a5e0dac190865713020ba43ba89848caf14bc010836b03e207b47948995130a1dd49f685a71036195c4d148f7a7da286a47ac021105b097414047bb804207bc3dd88f7121a23dc49c89370f7600844168a1b11ea1da449084fb11ee15a42bb89310c224f5c51483730e1a208c40d817d0f6e493c0ce89111276414c6938a251df6509c120906892770084058935a92631eec010882d143623d43b488f703de435c0588930927323d44168a1b0ed223dc3dd802103de410c7b685f3144224c6064935b1221248641688f711ea1eec4908a1b126217bc2f98a2d14424f5c9c08a28926323dc49889379efe44ca498c82d1242286c47b88f5225e148c28b8a29144e075475f492191ee1eec01081ef121b086c869490184fe292a47bc8f50f7607c40f783551d0a240247ac7bb03e207bc52988f5068e23da47ac7bb004207c40f788f5043623de7428a3091eb294c0f881ed03de429486682e1142e169c95b8ac3062225c2479c6dd0dbe1b84ad648eba7da5a4c49342eb9036493c411836b01aa074446b82eb0361231e2998531152d21fe182830712d9147e28f819a8f7726140f881ed2b6625ec3dd82ff20da2602416c1f103de3a123ddc57b03e215a415695968d4b560452381cf128d0bf635282fc8e1b28c427f8a268caf1a9c44d45a783e207b4836445f83e207b495b441d804a15dc20c8a7909fa140c555952d157d0da60f8870c867707c40f68f290af615a42bb8571256e41b44b1431f8d261b5a18ecff30566418a173c4a5124108761c9845681ff1a7cb6640219262087407f827903e2244c13d892b004224440c3833b12460d0c9c084ff27ce24ba010c21f123a1884481877503aa14bc0f881ed068e00849c093ed25f613ec411881b0bca17bc42d880f125e0b9c4868f291242130c262892d2ea223fa173c21f123a0b9c06796990e921d44398835f05fe2422173c45f05ce0fd41af952d12124e0c49142e786d207c40f681ef21f6434c18f90ac81ff03fc498821d043e09ec5258a3b063a261452585690aee07bc3088a5305ce3e2a18ec0d70c421dc44c281d303de0c742f285f126ae28dc058852d01f61ec43da88551126117cb5583f51a26113c1c98a32863b035c310877103a619149e792f7118602d43db885b146e03f4a5e806b07ae0e8c9a88a3285cf17bcba240ff9262087449b88f505ce074c3ba821f27024fb491c887f104222e441187b703de264420e80cf2d32186c97d86470be24d5c53880b101fe01ac18e441d83a61dd49c093ed247221fc4c888211172208c3db81ef28a203f47da80b100d629c49ab8643063b0f8418dc9f314b50b9e10e8937062e0c6c06b82e68637087c47b42e7843a24c449b88f50c420d141a3877506ca074c29781f103da07bc479841d214e433c825831b063a0b9c0d887bb2466343c461803b0b4e195c52a882c85cf07c40f6812f05ce0bd44c0441d926e0d1c1a2821d126223d44bd8349134e18841a1821f03e200942bb81ed03de0c64855905b1272231c884845f083a21743dc95e711d6145ca1382770162414a49cc7e923be47443e98ea903ee161c92548f5862e24e413d88f501ae1dd40f7893b26b25d544cf493b81ae1dd40f885690aee07bc9ac899f01623e2c308946506be0ad44f749379262087449b893b06860cec13d8a2c9277087449889371272035c3ba9359016209ec0f885690aee07bc516899f1f164f9c3084939843e09ec54649378eea074c10f81f1126e4e049f6887f144a061c54284ff27ce2a4a43fc82310b61edc27d887f26ba262c9bb91d3297a10cc03583a307e2295a49bc21f06860cec512898303de24dc9e78247049a412a49bc1ef048a092c8254931a65e087410f8a8904f62acc13c8a47124e266c4988343068e0cec514493183a218840f7887f2cba4bea18fc31f05d30c8417382e9246524a68d1908d048643b248fd76d1d7e15e248cc7692d7d243e82d82b31fd5242e0589358920f121c24a490583e207bca6f4901930a294c1a78a1a91ef26441a38a2491eb267c525834714590cee0f881ef06720cec0df87512d3121ae0e182768f831b8428083f72699173e0e8898a8af3248c0c389108aeb0d24b4945679f16263210fc0ed0c725a6210ec5750f82173c2bc818912ea087c1408567138e26ec4e585f10aee15a430988f503e2078c0f681ef020a4bd43a294e306820ab44d88f4f2122443487890c32062013c01a821d021e381a3e0c567138e1dec97a85788aeb25d42e7821f0aee15a430987c08acf26cc2e789bb0af2159c9c085030aea274210fc5cf1376159c4d9886b04fe24140e8821f138e48e49c084fb0a06) (ReplayFast.packedGroup 6 0x193c2f293e904aa1c1c0598591272e2d120a9c02102a618f44164153883a183c12f83430042054c48e8927122614d431487752c3a4fb49c08823103613ec42d93a526ca0fd40b7892f09fe248c0be818709e6244423e82e728a505be12f802106ba54b44888903260e248a0a9c25f00420c6c3c9815315762a241ae8a291336086cb398efb07ea1feca96881127f22a9a0a9c02101aa097c1a181ef0eea4d6c0588153152626447da885714e1054e010825f06861dd49ad93ed10461edc41380311036493c42d93812c3a18a49d293651df64ba4214809902a61384422415387ae01441bd806b04be0d0c9f6882510361dd40e9852f004203541b581e30e861294914883d1072003c423949702de1e4417482eb025e054c951893e8f27097c1a180211476294c1ae8a1b130a086cb398efb07ea1feca96881127ee290a18dc0210636200429787670f2628ec4798a030c5223723c9c76704be0d0c01081f103da58749f6938126b6208c40d850309fe02c442d924f0f2629c45428a0902fa1f9c7948955098a2a023c9c021274a4d9477d92e9292e21343c989149003097c1a18021148e1da4b4988230f6e209c0f684e380d6085a18dc25f068600841b5831b148e2a243b485350c524d6cb4988231036207442d924f11464e9477d8801145224140c3899b0dba2a9c124889b278e138c17548018042086c4cd431b8042097c1a18767100258749f6938126b6208c40d850309fe02c43db885b249e209c0358031108a29c4542817d0fce2554267831a908b4e949b28efb25d20f5ca4b884d108a1e9441b8873098a48a2400c1d304be0d0c0108a3b1002286c0c38985148650bca0d888d1126493c3da8efb0492509a400c8011256293a400c0210c5223cc3b3852f06d61aa43a188012c6a2612495c3170df6097c0f889a106c12376010836b03e207b479485a7147e293c26186a72536556220ec60f1256292c5598a8d11ba2afc3b3825f06860084b0e93ed27024d6c41184fb083a13fc058885b15564e940be83f509e61f9c23e8a9e91bb097c1a1802106ba292c516899f27da086c778460f83de183cb658983271223724c1c60f120626344c8898513064e244d349838042097c1a1876926b65a4c411881d10b6228c9d393a5132e10ac2148187131e260a307c02104ba183a539c1c103725a9a537c065299929ae281926c94cb0764064852914c7288c0cc438582f60e12530c4731bf1297e075802c8a330d7c0be85192f052976293873294b7144c0be978294b3074c96e4a55896e4d1435b82a694930294024843f019a165c2ea87f6948b000400581289483140cbc045c7839601c491795a08b8b171c2a985c4946f00cc73545ab8b565a6a342c52902fa0a2c20280cb08a1006600c868494670064ba9468780321a1a517c0192dd5103e00c840e8ddf006437744138032104a515c0192add289e00c8fb8944b00649294a2380324f12510c0192d6d284600c9366818f00640634a0f80324552505c0191e15280600c8f00830700640c149f180324f224f6c019298527a600c95d693cb0064ada47c780321f1a4f1c0192889277600c943493a7006494449d1803250124e7c0192805273600c928c9397006490249c98032345a4e3c0192589271600c92b89387006493349c18032491a4dfc019238926f600c91c2829300640a449bb80322e82016c019005915f600c857c93733b4c07049638af615a42bb857112c50c860f881ed0642280a4dbc40512ad26ce98a833a9363090c1278f80935f3dac124903a935b42a41208f86935714a498949a993d613fc4f349a58d663ad24d0c69905b526760108a3314c64c1c53049998d8653da4cac765279915d63b4857483bb0d3c0ee498f8ed25db24c5c0e32ef125de0e7973c92eb019cb6e49738b0e37fa292c26d0a490a7e2bd829e92cf538c12f494b8efe4c824a1c7752bf924e62d7963a865b046c196493780763a22498c5871d3524860ea9724921b050c86f48f7887a523a463c35b2cc1104631884108f77006412e802125811e1ea2c849a81ef074c07b428b8a1e0a2a2edd64d2e0114962ed9210853f1ae414f43698b1617d212fc0210f0e097c10d81ef1242434a12fc36912421eec12f827f2712266cb658985270213ec0cf425f86d214944818787129605d449b81d3124207c40f681ef21a643ec12f90ac8a4b09fc1b4c787124200841b5857b0ad215dc2b888f50a4a259c47b8985133e260431187731272266c29793ed1036203c463819d02fa265c3729383113625ec3548368918f23dc47a899f1242261449c899b27da208c44a81d5131a49b427e88c7132d23de49081ef004224343c345258f7614ac2bb856911ea149406486130f7607b40f893b305ed231e3dd851902fa5d22292c8f503b21eec2928519278114963dd81f103da149429689428a4b07c40f68f29118e169c3c389210f7600841b585690aee07bc30990d7130a267c4ca89a3132e188c3b986a70dca067c44d852510364fb44cd48c582ea33d23c3c02104ba231414087bb0f0e23140f781f12576260c49090d72d964f5c51480b11222008450d877526b51e1e0f881ef0f764aec4c188c51222248430596cb0f0e2882462c1f103de1eec95d898303e207bc3dd92bb12624dd45148973145a1dc40108623019224847b68645118a)))) (q (q (ReplayFast.packedGroup 6 0x105c2ee84f49313288c0e449838eae16bc4ab83c692f725ec0ad81591e0d25eeb248f2492db16340fb496781ae074c6844801900229ba2d5c8010b55061e40081868cd720043354963900253724aec8012ad5256e400977e8e3f200438f4955900254f249fc8012b7124ee400974c925f2004b8d492d90025b0a495c80112b5249e40095be8ccf2004333466190021982491c8012d39018e4008062923f2004b67491d90023cea36dc8010db5246e40093a2922f20048f349139002502a08cc80102312446400926491b7200446d45ad900216b2484c8011385241640092348ebf20043af41c990020722481c8010cce53c247fd1e9037523f64008a6f078d23ee40081ed0e1e1c6430285ad0af919fe2c191db0cfd23e62c2838e91eb199472548f3a43a23ae01d948891bb33942618ce2912f476472648839aca13145d84873898603823efc65505c2529c3ef888290af093c218944e908b008c11d470987aa1c2241ecadb15ae130c56f483995960bfc567482d99aa335c27f8cdc9003200471f81591db5200671f8ee51cba0b1449887fb8fb61f9e3e181268f970f7c7074129821e0acc094479383fe085a157d1e310be0aba33dc6fb0cf51c2624f8709292a518a3c5c69f16f9195e2c982c50cad1d4e1808d228e871614947470d80824b42384c49f24511b466128c2709fe30b215dc59105765942342c4cd098636ba32bd53f26e638ca312c27927e50af615e88968c1f008c24345798b0a010490b4567898a133c6d7450b9c66164c9b9953e89c718843b8930324921912255c0d70c424d8a20ec3051a690c8e3e58cb885230a446bb8bb3061e333a190c693004d0c6e59e84ff16710ba6a508bd685cb007c67b42e38ae61594309428b8f4628da132c0111ccd09864f0864e84a7142c97c41e38d5a12aa0d8c17d05160e7c34241878c9a5bf20b8c6030c1215f20b6c6050c1a28820a9c6970d1215f2097c12f17ca130c5f0412f898a372a07ac58f085a1bfc3c58390816729540a284b8803f33bc67885011a09005e174825f002e007c497835f1211007e00b82e902a6007c4fe89db01661dd49c489ea8167097c1a196931036203c4bd802101aa097c1a1835d13aa4fe44f393851f6a277a00fc25f06be007a014c21b01aa1ffc41180b2803f005c00f81d114a5007e00b825f003e0d64518401f802e269c174802101aa054c10d801f02e205d40b68ab114a623d401487b10f6a493c41080b384ca1cdcb5d402984be294c010821b11fa03541a181e30c5e536c55d93ed1036207492787f304c200a49f480f504a600d4027831a805302c405a80b314f9007e010821b01aa07bc0148e7900420dac0f881ed036204bc00f82f5142d007e171801e8053008410d825f06861ffc40b82650e7a32e200fc25f068600841b581f103da07bc19190a3102e0b940d84017802e23d437d8153003e183c00f891b12261da412f8343124e23ac28181d5103a228c48f85f31205007e48981530c5e240c00f80b127ae00a449180b3880a145c32b402984be249c174890900424c1c1ac8910803f007c9eb8926803f240c48981530c5e097c1a180210ece0dcc0ea881d0fe6228c014801f125a1df48f685e504b2247c10d84ff0af1007e48b815304be0d0c00f8571099a4aac27d84ff083a248a014c90300420ba4484891306e620743f9815304be0d0c014892d2b6e0e4c47f84d125560d6429484ff1222248c10d840527420962014c2e92966242200bc32105d2054c47a86250052097c00b818706b226a200bc4fb04be0d0c010801711f6266c5238a29016607443b487971a02206cb1e8aa6802f18bc271801704be1bec1a1876703a613fc2b38a43132e1c3447c8797016656dc3be895d2e462ab22b3c4fb0c5e097c1a18021080a34040be88df09e611943a9864f0e9e11bc1d18eb50bca56dc1c9896308a202c42b38985143628fc527821b2c46583a2b3c25f068624ea00bc4fb003e15c420e801689c718bc1e685670ed2074412f83430f2e208c3db802101aa07b427180fc8caf1f94313c1bf036e06622b3c4fb003e15c452384ff14861076202817d09e611f41e48464805323d431283210df60ba40a9825f004207bc01481870a2e237c1b086dd083a261450d821b21d9107612f834303e207443b48797103a228c2b387088053008412f83430052261420e89db11e6291c52183590ece286c0ba8cb92796205a014c25f068600a49c08aa6805307443b4825f06863afc12f8343004207bc9ad938101624d5c4cd40178052007c01280171312267450f4625a7ae0c822b3c67305b50c8637d81530ace0c8447a860f9efe5b622b3c6fb03de5b2c7bf85668643097c1a18321130a291c47984e18be6074cba7432184be0d0c010876926b615d4270431b8f1a1f6cb2142e985d207c40f6860f0dae0c6c190830d12da4adc509431b85be0c0c18d460f861e0c0418586568af70f2455b45758a064e02270c99b016a29d220ec1d32652291a192c7a728e90c6e50982ff149d0bae368874529b10ba612f8153055a23d42b4857b05d21a8c38e927923d90ba647a82ad0efa054c317825f0c9e1c944b3874f1d690b9e0eb8f7926490956035816482df106c3f240b38042086c06a85751036493c13286250c4e186c12f8343101e0c9440e88a30fe61b843b481d103c6) (q (ReplayFast.packedGroup 6 0x3cce3bc864f0ea2596a793cf331e4d41e601a943aa0c71d343ae864e80cb01940a083ca9e6741e47995041a0c6090c12690d2935b26b48204e8d8e8e3a32828c56b07953e4e121824f1f253cb61aa93089e3b161c8284f199e5a3c641238f1c9e5b090c1268f2ca10f05ec7eb5051806a47927e8c2d32925355e86b8d57048a092c8284fa79fa24244125913294873dec5218fa6a0ff3ddc1268fa2a0f308fc79c5077ac8a43da839d0f1047e44ca838c3930239418e825824720d110660f6843f083124e61dd802c9003041c39d880112712a6e2c586ff1535417679782431e4541662628d96a0af093c7de50558caa424a51fd13d147e4262829d19d049e3f2a827c52b2565411e2cc83a0a087093c84b503b9efa09248274d559aaa36dc5048d6ea017447479c83df22853ca65e395d12d923ca27f6c833071d3dfe11b82350ac63dfa6bcc6851b6d351627d938091fb3b6c7ed836d0b563f6c19888fc988331046a2834f1af13fa61078fc29fb708dc11a856b2b553f5e7eb8d6f069e350a7ebc355068e3552697cd2f179e2e541838bb09f8b161caae4fc38c02181c4e08e889f7f1c5c2e986169c2b0a6c1b04d2f9c2a0c141888d2e9f7707fc0b382132ee22aa27dccbbb2c42362a699d56317890c26a5683092bda2eca184c3091a653ece2668bbe957f2afc7d6ca87058e40ca7d2c15902b63c227d0c5d50fc93e6e6d7935e9f33178c2be4f8f890212e27c3c393092d3e063308667092d3dfe00983a09eeb10848c74f6f81ba273a7b5c6bf13d124161b6875f0de324143784f618eb2071425e4807900e518a78bc74f1e2d3cee8bf91b09e631d640e296311dad3c6e4ae86108b6316c436986b50425289605f8a249db7177c76d4f178bc636ba78ad49109313c2e37b950c829b063c0a64f058b2a0ebc3084f018c1a18146d74efb8cc24f8277bc5770ad21842778c0a306b208d2772c5ab07921adc4e34edb866608da767c4090fc919e666b86791b153afe40083c89d6f07640cc4eb38b5a018a754c6010ef2181c38b8e899b5e1d7a735c32b2415399e3bb891e816706840594e5d824200b23a9ccd70ea62eea72ac5d30de31bc42be4e4b8a761aec2be4a939526362a57fcb0315920c1457f4b3d967a364a71fc3b90b6933d66918cf51b1538e60e78ace80330064aa946f58dea15f26ffd1ab0d92469a68ecb391e2a05647a94a1b9f8a3bf40ac8f048613286c1848d1c9bf317cca094dcb8d9245ec1ec8f509b5f1af435c857c907b09740108371045a0cc44de81c88f7f1efc41e44f78dde28ac27b4d39809247ea69bc23b0ae60aaa0a6ce69019a05344934d358bba1d7a696c48f0dad349e9f5888c82bb05744bb4d1791423952689c15305b5343e2eb857c9a130e4c30a4883910635a2682c7170e421d7a67ecd1b060635b267ac309177533be8dc9588997326ec4ee80ae996732cc8a286cb227532ce36486cd227d325664a830516f1323e01e8ab097c32f847d14c3da23244c41e8912082573c6c0954c17829253525f4c0370b0a4792373c6170dce15f25f0d12f224a404c157912a974328843694b458fca5b2455b4b1d963a0d3c595471f92ba1c7c30b4b3d9a520c245e049099212184259cc15b02aa40da58ccf3102aa4002573c1ff02ce246c178895d0af9106605284190ad64954565c1ff02ce07244df8062958b06fc561c1b703352b060c8818b039128de2ad85c086ff055ca37837f1066002c3d28a36957f2a1c7f54abd87b2479255dc2c528d12ae62d18ab094ef29dc89a4909944224224adc9bd12b52ad638c86609567012422580cc956316147594aaf992e2dc41888ca4955b249c0664aab8efa4a1c5028aa98b5a084a553ceb50dae1654510473b820e04040e444a791222234437887d094e12a439d81a909cd2a9602b9554954707640bd8198953f06fc0e181208e5727043954a9d937a484a54ccb19166a0c1c5914a97891a12e254ac29b046600b2549c3031a452a4661c8c1718362a3e18380e0951b2bac573830715ed293e24782dc94075dec07044f5945613d24a3d327145121fe43f8a4f128e0c245014a8b821e080617082009513524416d4a87858a0b248494799a90a55443cc4a859afa0c1469c4a838b223b3a006c49f09be478c42f931f001a11da540cd69060e34b253fccd3170e0c146594a7d8ca6516a53dd6e109a902ee01d824f0176153253cc311178929de1689012948f467c81591931f964674523908a94eb246c1534a71a33a09348454a6f8e0617ea52ad091211a1c0c8344a538dde13da157c11100720abc3de812a9497194c70948f3813223ca51dc8f1263a3b4246eca3b11b9291e0888e389487093451fc24b1fb528ee26684c719f910364ee802d090e0304515840d015d28c616282b1201128b620684f2945355d46318c5d0986317a50fc4c119a5286e18283111a6d285e0ac901894274524ab24a09868e58724fec6232c5927ae1b8814103ae47740af80871445279e34c82dc93c3130c2688be893bf11f4287943893b70cac47849d58b2654fa4e1c7bb04ed26a613485e0934f06fc92a90710c6211aa4cec05107b226724d0c039240d267e2c191ca933b05540198076933704240e449978b1e4b4a4c8c0ab039126364c68c6118b217b4632498f85a233224c6d50f1b3617cc6dd44178832) (ReplayFast.packedGroup 6 0xbea996d509078653542d782faa31b39fcabf8276a1ab18e499650838846463283bd08b233a090c8754383870641dc126824321a90e0e1c190989e4b3c941ec9082a297452c845532d81da09da990c52909354c7eb088d98a59708bc965531b86aa0d1c5d753158ebe16ac36053139b5e0bda984d08d08524212983cbdb0bde2f7a97ec5ef18094be65e685ef17a14bdea888d749bb745cc15546839bce132c6ed467d8d06155c33e52f587ea10da924d6b1249252f2972c82111724bd2835c4ff285e296444681ab10fa4b92826c0a304da56ea4acc9590c850e0e826824720d5080e3e3895680eb00d41c1804f0b4a229445591cd0f46080c4bf8074970f13042678b86a5e70d5c97994bea5eb17bc32152f38e7a15ba978c48d24054b8e3119624a5bf046c19f52dda2e60aa27dcc2a703424eb27d9cfb31f7141668a19058a47f068424a51b199e233cc52c8b06a2c71f1c2325111821e04448885143879a458a7efc24b1fbd410e7ec904323613ea67d49142a0ff15cc91f4a4387b6423a51fca3f20fe290a969c2cd2c0129de53b9068a5a3011410a89c2a59f193c8f695c0a4ff161c2d294709f833f0493f52cb8f761502859d08f1f9e093c8d3507f84a242ca7d3cfa720fe093c1289068a36742142159090a0ab415482d4f6d8b2246ca6abcf6d1aad4b1e8d9824f1fc14b1638c870f1d114b0673791e89d773aec8424fc1885e3f0295fcbb709862efa95ec3b5080e15f25f4c1bd17d106360c9818d03914aee0f88a22a573063c0c481c8a5630dbc8b993be9e2f1d5c78b52af8ac24b3a8b9c11722e54aae25983e8a46b48d430a529ba8221d3ca6c52978efe5cfa933d267252e54cc5b35297898e134c5af528f8b2a2574387861099ff34345c684c519fd4a362c3939b03f117662ec8414a513578433290a38236045c85182a4a50741d4b9a8f769a6b2afc3328a308bb3176469a4c6f891631ba93fcfb10852453a729c3830b0e394a8b7cfbd084a45ba929d15d24a6461293bcec5293218d44ab4c7786225662633cc6718ed416682c8d98925b1c8c78246498c9224b2933cc5d16b2132c6315251a4a21782932cfcb230210a48cc524b8086492a92fc73d261501ee03d8c76a4b31ddc3974e8986de3a22929c4251f9d19be3378786a2c741648b18bd8a4a34ff42ff50d7807a435a925c03b007e3d7a633c39318cd491e6368b5b0622313291fc5650c2113be3e3846a89db13bc2768450a473165c21e948ca46b165438c895d0c2548ce3a392d6a45f46e46825229a7de03827bdd5eb00723dea908c58524be0e3a906c4c516a12fa60da819686ff0f741bf4a9587a22fa247dc1ef15291f7e30688fa85930b243ef41a3836e068a513c25f144d4786ad294f49e3b16bc8f04cef87b23c7260bc27f19dd28b6ace8c16936726cc00b4a018d7e28020c2c185145948160a1934a84a71dec1294171a3f605c283ec14520f947ee13f8016a3cf022c041808f002e00b28f2c6070c0209fc00b857c8b5b07fc2d64e4186f6390204dc1e9013525561b78954a3b7093cb9649d3ab06274a8e7d2592339472e7608ed0a2a309fc00b9150a38b142c8ac4bb9aa6a1d9c6c94a5385f2560c4df46798cf23632508d583142113e627c848914a50fbe5dc8ba517762dbc1f78bb4a387322c65e8cd519ae0fbc66851c186162f3a8c8cdbd231f2f448c5c3111add33f667e82ff2b9545fe1888307174533d6a578cf48ea71d4c5ced17f17160bfc5ce517f860a0c2c65a4b95a8ba0bfc1858b94883b10745ec51738236072219cc299067145c65dd84c91b01458e2648dbea2ab052425d5151938a3e62479c42b11e53ecea9d8fb31761073e0e78bb2a29b1d9ca2051499e96456c1ef91a0a0b3416426084cf17a9416682c8bc2a28f312c631830d183930c66318c4b060e30c24d1c93513460c444c249c7aabe2d9cacc8c548a77181c3bc89c7138214ea8a2cb6319020c446284fe98ef207fc0b381ed1fd1392e725875e9c470d347114b5596aa2d5a89fca212ce944f63bc8730a2770b6c1ad82aaa2371c047a8510d817e03140164c77a21a446c63b8b62a2530ed42074c77a236132463b51278ea21cc288fcb690a062d6a5aacb6906922d52622c349188944760ce80c91281446e88684c1099e2d7a396d67f0e59445e634961d189944365ac8c5f098a31725f7cdaf0b6926664cc959517dd4426a4581fca20f18ac31681532aa54416ae191048b5b059c2d64873984e21cc6115105a6a6271275fc1890e752a8e2d58ebe82c32a8c1b0406587e201940b04e29887a38a2633cb5b18ce1314634410b83c2042a881c3b9077613da515ca2b09e5331e19b89f6998b06f405789be88f3097c23c819a867b0a4c19e4cc3ac96550c11f90da998333146608cc7285a330a7b7c6070c0219345108ba10e1e061a06dc0db2905247606481d9249a585c4a0810b123a3dba880c9411d6d43de15394e09ae335c46b950f5a1de09047e750e39cee090472c50dfa1da090484650dd87e25742063c0c72c2d436693593f1214b006c1e54edd885e3b726cbcd97214a3672496c92d2d8e15f286bc0411ead434e35d85b48d6f0524ab996c70d6e05c27c7c1451f1d43362be8e3f8d7638fa856d2e31eed42ae2cb948ca1533f4c12090f2a14b130c6cc50a386da072284bc6932d51))) (q (ReplayFast.packedGroup 6 0x448e68184c51a21243e518890e97332e645da4f9ba246038200fc01f273d372629785330a6a372267ecf9b19f944de2d682129cbb0c046944b4d8e8e4f2a5a4d02b233653cc8454b3b81ae03da172ca231cb9007e172801f09fa342a428d48b19ad0c6e18d8b4710a22cea18dcb49063521462808b4c8e1710e4385885111c5448e58784c3161543f6a4190af94ee0382384d13921fa44dc89191410e1242ba5a4c50309fa2d227cdcae71f35542e5108026aa07144c0cf4e0d9c1a44b2a7bca210db12a7e13b8a9f138553d69e484b8a9e7161c7315399a7ee02ba7e1c5872732170a64ec36f1f852a1664e8a8489571d942554d4fa2e255f2479c24f11e506c68fd81b0869b353c1a64ee58ed25af2118c0e50461343e0f78d0e9203240400b49ef802e09fc4f74969802e09fc4b44a67802e09fc533496b92d6005a65cc7471dc910660248418968b0f345a246ef810a32e227cc6ef09f13f0e3bc8fc288f3076423c4947928e26620aec4cf02b92b2e0f68aca95cf07c45735071a0e22f1a400c75910012a6e2168a9a8803026420050cd88fe4332a78c88107264c8444054298c7250a47674a0b9b5e282a72accc52661347e72a9408993b0c4468f4c95992a3272a14c3b728514f260de81c3279153b688c8e2b20d1539692e94e383864ffaa6ec2071385353e1a8834b06ae353a96fc2a725be0a92a6ac19b02ee05f424352a18bae4a844fb44b5896a0722a66ce69276e0aaa2efc5df0ebd530e96090d4a96305640ad8f1091030b7444053418bae27dcab3934125413e3603587928de708541f9424b840e0a02122c24504961bca139c2730501220644082c3291122067c68e6905c6185415493b729de22040458216a95f03845a88311183552b62958614a94f081ca844f8d92be1852125c24b047e3e32122cf772096091483454a1842a5d5a4cfc6c9133d282e6628a0aa8df51bc070549b89fa2fe26c3cd871d215256044948f810200b28b8c74722e1522e0e98b02a913520c0705485ab260aaaa41d5ff0d961b348d4547f9caa0cfaa3ac13f1b5e282aa38c20f05f551be187831116d5518e1f6945da94a085a706d02b232604448458fcb1c1a466aa2dc1c70eba1f92a2cc3e1233151161da863508c902be0bc80aea8831f942338635079150fe3e387e4a87b3cd40cc543ba87600e401f8f76a8773fac01d8f62a86f5b248f493f88cdf582c3375435883e1e3aa16c0152a5550a652f846aa8430db415151c5a38a422a7eecfdd099a133c5ee4ecf805a297c76742998532479a706c5871c19504e2d59498958711ac4d38ac2a8171cf497746458ed61912a02c51b0935500e217944e9e0f00dc0208f06a387470c66753f99d72480ca5253f7837e06dc0cb53f1899237029f7d5d527de0f6c1f08f3ca7df45741ee8f4ca7d70e8ca5e53e98342124a7fecffd0ebd297e0738a5e80bf017c2355161a35245841ef8f50a7bb11ac073963e825b1d2409653cd8d8e19f29e5c7490b69281e3a38a06a02f45c425d4ffd8b5a18ea114d0171ebe08a47fe53c9815e05229e2c5a51bdd4f064e0872ea74719b4a0453a1828212ec969c74725a54e7e00f8d10a73705f427952d38e9e1d5c7254a43948641d28b8c74f0eae1d647254e179c2e3ab2851d0a3054d378e2d5857c94ef29dc9699093059e3faa621cc75189e0d2462145dd8bba49126c3c50309fa361c1888de2861f322c64e830f16dd21168b885f88bbf177c19b884512751cb63bc872c95032a046da467f8ca619fa672cce51b6a0c346b4529d809e169494e4cb59526038466b8307196936fe6e184c71b7d34f606a93ae8d0317cc3404c3598a232041838c3495272a4c17f830d1a794e5e6958d61060e367267ecdaf268d32be4de92a2932333f465740a7814e2642657ccaf01c14e561218ffe995f32bc1838ccca4473e2c88b45fb8bf6488c4b6538fa87a1f5a852c0cb018626f241cc83915fd21ae4358a189aa341b41498d509edf3f5c6258c3f06923192208c41121490da637f8368973b58745ce48ed9ede1a4c4764b95a8ba2e545d883011a35006613f80170c5618b400c5107a20e193a0a6c0cd0036053262bc7e522c603ac1e44c3b96d230ec62b538396b630ce62683051865107620e8d72a6ef35bc5e883051a614dce3b497109abb320c6c683471ab94dae8e9959b01f9483eabd8b589e4f441cb7c4f199e323c9a8e0d119224a108c8994e018b9a38021c8d20f2b8e4704070436986d20e429b4d5c91ad14d9e59a831115a1483eaf98d6c9c4f17347135171a41e0e32662c1c31989364e5758af706222b1a590d1711642364c5dd4b21861e0c2c6c54b1d963a0d5459053639ae659046e1517181c2335c1888b8a9b270c345fe4b2b97820c3c6c94b2196560d1c5904c41988253b26a3c34f06aa351a1c5c38d07162ac25cdc27f002e24143a7940886d3483c1b44883910645c426784c1176d2e1e5ca8b9d170e133c26082ff17354d865f88bff098630129afd31b17820d3c5d2513ba2760b7294ed29d0b811a2e345869b0af938062c68e0103f94d5e347847f092d4d4620387e4a69b46747e5843323314d2ea4581f8862b1c8c30a4173862a05cc0fd53498ef61ca42a4532dad924cb29a0d173054d4cfe83d96f8a67717348ed4231846209da99cc6390e6a03b4b4b53319b5e) (q (ReplayFast.packedGroup 6 0x1d740e3877927be1f941b78e6914ea1c943aa8759271209943038601002e4794338847f1dae44fc1e583f101220ad44dc414d8c9605349ef8902829b0534481c27f0c1614ac1328e690c0e18043bc801709365da4249868b249a42da0a6c27f0c1614ac3bc8d391492012404f952d1d522ab49568903029a05dc3928494a55b14ac303860104fe005c9698d052f190536305827f00923aa4556852b029a5e32754c27f0c162924a968601002e181c89f852b1cd21de40da818f03ae1cbc2b692ad090e1254962878a829b09fc30580171d520532926c77904fe005c375952d0b5a28bc10b5245a412028c228472f84fe005c345860b0e5d418e9058ae72a1140ee1a1819e80c33ae486a80612909388e8878eb905ed2c7696182f695f32c7457c4e1b828e0bd25aad35f16a90ba6174850329352e1e281878e91072e1c44146e3a0c6386a193c6e3051e0c9a6f1c1d702c605946f18f96937b075c046801727b25064a4a927c869b0d341a789bc82ef075c04680170336067c93e80a102ee0114a4749bd99ba30b41a38cca869f1bec711834f06aa32f241ec165010e075c0b18ce90dae4a1c0e18577107a3ad4358808d002e26f41198686907b059404381d702c6059467486d7250e070c2bb8de31f2e023441e82809bc7023400b8045214a53ba2bbc17b2d4615da69fd21b013251da400c269042d15de9448340896b12d43af440d876e023c13f87170e4258ac926827913e6589c1f882e31bc6103435f945c881b023c4f996272c5609fc171840d2afa0fc21dbd613072609fc1db82e30b2e184c2bb840d03121c84047827f042e34fc40083f0876f14ac04783b713e640ea1dbc1070a5655e4080812d04be023c13f874504f24fccae1961b05c60edc1f983f1073625d4a049244876f023cae49701076e11e2ae4c08f2b8f4b0c1f855c3811e085a81dc25f011e09fcb13903aa48b45cc6ed924505de249aaaac52b0929103613f955482330464206559f8baa567aae0c03b1ca556fe2b58561258a4abaa37d46f289156eea0482aaab7315f44e68230ab6b284ca7393eea7bb4f7476355b3a5a612da397c6e70e5e185a373c5d30dcd2cb659a8b2d09862cc2ad7c00b00da51a2ad6c2cb225908b60118013045a270aad5c9751d7147c6498815523e201e2ad3c05d07ce024aacfc597087a184aaced77305ed566e35a94b6ab331ca4a37c4470c294de60ab83dd0e194a5622390aa9337040c4cd51af887e47e2873c5810b824de490a50838b9a172c873430fa8de0c3c186830b16f13e6684191ae9d2327047cc49e189fa278494a8e90ab2f1de4327559581f61434a455573aae624e624089389cc716347315245805a08341554ac395864912a6ad4d5092523863a388e0a69716349a555258dda5492a1ed43d033d564e1058276ab1f0824140558d850256061378216aafb4b0c10b557b8d9a1b2c84f55798e9a1d54397556fa6720a029e1c2811cd2270a144c6d705114c060d0943927851c7e3be871f0c9d0fde1fb93028cab224c0d6930082571954087812a8b8f035431185c6a7271d942f696b0874b035c8e983a50f613da626195588f5f00f43d793929eb71754a324f579eb63da41218f56839f073c6b981cd17b1073e0ea81ceaad735cc5ec830b19e151ce8c0908b1f9623cc8ce515faaee51028adc305061632c205bc03b28e602da8a7d15f229e109c8ad5183885a460a893c749224d0c8e1b380d50645559e067846aa5ef00ec0fc47a1806a1e828bed5670fc942de3338e4b090d017ea52805f042516a62d490b722f904860df81209a9f0ef46a74d91a5ee17cc6c85565a526115aab1cb5b099e31a28a9c42722a5557e31192faaaab184c2ea8202aaa35cc41d0554587e247e2a9fc0a303755436b43929f28fd4c1e0ec8941032d431ea868454a0a3093c8454dc7a12646ac1278fd29b2317c46c84dc59bd2371c2f78dc49bf3023413f8df9011a09fc98340df81be038c82897608b53168c2d490c6aa7b093c861553b8276058aa99c5ab079154aeb2990749a6336f46b783071a61548e0f680670059546e8bc8f4f2122597c8d35519a1e6090c849547f84be51faa88cd6b2c3a36ca7fecdb72c3a35ba031c1ff02ce43fc93e80629a7f07fc0b3895d0e421c5c68282711ff934de12f89c124b102ae0559173066a34da046c08d02c932de17f830d1a7d2a3e5478cb69c1300dc7044f75885a3dd2a87d2a1253d521675c827721aa573a9e0c2790bc14a3e3a78745251d1aee76294e70d764a02850d0a1213a162484f50a18b0e160c2c090a0943f287c666503b8c2a37ac9e04f7d84a23df27c9c61505c639fca424f899f123e4c81d4f258b2e39fa790cf2507c20f547904f939f263e227b6c1fb2c863db26f2d08f234e090c8774dd78d8e422a490cdb31bae131c6f2460f9242183aa45c9212916072c59341218386048452f550d8bc23e2aa45c9210c1e2eea868c24321a13fee81c84311ecd3d667fd84311eb11206011848122a902ce9a280b2a84306445564bef8c0e18045f78c9ca6934d2493753bd8766458a76ecedd1c3d4c2e6418c7d89fa31f271ccf771fa60b447b1460f83a638e220dc60f083530861aa930a94eb508453a4c199842307c6038c25277a30629e5c00b1cc5378e4ae8de2a73f027c07751418cce4c5289cc6bd125d) (ReplayFast.packedGroup 6 0x423c2c68a35144a3edc244848f1fb23d9c7ea8fe1136e2a0a51dc2d323f928968c2842322ba466c51a848f2352423c2c68489205e465401f89b7114e289251ad185084e4682059c0b3147528960ca913093ef4eb490182a690d31c0433e468185a21624329920110d2217c3ee88c90d0223024dbc7d911421f6c01f82d10ca63aac9c6489d883e37e4046827f28291fae01295b88b17162c51a47e98b0a57ba22fc45f28e9120600a84808f2b023c93b4339808e569a0bfc17f06711aaea45860f8a7e183a118c6330461060e13f818289cb52d4446924f24e613f4a60889311721dc4a2a87951c921fac2f386230c8e160446b81e70b4a1fa48e880d514b2390c1b5852f112a22743558855274e3f1c43e84e506fa157a1c5c5810715245e3e38c56908b1d6465c47558b16211235bc1d9144919267b086488a1347ec35b4369885a0da20d8c595258906060be851314ce4e1446f84050a1206c46dd87510eaa4e6c0c08db30ece26dc237847d13ee2ccc6d5846d03a60e8c48b81d727562f3248bca6726fa245c061946c93ef06dc9be8a5e91b34cb49a240f7816203da312c76b0eca36f211ccf21211d060e0c182390c4a4a7a397c6d721f908e62cb818304724c82312c279253227da0c1c62503de23640c1872e91b3175c13c82368e5f08e431282e31bd61854a3e899b02121b5c04790ab011a09e410a85e10e5e284cada94990966255ca8491b91ca24d02397c3912a9a34ba312c239011a175c30a8deb1cfe589c2cb93ef0c4a250436b821704f239f446c801b042655341c8463bad6659a2136d61705f108e631d808f290e165404685d703de39fc964810528fa4a7c34993750e461c3c38c826d1a1e16ac277827903de08e46ad9245091a56cc397426da8fa2ad4332826d254118ee85b8595253e51f473f8ab50c7542dea438595253e39fca3e826d2a1e199431dc7df042d17462e8863aa15312ec25c85af078d3b760eb8a629c53165c7144ea99e063cbc1208f229c2f437c7e64e0d8efa53da34ac6950dad3136a8c91aa981b00d401f8f1097df40acad6908a95df0f847a24a7394e61db43b78d6894e736d43ba8d6c8adb074c9b795948aa30efc31a84650b66085a1dfc63508ca0efca2289570aa21f9407385710ada3a2c3c3c04515391c7e38f908f0b0a41d238fc5870b2645722b6c63508ca0efc3f280e7036e06fc2d7945b0ae215ac2b081971a0a273c30b45518c6a1f940e181b708ca0efc4ab944517de18d43f281b70386058ca2285610c6a255c23283bf0fca06dc0738aef291a48f42d9856b038615c4998805f00d6033c2d7945b0ada50b4a15862709f61c7ca5982a7121e46c202fd1e914e6154431a87e501ce070c0db8465077a0efc4ab94450ad6158402f878715de2fbe0b18e8a95df15c457784528f0f18d48f48957050215c431a8465288a255c1df87e5036e039c3c38aef808e2fba3c3c5610ad618d48f48465288a255c1de87e501ce1544539805f0c1618d423291e9288a255c1de87e5036e039c2a88a730ac215ac2b6857100be1e1c4e48bc68f0f107c4e4942d0f0e1a8c15691c480bf01aca46921915de184c02f861695df48f47c58a2915de3134606805518d12fbe4e480928aa318d44ab87e523d206dc2a8828096932b1422693f6955314a45624a738c6a15ac2f0917c9443165430845e3a50e41ec2f14923808a0414b7a490385b65484a48440f8906103a38ac1d72ef919c60ad87a08c0f0114b7946019d16015c02c8ac08b5b40ac8888b48864309fc00b860b0ef21804303867100be0e84a46801104f6192c19087151d1216b2397cbc71c1916b638a8217038e2aa2190c60b0ce2181c02f83a104f6192c008948d029a1de410b8fe91f76067a02fc52b00bd05be93e932480bf19c4300860706421cbc0b7827b029a240c935805f0b5a1c5c51045ad9c2e061a02fc6710ef21cbc0b7864b04f61d3c02f8923042d017e2d6805e924709fc00b86010c0e45c43ac874f0ce21de4a098a12920719c43bc86010c0e0c84397816f04f6053413f801712061d3c3ac91711246284a481c60b0c961b6c4fb8903030e3414510c70f05ba091454849039d5a3b7470f90e32e5505be303827f002e18046d7836f0c16192c0c38c9d1fd21bac2da821726624d1c99694eb038605ba397c14d0ce2192c397432184fe005c51083208e5f1cbc0cf475d99be0c2c5e1472f8c0e18043bc827f002e1c5c392835f1d12542c4c846718c0e18043bc827f002e11fca7b864b0eba085c33880910e5e1c5c7448b7c8e5f09fc30080170c0e1de4a7b852b0e5e126cadf8b7c8ce31a7c33882dc8ebb192c13d82151fd2518a338c69f2b6e4e24325860104fe005c303877908fe53dc0a6860b0e521c5c74486f307d2124486691411dae3ab476e811c890b42a4849447f88fe19c430384890c96180413f80170ef21d742be84851c7e0ee4a544485802e12147688f3e890b1a7c37584851d1244ea3c9c35f05b11d7630386010ef215b41af872e8ce311fc34f955488ff11fc13d864b29523fa4a52447f842e180413f80170c0e44fc1cd80912b4e09fc00b864b17de2df20e3c79302cd0536305827f1cd214ac0a681c103721d740b3819b03fe1c9453993df149254b40e3856d1c7e241a0e3c14d04fe182c29581c10372066c1af8a731492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbe77686f701f604ac01783b7034e37d415e85330a5e3abc1298ee31cb6010c0828e0507be4b9c6d4847d1da9069e37b80fb025600bc15e8ecb034e3aba15ec3b727bd069e37b8e79013a212444288a11dda03ec09586fb034e3b7c0ca8ea31c7a0b3c33e86c91dc5069e298852f08421412095c615083e11142258e791d960af4757402f81f61bdc05885e5005e069c0958615083e39e476582bd813a478c41481af93aa396a0d3c0b10bca04ac30a844b1d5d04ae3a08531034e06bc39c852f271254b46f09231168d00be07d86f71dda175452487cd12465bd42228613002a00bc30a82e30afe1bec9c4828121aa081ca66913b057a5b1471a812b1d0d0af6776841306ee391c15e8e9888273bb42978e9d1be637eca3d8cd686ef0f7c1bb882f105622848ec86c911dd03ee13f80170a6a14c4297864b0c9a03ec9ef8a490b2e012455992d72dbe37246e685132206104a07dce5b1d5e3b8c37b8e791dda010c07d84991d96027442687dd12e51266a6d8df481f71bdc73c827f0a6214cc29780fb15e62d0c5a3823f1d46065423e849881f702c413d81af034e03ec3d8924f1d5e193431e80431dda3b8c2c187410a5e0b1c36480890bd2169475e8e6d11ae019c2d88caa8def4fcc13d8eed0bca02c40c186f7167e028c55985d71d5e4b2447f89231c0a38f472d8ee305a21f2a59fc7410a6a069c0d787390a5e2d049188dd08def4fcc0c180b10bca1d0429a8531034e06bc39c907320ce11148f486f7167e48c46e7507384f64fca833d3890c291bdeb5986f72c05411607186b724c11b4e2ca87570e921b4c071808d04fe165c55b8467072246e4bb386149eeb3dd48a991689f333e648b24d498dc2352255acab52161405630a8e59296d403e8f08c2919e617cc68a42bb8dfe0aea4deca25234d15eeb3f922486c7018c10b40898d920d8c4b9408183ae0234951808101122ab42bd4179a7b205e44de4fe3a02a0f5480e4fe1811a005c043807f0eb13f7697289189fb302441f845d98ebe1bac2ec4fd58bde0d5497d4fc78bde4bba7dbc2b924f53e0613882809edb3d5c124824f1fc53d9e45f8f6c9ec340e47f8824f1ecd3cc681b8f65049e3fba78dc2811df718dcac94ee1842a3b82773d4e505010886aad803504413b869a380929daf0efca4c9788956b3e0c21890c28003000455a4ddb8002376a25ac0010969046600081188c03000430040a78002029a4cdc00113353b3600095b29d930004a9940ab800202aa761c0012841177e00085de9d7f00049d04ac180022b02556c00115593ace00093149d5b000496e4ea7800245ca0c6c00103193a5e0008f1a8d6f000435b4e8380024a3a73bc0012571176600085d89cb3000491a453b800214ea682c0011a09392e000922e9c8b00047254aa380022a8a718c0011d7d38be0008f809c3f000477d4e0b80023aca484c00112112aae0008aaa8e77000439d4989800226223efc0010fbd16ae00085aa830f00040c3466b800219aa4b1c00112c52576000895c927f000449f493b800224ea495c0011255249e00089268ccf000433346618002198229ec0010a79381e00091dc9237000448d49118002244246dc00111b51d7e000875e839300040e44e0387c2541a6bfd3e308fa599a6acc0d70ad9351e6a38d59068e35fa6f8cc5b2ce2302a5f2c2b1058a403a5ccd4bb2ac92e5e0468280950b5d4435a808d1d6a092a534c83d06c12886a5895d286e30dc489746f18e9e1bc234ec58727891a36346869d0af925265c182ff172d1f868ad8f948eb300040eb89888e9b077c4e446f5957e51e448746e38d664f8a14dc0150536294a34bcfdd263d1a2695e943e8af7075c513454fa94a480c9614491879a15ea1ced183230e10848d14371a1f644ac88c90690fc244921b7c39d09210db621f96f2850f090c31f4205848639920e3cd4f2881071683194a4836306c451041c184be06e635a8a39129256c410786970d121bd20b3c30b1895057e03f815e80a755ec84d400180a6000414381c50e9a06e43ac86d9091212ec76b81631d5a2f1a0a6c9310fb2228416286c90dfe19f2029c053038a06e40b14053a8ce0004143816703fe1d340dc81c10a9e3cc410b8339020a3ada027ca8517322f92000ce5900020dc40b381ff0dc6041410b400186e200046f881c680030dc41438a490896059c0f3836d06de18f413f814d156639a472b8095055629a415680011c8a3b3474b803f021e0dec7038053009e3b0c1f38e0a80030f340b385a50b0e5ca445288ad239a1f7445f8001007e38bc1024a6986da0d341b08e311d063a9c08782b929e512f61908e2886e30dc403581c686e31d341b787591c06387c1b88e771cb2090404886d929fd0dc63ac828707ce071425e8ed71d5a0db43a6837114d251f47648ee70856024436c90709d5b1d340dc91f29c5f0b847174b8f80fe021c0164287850e3b8215bc585171d0a1e1438ead056e059c01e8ed71e4336b41ed936c9d570734aaf4e6f84ee4354a674247848e093411f9002848f3fcc1238fe29ab7356cb234e5186fa04447034df98856486a6d5c4eb1cdd356e6ad824d21a1356e822824720cd32e68399090981b40c49ca8fea806730347f580331e45315e10c8ec08b87168c1ea85c2956b15f44e0895d0e6128d62c489b71d3d28968c284230856) (ReplayFast.packedGroup 6 0xd443ab8595064211dc73f93b7035e1c643499389097a0ab44959064897b09e46fa8957011a1c8c34f91c3198252bc5048b2088eb0c8423b85951cfe1c943918ac50cbe1a4c140918d040e105423a8b7c88ef1c943918ac506a20c8432f875704be16543028f010fbe032406591710afa11dc25e83851bb652ec54f8280897b1c9412f8f0103ae1a4c3c544779da24f9ca5d8f1a86a3197c3ab872504be1c8ca9696ff0baa16bc0cf8445158506be32f872504be165438787230d264e241a88605035e45c423b844b07d22f1c0eb94d488ef1c94391819e86a31c943918477033e1a7c1a8449982021ada23ad4cd05a90d469c4869309320d444dc86bf16f90d463ab872504be197c2d796ff0e4616541908e7f08ea2b143f2870f2afa1afc96f906486970d2c1a88d4b1a9a13445d244998e4a1c8c20a44778d3e1c9439184150e461c940cf87570642165473f869308ea4edc9c490dd07e21bd45014475820a085402293c2885309fc00b89c48837097401089cc882b4a94bc68413958a3f82191d633257e13142688d82805f00bc19143fd805e4eea09ac02f02690fee017945287af00bc3c843d1805e227a1d8c02f11350eae38e87130ebd0ea69f5896686f343fc09f80451d850dde09f875880f701ec4cc437598b2558c88b437186e238a42ea82bb09350dc62ea82bb1cae38a41f485d50a26125c76383b308350b3e8f3949885771654b8941a79eea3e62095c27f002e23b40d38eb504fe005c55386031cd21b5c2ea82650bae1ad483d877d0d3229d434c86b30d5e4a1c095848728661ad483d90f729be0d3415d9765059e4f7c1b842cf87e2085438486f5003d0aee1ba87e4834f3ad4359827f002e2a9c30186d70baa09942eb86b120f616543be848f032a2e6c34c834d034e0fcc7088253adbe48620d3d0131d6a1ad435986b10d5e4a1c3be86c304fe005c31e89171d9256d488c86f5224244c40208ce319c20e9c908412b8a264cf204ec3df0b0a0554160870c80b71754b7a84450fed00be76c8e3d1dc6056471e802f008214cc29783db1dea0af2017c05b1d7a3abc71e802f013a0f341f38376813b00bc0d3848f1dbe166429a93df235e02747748ecb23aa48b202dce3d00b6094c0958ef284a7016c29a85330a5e0f3c0ac825280b7016c757409d859e00ba02dc02f059e3b641bc8eaf005e16641d48861106e0ec443188470746069c71e8e6d057607b4702805b013a46bc1e6949d1dc5027601781a7091e3b7c024859908de14d47658a2b013a48b41e88e791dd24e244fa929e87535b6c71e43798a6a14c42998ed9079e0ea423b847500060de21d4c5350a6621844328837105e0ea41d5855329010de600585571bfa0eaa0d7c5950e3218142d5857c834f38f401783d71daa122c1bc83870a6214bc0d38edf035e141a1ebce2106f200f4b6d8865105e3b8c15e8ed886f30de475743d18a6a14c4299852f1b9a12fc6e9437786ee38121bcce3d1dc6396c1bc87d312610de6017885f2db60b3a1bbd6e3059f123476a425384a6135c2a9970d10e90af61ed88f882570f4409594a2857714cc297815707ae20ec29a85332dad094e29a85330a5e0f3c26b887510f220d441782bc805f0aec1298e21005e3ba477682cf1daa5bb442f88c906f238f2167c2bb059e122475742cf85763bb40178ee90b12094c7108e5b00860b3c90b88330fba229c1bb42cf87f63b5420f84231d9636ac73c82431c7a263c46083cd0fb61f0c1fe82cf2dde38140a7860087fb108c7658e190ad6107c27592570bb6038cb528ac087f7010c29896e50d0238f2167c589032a38f475182cf26f23b621bcce6106ef065475142bb9dda00bc7748edf05763abc21696e7035f221441781ae85773b7c0178ee91dda094c7108e3d06f21bfc29883fb0ac2158c1cc8ee31cb60b441fe84270d023b2c76a923b08fa3b641bb82bb1d7a526470243fd8dfe5b9c44388cf279a3b621bcc41f087e0de21fdd1f91dc60fec1f38ed906ee3af21fdce051dc61bfc15d8ed886f30fec76542bb8d8e14cc29783e109aa21e443b88a9119623ba129ceed005e3ba42098edf1cb60ff476a82531112221444387dd116a233c90e893706f20aec1568ea31cf2276c74744139dda00bc7748e5b08263abc01e85890862485c41987dd1d3e38f2209c3fd09123b521feced91c7a28d472d43b18a6a14cc1d843778a6614bc1ea837684a710ccb73402f9dda00bc1298eaf08263882129c25307263b640178e210b2e094c77683fd1d96026436583cd0a6a14c4299852f09aa21d443b91e3119602742018e790aaa157433d8e8087fb3b640178e210b2e094c77685310a6614bc2ea959f1c5209fc3bc80171dc62e8436383fd08525c5c20a83b31ba910a66408dc3016a2d2a1fece290a5e49449c48e791cb6090464043778d8e29eca4e42bda9020eaa129c2bd093200bc7768e211d963abc2c78252857b3b8c24c802f1dda160c7108ecb06ee381415e8edf091238f476a8e5b1db226dcb7842bd8a6214bc21482bd07f912660178eed1c42104c7578421897a567a209cee31cb600f420987d912e5104e299852f10f23b6436383db09a90dde298852f2156107c22383fd1dbe0af642488850a0d094e212901b07f905ae2c7816b0f12487a0d3ce211dbe10bc757412ba442527207dc591136d)) (q (ReplayFast.packedGroup 6 0x40d7852d0502534c92e41afa65625c429681af047b534c17d41afab0614b410781af037a06d44e741af8c161de4ac182f908ae54dc395412f8a5a04ba07fc0010a5a1c9c07f812f86be5a840d7932b13a6030c0cf40ff8e4e4e2419d800101fe4a64b3e8bc7011e247207fc72727120cec000852d01fe1bb41ae93e7053a06bc995829b23760beca38824b02e244f207fd5f927121aac4e38b210002107c393967d24522f1c838832306961dd43cb80ff1046208413d820710b6547c1d496ad025d03fe9c48b210e4e59f41918775138e48a41a58bc72bf20004140830f0c16035448589aa80031c9c9c480ff0d5600041a1835d06be2c8414895f9138e02d411e827b061e4e2c3da882127da09b4b3e832284db02d4355938b0f62493c06a8475141a1cdc9888d4c847b00041af938901fe0a44590835d06861c9c140824b294e09b43a0823c84db14e4a9688f125260bdc17a875729c508f60008343271203fc1af8b210e4e0d7414889c72bf202d411e8281294e09b417187291f9639a4483426d80020d0c9c480ff06be2c84393835d0522271cafc80b5047a092c140904f24ba0bdc0da81c31d5a15cc295935329ca52ec7e5423d8502529c12593890d56067403482f705ea1d5c0e193ff04324a4ca9687412c3a545c2f89549047a0962000c0ff0e4e14ac000828104da06be9d981af140d000600b877906421cc4b4093b30dd20004345820f05ed09b6bc6925c8393062c06280bf137e1cea0a3c7110e361d7a07fc52b028e03fc17981470a561c9c14886190ba21b4c25081ed042a072429e826c89431c9c3698279061e271c9c48b2103b20bdc17a93bf0e8e06f40cc9389221a1a944d984a112d227bc18589008e830c8c4f093808da7083470d46198a561ce49d9932a8ba307c429581d908ae4acc99592bb033214f6718814322190bce29582f2828f14ac0a382f3818a02144a08618828f1c9c0ce874106be1c840c193b704fe0b8c6f5853d0eae0bcc00e8147041a24ac17a42f38e4e09fc6f582e3033a1d041af853d0d7e14ac0ec81c905e606f495d82f485e71c8438b840d15460e4410b90ab142507260ec81ed05e6288c71881c9270e277229ec279033a1d04390871706be060c9db81d904fe560c682932b0ba21f1c51180e30a7a1034756814b05ee3b2410a86d28e8314ac503932b0e7307649da825f221a067a393cb7d0e3b1a7cb14471386be14ac1909676890732545b68c928733120c1f983f1073244a224ec49d2cd61a5a384c62304f22dca1d2c137039601c41d2433da81e0d6419e46f7a20a1bc619095968d6f15842b18a328a3b14744fa46b18bde3082357c1b31ef11a6e1d187348d030c04690467b98fe5874629465f983a33ac2f78ce68537032c061829a86c709ec1b14601983a059e0b38b5885370a6c01645e98196030c24045db86b2067a240c5af0782120401645b180ae11b22c4ce1b277e13dc243456d8ada134c9f8456d97ba131c5ea45578b1a2a0c37f938e8aab365c6df84c1099a37022a9c2b1100914d60ab8fb68a671bfc9a54531806a3c32297c2db06b224ea283c27f002e0d8437894e089d700fc2754505951a4d1c6c944eb95061f6c3e182d1240d135e74584d58312063c488439d873a453a25eca2312c511dea828e8a88af19941698f350e4e1c94034835d0552045c7188eb687873604ae28d82875711541d042f1842e09ec89b40efa2721faa034c66500020d7c1ae88f1055201a40778e69087e2872077c00106ba01a4949866506be0aa401182a50e4e47dca1e81b701de0eac17882772b2e0a02077c66503e24b6ca6885990f8d01a6332800106be0d7415282a902860074011871d00d239dc1e183ab05f609c413991ed01dd0f0e000835d0cca0d7c1548023054a050c0348e7706a207c434d8f1686a309ac11a4069800219941af835d055200541528143003a1c9c0f88edd06a2115c2cc8069043a0bc4a16821686a300041ae866506be1c9c1548015003a07c476e82a5028647dc34993890d3601a435f95f9138e2c8414880b524ca27847e640698cca07c41d582fb138a3e02000c69b0001012e7f092a28003012c3bc852b2a4a0004b3b9478800314ac02587792f1a19940f893b328e20002025c52b033e0d4406580c30502097423b843f23d212f4135826927661a4c9c4866503e21a7c2468d392f1a455426a92a3006601a45e383c5078642f4845912d233a012c2ce858d049a37ba26acfe105f650b41534069a54601a45e3802d211640ac8ce8bef021a398a25fd1c72d5512f614091270cca07c45628efb1d2111deb3b847706a2113c14080cb0186107c8938693271219940f884bd01c24edca92826b2552256c25f920913be3b4c8e2447786a2113c14091270cca0ab425e93b72552449c22782ad097a4edc135952503e211dc25fcd012e0e3b4424944bd8cca4a4c1528ac527fd11de156844f0196030c9d993b72a4a48243a589bf24b90d469d9866506a24edca77801505025e34b3b925d054d0d469d986652f1a0d4405194ef046a005413482fb05550d4689393b306a111d606a856c86a3199477394cc833b0d443878719035e1c9439185950ebe061cabf819d04be27c488e43518e1e06bc0c382810e1e1c640d7875f0e4a097c4f141af8e461c940cf872508ea04143918479003a) (q (ReplayFast.packedGroup 6 0x42f401f82c524fd1626adb83f1042e2884a5284a100ce2aac5ad8bdf17662f745ec8355093a58722b6c32d0c9a192c2cb948d0742004413d86f1042e185c6f682130ba62b9c48f90632b5605945108bc30ada576a196c5970bca3c9443c861505c652b4196948d074247e49c4819f002a1c941a1816514422afc5c1913b118e092cb568876865b0c5443c80170b2e567cabf82e30c2a179444083430e4a341436b8589277a1afc19695b7144221da196c2e30b2e0f9ca418abf0e4e03847c7832d1f25162643c86151bd6165cabf88810e4a341436b94ad2b3e0b8c00b86c1110e0854045808309ee12547688588910f0b8c2cb957f0c2a22046828deb0e4a1b5c36091b7110b000430a4881a95a165c6f5861510f2067469b888090f31cdc589487797b62f4c5d987ed17b121d601180a3138521968208cb88f271a7c3c9486398ee30141868b9090c30b1415f90129077030c54e48378b0a3c8241ad51718ee2e341868c00900f07440e58bbc8607201c6928cd90606363a403ccb7151d1f867ca87e11291200e5818cd919aa33748358cd68ebf492c86b9074861f0c3c4018f1f00623dca0b6c77702da1d7a31ad5eb007e3dea318d5530c6218d434347898b3219942144739802e011454e84d68c2702942228a490c2609fc19080171bda4ea2309c4450baa184c2b48deb149202949d446198baa186430b44b78d6a2842251c2810c4e09da240c76f0ed6314a23bc76911ce128a1e2c52929190efe0ed852303350bbe17783bf0dae123c24683c507ce017435d87390671119e63d8b6715ee499c63183a518e50bbe1df8047078a0f9c02e87df05de123435d8092878b404c8909131225a0f5440342ef877e1f7c2cc80470742107c247848d0f120234b85807d078a20dc12f8e2d215212dc76681b50e9e4ecc1d782ef05a90f161df80f1083e1e24023825f078a539c240809501820bcc7d191330a9a41a21dfc3bf20260f9c1e68806877f1f7c41a804704be12342cc9447235e2a9423383bf293211dc3ab89830fca068c0494477a50245540608476906b20d42cc87de906b011c1d088350876067a41bd071225920d602383a10f12115424787de905f068c50787e5288255dc3e347898fbe016c94a923927be12348098be1058a41a2331d15f040516f635d833880b7165c023839307ce0c5489686630b7a123c246882f0f124484897912b093e067c02d812b1b8237640ce939b02ee361a3c4c789225920bebc684b88b7b198c31e83e7079a44c48908cb3226a168c2c185bd115a1f748098a8320d1198e04783930c2a067418f888088cf458c23386630cca0482403d12d0f12201a3efc2dd0fbd201e898906922420b1401f95408fef10fc4d347df99661b5c8574381a0f60e023e5ca7d15051e467d487911fbe42723c8c24d1ef916c602e85b08f175df4514478782ca097c3c38f968f131b34898477b8d9a55023a5c15915751d0616386c92a810af64fc82bc8553008c11682a88e77192c64e4737811a0002398c6150d6a3964acd472ba97e306a394d6b509591c9e15a82db01c11c8e0218f068e37010401f94fa8e2305049c8416182c2067a374d52f18251a967b68f571fe6090480145fd8bfa2a0a2a6c8eb0a991a2e05f89bf1ced0a8e15193a3054d1a0626f90268cdb063c55646198642184a2e8c1d914c514e61218e008a6f534c023805d1dba288c4cd8338862b4f6c29b92ff0ba24dec29c86d70629174628d86148b5f16bc39485d127b618522e8c51b0b5f27d49a445398ef61c8c2a4453784fe023c29b946f07e5128696184b10a9d0c5630a83150e52220224cc50318f90db6024836c8227201c08943ab81aa03f497593a4875326c44d6436f9ec64064218903086a34ec4732428ba8d21f6c005828a86973a0c30887190ebd0d1e1908e80867f0caca5d80a30ae60d440c78eac8677395c9f0430f807a00dc0218efe85e709140c18fa681bf10fc02480a500ce16cc0f680cd0932288c08380df04f22b2a177c573037a070c0a48ddb04660cfa14ecc7316ba0c44627426d83a2072c5ab423da4160f2c2d78b1c835f0d541a383111abd05d613f80170d1e1a844e240ff9a520c045e040dd81ba03fc5ab812f85fe2d4a07fc4c506161a0206ed20d14fd00be0ba802e80030c7c0004025924a14ac92c40018e4e000429680250196030c0648017137e031c06e87470eae4ecc959845705ea193c12540dd8196030c06480c70a5a2844529824b00d215ea063c0170c163c041258a10804b1c9c00080ff083e031c35e86b9004a3c043068d0f002e03c4b364025800214b43938971018e037495984570da606bc140812f03b2004c0128a62835f081ca6982f4825f1c9c000812f01fe25c41ae82351f22271a06ec60b1d19031e39380010a5a560c063860b0ded031e3938001025e031c9c486ab035e14b407f89710046004c1ae834316420a04125823105ee115c15480dd0bca341430d961d2c4a545a06ec565297253949498b99043a0eaa063c1af0e4e000409780ff138e25c406e80230026560c13f8279047a0bdc10a80c6847b0d74296845711e20bbc1548a4d06de15cc11b8f912b3e395206ec02300264cacac1835d025e14b417c925d08ae0aa433695910502076406e8988835f1c9c000852d035e08f410a9100847b14b411e41af8e4e) (ReplayFast.packedGroup 6 0x363416e835905b631440eb8d731cd217cc67482ab1cae37fa171d32f02ca01fc09c804500c2023400b81a306ee2a4a16cc2d31e290a0e00b84bc80c3018420a808d265e0a0c41e813918a22a14176844d2d660b8c30a94cd0d260b641618cd685db378c432428380c220f409c932f025609ec628946b10c90186adb8139032a20f4030812b05061bc41b042838d2615ea030d32f00c2335c41e8a850de90186046932f164e36241a1883d1a960a0c6c286e506ce04e405881d72efa0d7c6c08c51150a36342f788c51a461d942388c9b0d5a08641fe80610c3618849fd8d7a85074cbc41e8d4b06ce04e404681d70506335cbbe85191b02363437095b718a22a1469186ad0de236242f7876507fa23a43108c9b1af64ff475c96ac8507296c156883d0272075c046801702c6059409d813d145e54b41b041399f2e02349978b2703ae04e4173852b0a2614a46c68d851ae6058c0b281a3027e0a0c5348a9319ad0a0e1a183590d1e1a846288d4b016a17cc23882190436326c20d821504ed04e6173932f027213ec29585130a5236346c28d730dbe4cbc6c68cd71f2e0d0c0468b2718a20d8405a85f3107a362c33c92912066238c162926282733e5c1a1808d265e2c9c1ac835f18a2352c6c68139236e2a140358d8b2a6a0b9c27d85291ae602d42f9944b23fe03e209cd32f1f2e0d7c6c683591a9631440eb977d1b020d0c0468b271a4604e435682db05060b9c28985291b0a35cc91b80b50be6204c40b84711012206410c821b05da1f0464d81ff21aa35ea07bc0cf01ee4fda208c56b082121d60d08a4c8e2305f438848458a2606623f8c0cf035645ac13b47098a524d0a378c27f002e1df409591068d8b4cac4e946b78eea2ee207aca9b0aba03d2264c5690d6d0e9626483a4840b1634102415f827a057a34ac01310e919de22b8fd080d306740344531808614c2055c1bf01551036392840c8bff1d3c42245db8526388a2dac6951c19166e1e695b48aff3774490456d84be347a2aac69529ed06ce6a38c42815706cc055421f843e50a2252c58702e50a161428930893b1f943a8933c88ef1984b7f4461a932103e75c8216876337146364365a4be4bea194c5032bc50bae3b39156823b146c22a40bf8c4609d2015c00117be2ecc2aa802b17664cbc9c08bd8805700ac10c8bb306ca4cbc5ec811d17b600045ef876509f60ba405f845b0c4217fc99e939b263a1b7423e8ba917aa0d249f6961d1046206c42d880f07620ca425281ab08c102fe0008bdf023a2f6c23b8bb300022f7c2aa932f023a2f4c05f8ad300022f7c5ec82e909f600ac5d98bdb0eca25344a893ed2d2a587440e88210e7a187c30e88a311721c1c32186730d8e160c5ee892505d64cf48a1840f01624a4c2ed8b830cee0a32207cbb3265e2f649f6881d0fe600ac10c825916b502fe5d9932f17b200045ef849d27da208445c881d11460ba40be84fb039e04745ed8765129e4becb0e86430e7a1c1c33986c717ba0bac82c808f073100ae99781cf176604745ed802b017e103c2b680c50e124bea2b6c40f017e4cbc0e78bd9023a2f6c38492ee881f4cbc5d98bd900022f7c569840f0aaa4c12207d32f023a2b4c05f802b17662f645ed800117be1d9406293ed2d2a587440e88210e7a228c45c87070c8619cc36386d717b9031627d903a817f04745ed800108ee2f7a015c11d17b600045ef8477265e073c5d9811d17b600ac5e98621093a4bea015c0b1265e073c5d98bd900022f7c08e8bdb129e103c5b9802b15a6076406280bf01c62d6c1aa87f11dca2ea440e8913114626fca008bd71d823c2c1ac81952601103e13c811d0002185486a8bb3265e2f645ef8bdb15a62d6c125835519b613ec174817d0fc243545d9932f17b200045ef894f04162d6c20783550b3654e4b0e80150d2d1276000855517bd04765d993db17b21dd44408bdd05220c242b6811d0d8a1274615910f294e54245e98bd717522dcc0ff86e501b515b644082910e262d6c5ef93db17b22ecc13f899315a515561aa8b5a89eb436c120954288ef17bc5ad4151802a05449ed847709ea04749a2830889eb11dc9ed827b002a0cb49b1924704fe422c2c4919d1aee3264592824f0eda11d223bc4770c7a1c549ed8151002a3f648fc94470aaa15fc845919b22ea467c815803f0b46022223bc14f27b6005419695b703ae0b9cbbe8489091e15545234151802a0cb413d8151042a529427a8477248e15b4a418a2117b22ecc2c492f102391626845919d049a58722b6c27b02a213d400a821514422f7227ad4a5042a46da23bc32d04f60544b6c89f50912153a0a8c27f042e011c19c805d07ce1c54aa84015a9660054adb86d7091a0cb483d96f9002a0f3436184772336422c81587e1007e0b1494b9203170633b46788cf32a823be40e781510b4212b223bd07b250e1b5c33980150fc2169c73386b5252e480c99581cf1ae255ac1cd848f09ea15b45c18bdf05d22f5c1a984768adb0c2c2628cec802b0cb436b8599091a1a64a23948d0742123c00a94330dae05942b687470fc2480c82c94d3033e0be41a188f5244515b683d9287123e1f8223fc64b030e16d4373432d8ada0c54196864d0b2e11fc30b895d04f60f3431e95b70b12085437888771103281443cd4b30fc121de83886bf06111bc68cd902b2116)))) (q (q (ReplayFast.packedGroup 6 0x5c45538551091a083c2de821521a64c4c178c2e705cb09fca758bc71d42452ca7f420f84fe005c0b282170932083c7668bc72bb634ba008c0af091e27d40b082e50e4a38a4326864b27be165c19690ab074237b47df869902ca085c008846505e23ca493242e58c9a192c330872504fe005c2cb927911f2082694394e082c3123c9ef819e815f06742cb929f11ee12340b08017091e4f7c30a9589073e0a04251826f0412534c05782e482c3060c04680f1091e4f7ca2481611e7e1a6477b8615083e2474a698537152e2f1cb364161833a123c9ef81608e870b9c0004465ad0611948f489748d2f56dc34b804702c91a5e04680170dae16641fe83a08b2316443e544bd8b2212f2323c5e121dd04ce13f852b2d0e18544c594e6826304c4099878c8c630f7c3e344ef849a1c0446044699eee4244219908c839f290c84540e3811a48f40e78d610f8e13bc6ca80e30fca11a452b8d990c625872277cd61011a00ac0e6827f1b364c6441088b91046216c3b986210c8e09e464f93650b460c443a1441d8a161f1a0e7c08d247a13bc0e78a1304fe107418493630d2e4cb4b0e80e30fca35d46bb861b2c111076277923d1426023401580f127de41ec3ca895711b210743f084cf055a51ca277d23d08d20784509808d27de50ac2778ec48c6318c434b4959a81645324a8cc2706162d8a4a7c17b069925362f88958929335741aa8c44927730ec2f68c3290cf4e34433847a926f54042f78d54926b369453c8d628d074d846ef868289031dcc2408c54828b0234907401d803a051485443a9935a0ea44d7492b8f7626220aec07102b924862c091ef2695245e8968701233d242e43294ef1f4d08ce1198f02913b42cc2d1905722f120be2c090908aa745dc8ca855322151e268918b908eb33d3c88d8f368de3123484441fd8b1a07f227bd0ef21e61b1c8754337adf21e24749433388ae47d216bc33706660b5a24cd6c923d256aa0d3c19d0b2a0d0c12f86151bda069c13286f113ea13dc3ac8c41093245123e3d01922ba41d449887db0f860b140938a1722b108ce791824f1e9d071ea898d4f0f8e4d42090c121287d06ee41781a3037656a411981c68cc7038c33147918d9a1e42377cea70ddd12ee046889d0055122e24584ba920f14a41734901858a0ac4808422187b2088226cc2c709b123fe36b9483056a038236ac7770da923e62eb8aa7253d23c6432941d1f4d23be02480cc8e8f15242a587472be123ae15689c691cf3e9458c48bd92163e2a2b7c8bd114615ba462c1d103aa2bca460c58d2211114e22a848f08a5091e1239012916b4c4c5be471b8e363f9a453cf3d02aa406244fcf23210239d47f546d5aaa61b54492816d25651956260942482bb074c4bb865502b9226e28191c891131d9c28193e489d7423c8d484eb2329221e0ce861483d707940f5905a8cb33fac7b1902f0cb23ffa15bc5a5056d220661e94e72c9521de4278819a5ea47a240bc59725a9204e02e8ec8825b067409648099986112c12247c182ca0002382c0b1033d1b9679b913107c244b2356c08d002e2742344c52903324cd4ac2467b834223c4a8491ca851716340ab828b2c8519e6086946882730e4c09c46338c66554c31b86868af713ec9bf40f789f603da108cd6f18ca29b43b782110686421c8c58bd12f064cbc2bd84fb27b236dc03591c9010e20ec6cf457ba65e5c546bc42118af601ac8c5821117a115ee8c78d6f0ede55b46db8d6f2d26208c3db80f9270202c427d82e684230844ab68db684235c54342401b8022006c1088a108a8718843b893b88a3326144c08305126913beb9b830885c328fca5d8382846b08d473594a482270b8408944bd8b1a5962206c27129490ede25e840d076e067425e440d897a257c20684bd811e09fc77b891d0c290d166dc83111ad5070662984bd190a070463583450002321c28c850309dd14661a28001190e1da45b281cd12d612f4642830b18520c1461b81b9188e0d243cb8823112a146463c943318fe13142a141b986b206e2277d43318fd12f61a284bd16c90706629857b190a314c1a28b6509de0d0c000830b060a321c6148c370692070462344ef89de31fc28c8c79068a2d94262867a8af70d141888b6489df0d145b2894b190a12f61888c52868b4cbc1a243858d1213ba1a2cc7f068a314c9f68823112a023457a851918f20e147b48c84870b0e146298a8505fe30da1c2cc7f068a30a462993ed104622540468af50a3231e47b494b319090d166298345097a30a21a2c34506a6075c6238c870a560e1225ecc53068602344b589e7190a0c1c0eb8c37097a105409f837927ee012a28cc5190e2a2d9228ccc530a320c44642451998a60c2ca598c288a1f1acc94294d8897b075c1fec9cb02c50fee1a1961c8763300497e8b66867737a41d842ed87f622ea171c6c11d2d069e30a812b067504e6287970880c3023400b932f03ae04e40308d8b02ca011403f80911ad20b8c66b82ed07fa1234bbe86a1091654ec41d8d81293e279451784c7267a3efc6b98607034d0ff61768673265e0b8c66b8165027201ac0308d8b01620234593869f1b1a54d41b384fb0a2614a46c28d7318a21b7c2f980f923fe1c121b3c091008a023400b883b288e124a176c16502720114046801710764cbc1718cd7011a04e40308d8b2c52) (q (ReplayFast.packedGroup 6 0x284c2cb83cd00a252343018aa702424a544fa93df2472011c0cf82e70cee53ac55f94831d4214240708a0b05c90146028805f0577576c114ce031e820f547a641c5858a1fec541405180a20714107864d088e10f4301860b04fe005c2f28a2102ca2a9c2a48bd117622d645e78bcb0d560d54a41941b091a4e6c5e441c580a2017c13f832d04f60fc4510816506422f445688b71176234f45ac40518f8e017c13f80170c7a19343258051083e182c30181c5055a2afc5538e1e838b38ac791908f006e08a2028c05f07da014409581c51a5e017c3e3872300a204ac38f864b042e3fa47f687a50fba227c7198a31055a581c55f41c583ae07141b1405180be0fb438f864d04f61f1c10b830f00a23e5c0eb90ff02be3eea028c27b03fe01441568391140a2e52028c05f058645dc7e7908f1e9a014471582bb244d0b0e325864d00be09fc00b863d04520b0c71987d523b217142e08e4d0d8616748b7950108ee1b24928848485873c8c8408f77152a0aee21280b51be108a67158ab92101061e1e681719c1e1f1a02fc3210452017c13f820f0c96061c0b8828d1bda005c32693f72e0611dc0bf428dadbe53a20b8c05f030e05c4107822904fe589c1f986171c521044b818ab327ed061e02f820f1bda05c496183cb00ba085a0b8c05f04fe005c1dc81710c9614ea0b8c05f2b6e08a40b8859502ff0b74397417180be083c72b842904fe005c1dc86e71d0205fc19c83b3077608a40458a2304f60a340b8864d030e12d42588191092505c602f827f002e08a40bf806b041e0ecc0b88ec7134a0c540cf939909f624e435f832e851b4e7c9fb417f82e2017c1079627068e09ec114805f041e0c541d983b92c4e15b40bf832d051a2694161848d0a9e085a146ca2116a905fe1f9805e82e3017c1dc820f04fe005c23e95b702e2589c37394d882e30ce4289849280bf08a413f80170c96193413d81711d720a343058603154e017c10b84611d8a204c9358ed70882101437c849b1c3e05fca4f405f84fe005c1468603154e182c0b8864b1c525a1415d805f1d890aee0b8840e851b05c423081c5864237b20b8c22904fe26940e29509042e01740b8859506123e5c16e8b7c82e308a40e2821700ba54244d2827b04fe05c415d828d06131c54745428d848a0a3215dc64b04fe005c2eb926b1fb63a048b886da851b3e5ca7f41718452071410b828d04521934325827f002e38bc0b885e92b090a369ef95852155071613d822904fe005c2d98215038a529439d85970b2a4fbc16e968f0fbd0986762821684530c84130828d01160f9c107827f002e0dc472b82bb04522694a8483091e3a4aac1cd93c904f63b6c0c3439b832a124a184c261051a022c107827f0cda0a3410782bb045254244d2837104c202441f3831500d609fc184422985760a341078ded06e20984045809107ce0c541e6805d00d609fc00b863d079647a4b81926b036e070c52f8aad05e20c24a1d86c310f242b492985870b8a229445588ad23be20c43ee81fb1d360ab41b08317071e08a2184c3091f820cba178c90d1c2a4efa15dc21504c10a36130821504c20174bae839b04fe005c13d82bb051a0bc42cb93df08420ce402381bb0b790e6e13f80170bfe3412178c2bb051a54244d2864d04c201ac13f82f125ae1c5424984fb065f2c6c18494ff19ea1adc8e442f185760a34326826100ba09fc00b86090c06405c75f81bd036a4df404942bb8c9a098402e8ec91d8a52642e98717250e3b5c6f68923088210142a486f9065e5674178426184f60aec10b8eb904c24fe215dd6270576071410b42c39442520c5fe83ef0aea301215dd62707e6085c10786190b66019c96195e523d252943268ae702410a3610b8321051a37b42b5827f0576112c40b82e706710aee2588321051a0f041de8ded04fe061c38a8e8b29d64c842768c6e851b542425884b31d6a09fc10b975d0c9a199c4ae817105760a34a16852f16f90a360d18fe084c35b2431784b11a0a09ec0e28187294a56ac1978c2b24e9083e20f860b07260a34161839b077219342d59287062a0e7c1a1820f055a192c2f291c504fe1aac36e8683064609849b984fb0ce6126a1cfc60b079a0e4c146820f05860e6c32685ab07724a1c18a82ad083e47143418aa106460d54a76439b87260fa2161c64d0c96180c304827f002e15f448d828d041e198416d428d872609ec326864b0c06182413f80170122085c1f694630b6633f2107c6030c1209fc00b85b50c9a192c3058e1f072609ec107828d05860e6c7448cc70cf629321cdc60b0c060e4c325864d04fe005c2da8e1f10ea0a32161c27f002e0d841978e8910e90a3610786030c1209fc00b85b51169083e301860904fe005c2da864d0c96182c70f839304f60f3420f821507da518c0e285b31b5e436457389050a0e0d3416194ec838b16cc325864d04f60712090c12103d70b6c47f41218022001c0ce8d08800f00441c9827b0c9619343308011076e005c2cb848d07360c8421081210c2e257400380af87e2128410b40078642165c00886170b92123431e890f07ce08542d683cd03d602bc003905b2112201484040078aa649fc36690b50b0e001c01f828d2012196c81440afa18242ec81e8fc51ff100460b087251c5202bc326864b0cc209fc00b848f27be165c4fa80110c06) (ReplayFast.packedGroup 6 0x11c26b932b0da6015c3ab829327fe4cdc949823b0ac604741d0415f97622b445e68bc525f2173a0a5c25d014e008402f8013040e09e410b84d702be0a4c0d381b3029649720d9c75727fe06fc28a41a7a66e4a4c91e827d2a39057e10382f5029706f428a40a780be008401780f7002609e410394eb042d004e103890d027e31240ef87570296004c05394dc8297081c4868b8f042d03de02f82070722312495b87570d720aa43a68ce4805f008401780f700be04ae71d839081ef017ca5382070a7e00a413c804b0c1e2f1ca80800101d63ff407b96ad12a6544449b93171ac503de1ac8a3881d70d0c51c8fd68097017c103813f121a4a8c7f080e5171d00be29f8a7300be2abc64b8ca5061a3234017961d0e2a057a017c08d15fa04fc1a192a31fc2279403580f68053017c07580290256052c017827b02be325c0e9813f1286224c8db87b500d603f4067804a82bf3284652402f829600bc13d8ca2829704ac0178a7300be00a409f80eb04fe03540a581d102be01ac04391bf0f6a20843cb834303ae10547cb85291559057e01491b700bd052e5398d6d1aca35a426181d30a8e224c3da80fd00d64a8a095c02f01d609fc02f8b2316622cd4596830d160a2bb4b0e8a0906aa2c7c50a8b36805f55b4014d32f01d600bc6b28d6d1762132c13f8b230052547413d8aaf02964da2017c0292a3a09ec55780eb04fe4d9c9978a7326d22f1c0af847480534f5ca80800704f62abc0178029016203ac9b48bc707f628fa017c25d01d635946b68bb1099600a40588391000e017cb3f95011f22561c3844029872203ac003827f00be00a46b68b23176235940e584cb026e4f5c53993691ab2358c13d862f155e59fcacb95011ade237cac38d671a92350c7eb802e80530e44003827f00be4d9c095827b0f025b645578d331d1a193ca6480d50c52540431587b10f6e23c492780290686235c9ac81ff0ede0bdc1498d52825709fc9b380eb14e64da45e3847504f62aba075c00704fe017ca5380eb07222abc887812b26ce03540d3862f2db229ccacb95012b523f5c45e41a791b2017a0afc0b52a0104ae02f88d904fe2c8c6b6805f294e03ac55780072db24da47d9812b2a3a052e5068c4a825703ac003862f00be0e4490582952a12083431e8a67280e3b3a075c05f01cf54240a581d72cf5017e095805b9a62017c697805b1a5e4cbc540805f011a005c07380eb0095039e9978a81019e039a075d0a5272e30c4050c3550ae9017e02f8c9701d604ac02f8c971ada346c3548d2f011a2a6400b806103ae02840e9815f019e06b406b89eb1ac63594ae28728825734bc4c8835f0a561052075c27b1ad50286697808d153234c4050939701ce241a050c1d3034d017e697808d1532097406a805f00c2028407581d31a6204ac9cb81a7911202d4625412b9a5e075c0af808d002e145c7d780cb214a060414140eb9ace34bc0468a9901aa01840508d310dbe039c1738f97068630c42708529272d039e697808d1532074c00b80b111124e5c065883a8143017c6b587131321017e12e8d2f0c7a2e5a02dd32f1f2e0b9c2bd8a8080a3005c5e394eb02921922003c00700be18bc23580eb01ce06dc0df827f002e5e240288445139d0146003805f2f1218bc9ee846b036e06fc3098844800f017c13f801700a20b0c0508595000e1b0c09588ed154e23e430185d500b60fa418a832d091e12342788215034e4c247bb41a7834e40bc7e791852342465416282ae834f50ec85a928d1df2385c162831b016a3d8a02dc007025609fc00b88ed0142165447c805f05861b0c4d28aa70c061754028948d00b6452c3af87c70c7a069c8479081215a2ae20d3c7c721ea0af42e2405b8ebe1f1c62d8c5918ba45bc92990ad074e4a32003c32101421654028805f04fe005c0ea820f07d20c547148e571bda3a04023848f000e1b9c33b805b033e50240588e69055656dcbc68ac5268a06cc10881a706460d5455041a7a1d6422c8cc823f034d084657c8d5d0d061adc6ac41d585860144035827f05ca0c3c53981d51b4e36dc59b821126650c3e32692d683ab0144161806b05ca09fc0ea8b3118be35a41b18da083ab005c2f2830f15da2c8c1aa831103aa506c9c0961d15a22cbc27d871116590c3e3b1830f06220cbc62d8bc51136075c1fe8d94865f0d8c999950103ae1e2a187cd632666130c1e187151f650b9613f8c631b4a2cd41b88dbc81430b0ca4186d7064202841cd8dbc81430c8417287cd0dae520c161805100d6017c13f8017041e0fa418a8e6929d2395c6f68597065a028427c821504f656dc1879345065e361c67a430f8dae520c1a38487233616a48cf908b23260b1c33f42e58dae520c161805f04fe0c3c1f4875f18c62cd41cd8dbd0c16367405a82e4873709fc36b82c329062cd46d28c6300a201ac1b8cd6d06c7074448c930f23a50c3e36b948305860144035827f04f60c3c196860b041e35b46318dbd166a3294413930f12310c3e02f82c306c61b5ca41827b00a209fc20f90ab01220c541878321268a0d1a1b1cfcb233645d48cf908b00761d021a3c68306461efc5508ca9275d0c3e10785970dae017c1908e811bda395c210827f002e014410a847f008e193432586c11f1e53d42448121033e14bc91f42e59f7a3f3c7bb87411fa50b0e13f801700be))) (q (ReplayFast.packedGroup 6 0x2a610a80a881eb08ec07a87c70082001c142838f1056476400382850c7a083c00382850c7a3c8cb69908a81eb423407a848d211a0a5413f836d210a109c2e580f50b3208ec00382850c7a422417285f50df6295417b88a51c9a5ca42e29081207a1b0c33b908b13ea50dc13d89752b6e41c217bc4df23c6217ca4b8e712096416c176c2d323e90b9645788b110be476451b8e1281eb08ec14a8007050a09fc31e909301ea1f1c1b682e5210903d68498041157e03d2172c6ff0b96109c2fa88b123b2375c2e2423b84763c8c15ec3e1211508ee0e783cd047609fc022805d01260af4161c195091e05fa15ec27f06da42140228295002e4234213883b02a10abe35b9332852b001c8488007233a161c31e82af1e9e0a54b6942af800e46742c3863d042a430c36685a50b7e0a5645687dd050509f60038e8d1d6a0594510821116cd077e02a8a21034e00c40ef88ab0f861e8c03b8125801604920efc0070c7a17140ef82118d9a422a0efc285034e077c05a91f083bf1e8477582c52b5d06ee2cc867680770e1c02a821727de00ec0d9c3f303bd00ee00381a710ae469c01d827b0c7a06ec44e8f8b03662ac20efc0072d925bec01441bb8b26001c31e92f710ae1f548d3889722f103f666487c681535d7c81e4055800e3a3413d827f002e18f40d380a9079a077c3e38047042a01547c590b3042217840f385a5050a03f402e833904fa16fc3648dc7091a16640dd86ba84fb09fc19c827b000e3e2c2f081a71f4e229445691d923c61f74141824f236642140a8837b0b960ffc86387d108b63f6c762832b0282122c82a40fd800e42cc14280fd04f90a162c3882e84fb1694003863d0b7e22b43ee827d0507424474d903084fb069c127823ba1020f5484540fd800e42cc0d386cd037d015605481df079a001c74687c704fe011c02a932b1dc101560038e8d0152077c10a8eb504f608ec02a8781256a53fa02ac06b079a001c746827d000e3a3413f80550a0a03f461a9347228903f60e9955911261ed49b580fd0c5e559a02acc5515ee320402a8c1284fb3ad44a3423b879a09fc3e38047000e3a3403583a300ba0ce4bae8ee10c9e5be43b08781151a30d413e81d3099a08eca7e427d98aa304c02a87152ae908ee36683e3108255620efc0a9000e077c85983db2116001c82941df8152077c00381a7007a09ec31e823b2122389c82585e11d7508ee054878f03bf001c1c381a708625a7c0eac3db233902a6003863d034e07540ef80a9070e58dcb9a969f1cf61f548ec9729042a2ad210dd1d929061712054c1d503be086c1fa87c7008e001c746806b04f609fc00b8eb500520f9c04886e91b26271ca7f826d13d20eac054922b0539086e003863d034e26f48d9803b1ce61f548ec85c50d9a5cca0efc1d504f6001c0d38f8b2166178410a82110b4a086c8d941d5800e3a3413d863d034e077c0ea90b30bc2085410881e70b4a323c3e3815104364244842858106f6172cb9488a50f9e194411d96f9072600a211dc74908521b641ca80288437001c31e8587049e0a148184211aa7a40f20eac0070c7a075484791a723b6172c2f0918483ab08442c3803b1ce61f5c3ea88b323b25ca42e085590bf20752108d0910b02084445891d9041f5ca41074211a122486c2f0908483bf001c31e81a71f16084401d908f03be412a108c211209643c487785871ce634648ed421183be423c99d91a683bf077c84890e70b4a083e10a903c83bf161c97b87d70faa22cc8ec92152e52075610a90c2837f41448ce41b38bc2490a0d3c1b3034e3f2c7bb8f0307ba57747b141b39f963f3c0d982151f0506ce0d383870ebe20da0d3cfcb1ec605647b181a71fa63ddc54187db0f8638e409341a79eee3d8c0d38f77058a3d8a0d3c1b3034e3ec20d9c1b302b23f2a0d9d4690b0e3f3a0d3c111091a3f220c2c0070c2904ae095851702fa069c9c894d908fa06d43a7818526fa28b4a0841a7834e145c7d7932f0dae2f1a0d3c5170816069c24684592b0a001ca3241a78a2e3ebc9978bc70d261a64a1c83612b0904ae28b84050c4e127208ec17d0dc63a940da937c81d7017c0958021802600a45cb802100024642010c14b00265404557802100be23a407595871a8503ae0a5801301d62abc474805f0622561c5d340eb955e052c3118d6d179e07340008fd523210086009805f0e9e1b743a88021155e5404075910f05261bb42ed82f905ee46440e181ff029617bc08e8d6d179e07341aa955e829700a4aec411d8ec617bc08e83550ff20694aaf411d9aca1a9c06d846b1ac503ae557836b2a021b74014805f014e012c07583450622188c3b58d43043623a48c886eb1ace4d5440a88110ffa0f444fe86a703fe54246b240eb9ada36e465293f51aa5029e5d88bcd27ea2e9a025c0011fad00860098029172d004e02f8207042e017c103890d04ba00bc010804b171e004c9b4404b84f20974010804b29d5004e08e90f900be081c08e8a3904ba029c010801304f2529c01491912a02052c0758bcf17622b445e68ba725f207447ee86e10d924dca0a5c029068a18948c8805f1472540407585ef202605540a589350c72435499c823b266e4a4c2b58f390b620f220a5c14b0b9e4d9a0a5c6211ada35946a186450d4e0bb208ec05f040e09740538021002609e40a582172a2a) (q (ReplayFast.packedGroup 6 0x5ca41e6975d14250196003864f0c5a186c8f680310f8e18f4031800b1cf61f548ec87e9052a1f5c459858b00d602c4142827f08ba21743dc80f915c659c42cd972880c700c4014800b052a001c43287c7032a3034494842d13aa20cc3ee8930806300c4014800b052a001c142806304863ffc032955d091a43a2032c00710ca0a5400582431ffe166415c90cf066e19da031c06300621664247827f06da00a40058295000e0a1431e803303f21f5c3ea88b323b21234032841f11de511caa2809f079a5c0cb94854f2172109c85f4065a436081487240638062123c01480630112001c7468eb500c90226003827f002e1bda032c21504fe0db424780072cfe06242cc8677068212341b081750d1e0d9c327915106722d32031c007050a002c03181f70faa47643eb88b30062123c4fa82952cfe18f41778f33091a535c10a80650e064c2c5374065a33242fc366954e80c700c40058063057e0bba031c5990016001c7468eb50cee28c2018c02900160a54003828504fe18f4018806300ca0db40448243157e036c0fb408980160a5400382850c7a43cc87285cb0112219417796d1059a393c45b408980160a5431e81950151019603180310052002c14a80070c7a1f1c021806510ca090c0ca808880cb1f1c0058295000e09fca27841f0846181c0324063806200a400582950c7a018c01980f30f8e0a1c04440f38066001c0058295050a09fc31e836d0152090c0fc80db84361f52054cfff21e643b487285cb084e155a044d0f321da10b437f838a80c700a40038063032a2192031c195006200a40058a7700c603f2032c7c72b9a263c8c44063852a002c0198a7703fa1f548ec87d323be001c142827f0c7a0db422488ef04ca49fc72685c10b8a248404a809f032215642ce85a109ee32cc3ac87010ec6245c37e82272e0640cc8bd815701b60f1c0328b5c806300a4003967f04fe00c4024836d00c6022427d8449032a3b0ca04886514ee070c28982dd2e063062044c03300160a5400382850c7a02240549519231246947a89083084e28f2054c2d115061f5c45980f30dfe17f4054855d048617d421390e481e751647a540a985a214cc2ae85fc811300cc0058295000e18f48198c0d204e40b42e5853280c700a4018827f06da002c14a8007050a18f410a8abf00c60654054808920663fe42d284d88113002c14a8007050a18f401f808921e646248d284270a71022601f814d0112169485f40a9981a31340a6892880c7001cb3f886505ba0bbc3968c2d28120d3a018cabf14260f3414a806321b61734018406380161f1c021829504fe005c31e80452eba017410a8e8b1c66053c3ed87c31446018c90c802d083e043429c81231ffd018e0eb809f2dbe381c130403180161f1c02182950c7a45841b484ef22920654b254029800e3a3413f8029283a413446d96f900c603cc10a803127de5074a3580a3002e23bc07a80a92a42372c070403181e600c40148007042a018c82696f91d1a507446d85730ac6172400582950c7a1a8c1568e37049a3bc437240f38052001c051904d2df251ac746941d11b615cc2b185c90bc2002c14a863d015203cc351821724323bc4294841f089e38dc12682ee81e700a4a35941d000e3a3446d904d2df202a4a90948880c700a400380a328d63a34a0e904d2df2236c2b185c90bc2002c14a863d00c602a40a89219083e03cc71b824d05de0cac1ac83af11fd05460058295000e0a1413f863d0066590c93f87d30fb61f5485c8ff91e56217c41891d9136a17043e3855b11de112420f90bf0aae384c862848d217502a615683af2ad229da031c029000e51ac746941d209a5be446d8563001659fc13f8017042a00c405480f500160a5400382850c7a00cc03196430faa47647268f41075a408207ac06705365292079c00b0f8e38ac031c2ad00c502a6a0e85630ad651ac05188ef04ca1f1c1098e2b2b0e018e55f9493146100c6014800701460854a35941d209a5be42b585e100160a5413f841f11de09941ce81910316084c0ca833d00c64704430824d295d00a60058295000e0a1431e81a700aa093c97b87d70faa22cc8ec8df9005217042ac85f90bc2409c0ef8f4480531784005863d000e0a1414a81a7049e4bdc3eb88b31bf201545779180801700a402a8f23057a3fac01480551e46077c0548feb0f8e00a40d380551e4600c414a8007050a18f40a88155253a40f407985c121ce22ac82587c30f4626a403b84550016048c2478a8681e700a402a8f230c7a069c0188007050a03d47f58155253a40f41a1827b04fe168c2cf908100ce2aac84581650d9a2efc5bc8adf27ae03cc17e8bfc815300a402a8f23034e001c142863d2e6a0f7c46680a9105503d601480551e460af401481a71fd6001c7d380551e4600c414a82850c7a077c0aa83511a7e4a748259085135240f2054d1d904221712014cfeb01ea00a416187c6805300a407a823b0c7a01040d9841f015106ce1c3804504760a54003827f0c7a181c0ca94ef2a5641244858754805306cc01487c6836703d4003827f00920654224890b04f900a6791863d047600cc003828502aa4a7481e80f52cfe0e1c0d9841f2a56065405292cf1352064483494090ef21df45aa802904f643fca3141b3870e3c8c31e823b0066001c1428155253a40f455c81b32101) (ReplayFast.packedGroup 6 0x60cb3681590cb1048e07a827f038202bc08282790a52431a07ac27f011a221413f81c1015e0414179808f042a09e407a808d1f16048c7bf8359065641b45cf412384fe0704057810505e60d0c04782791f16178407140fd84fe023407a80fd1d622fea07ec27f038202345de80af011e2f3408282f3068603d4bbb961d27da1304411928717da0c7cad140af815e0edc07e40af84fe070413c812305e621944788101014651aca9f80fd07e60fc40578049042e529403388fb14a5048e09180fd81fa03d410b86d7144209fc13c808d179a4fbc114848d27f1048e1a180f51d6209fc13c808d07e2085c943907b294a399c5108bbd17f6300c2ba89f3005503f607e827f038203d475890772116452c87583b701b608fc9f7951081fb09fc0e0827901e2060c07e8101014654fc10b908b1e9246748cd8cef049a45d48968235258503f613f81c1030606fc0d340fba0ba3d3a07ac0fb01ea09fc0e0808d106a1e6409180fd029605347c581ef02a25234042807d14c9054613c8f8b0bc207bc0d382ad01e2585cab88203265a546c1278238829b04148fc8049235e58ac06086c51ed61d5c35e9685057503f6091808d04fe1e6441a80fb038209e4ae181ed01fa053408080490d150536047827f0382570c13c80fb011a20d43cc820d01fa00cc0f682ad01ea03c40d382331f1642ccb0b85e1050a2af4ab88203029a0b4c11e951b049e42020a6c27f038209e407d8f8b011a20d404796172a42076449f4123811a09fc3cc80fb0382584c0a58123042a4fba091c2792a12085c0828a131f1617843ca40fd85e62194083810128d6255416a40fb876e03d413f81c1011a20d43cc814b182e03f417980fb2b3e56644ab8121265a07c41698297057604660c183b7291a040c084808500fa4d1408c849481f709fc1db81c101ea02343cc814b106a305c07e81a7030613d407d8a13042a021403e85711bd64cb44868ece81fb036c0828101042e184c5a240f58ac203d41db81830b2e03ec08282170b2e060c1db856904fe070404687990296083429e8cc281f709fc0e0808d034e1e640a58a1309ea5cdca4c40f58ac609fc0e0827901ea23c411b808d06b220d207ac27f038202347c580f52a7220d207ac27f038209e42b188f104fe04142b0808d042e052c41a8799041a03d42cc9719092103d613f81c11bca04140468c4d0d92288460040f380420e4206dc3b727bd02a625b83ae8113164c1bf4065a6660a72031c2dd05b60d6416c40559652362c1578d7c807741847cf824f222900c619a893e80533dc41ed8f8880333dc47c48f91106e0ea2005c0190016001c85980310052006400580071d1a469c6f2908f209a0934b7c9131042e028c0228a1104f63bc45be40318032002c003803b0032002c00390b3029e00a400c800b04fe001c8d38de5211e163481782c5042e028c00b804509aa19e40164029803200c401480190016001c01dd1a7211e093489840318016001c85940298032002c003821504f6469c6f2908f1e9a51ac2c6832b205e442c0aa810f1575006613d8018804f10fc3e34019800e002c8d38019006200a4005908f000e469c31e80271c6d00c6003800b234e2894003800b234e09fc219842d1f9e0db43e340198016423c00c8027858a40ba00cc0270016423c00391a70b1a59fc13f863d12da1f5c459803b230a178487785cd040a17dc018913100322bac1a4940915d100660058027000e469c847896d0fa6477c2c687d7116600ec8c285e121de18f410285cd0bee00c489880190ece074c2a288930f6a01541a48e492992089202ac019004e001c00591a7211e25b42c687d7116600ec8c285e121de18f410285cd0bee1d9c8d08c0901aa5e84247969e8063002c8d08007032a123cbb140278016423c00391a70b1a3a3400c863d2352009c163896d0fae22cc01d91850bc243bc2e696d12702520c62a40298b9617343239184803300a43bc86fb0016001c13f863d04f6469c847864f23da006428e8c5115e623146088c711902015418683f5137a17ea014c27b005255b413f80072db2002c84791a70b1a00c414e89c71b260ab44b687d7116600ec374826d00ab0eac7c696708077001c00591a70c7a0fd44de921a8063001c99f402984fe005c0038c51182200a48a28f2712a100a6641827f15e63144003967f005201540b240298ed202c49ad83431292378ca04400b84f6002c01881a7000e0a140148f8b25ee1f548ec80550c7a00ec78896d3205500ee01881a7052a018c2198007050a00a47c5800b00764bdc3e3805500ca3d2c2448f47091e3d2407d8f5080cb018c03283e10062018c005803b000e1f1c02a934d144212242478a4680cb00c40ef4063801600c40d38007050a00a47c592f70faa47643eb88b300aa0a5431e91db242a156479785c107c243aa018c06500c600c43e3800b1cf61f6c41893ef283d019603180310f8e002c13f80650e920224a1a828c811301943bc87810ec202c4031806b00621f1c31e800b1cf61f548ec82950fae22cc2c5827f011202a46088c1515c62e1c59d40a980160a54003828504fe18f4b399671040a5ca420f83cd142609941848ec48113303c5788c7118ea03545c397a080cb018c03580310f8e18f40058e7b0faa4764003828504fe193c8f6861b00ca303c6278af104ea))))) (q (q (q (ReplayFast.packedGroup 6 0x188c042881b1042493c45c92e904c6099c06c80b7002a00cc05780f1181a03ec6f28073050a1e6c3ce91e30faa0a0c49885f127a64212042c0af0c46036c0248031002a58ac10b80b9249e22ec04240b9815e188c083810103fe0054019808d01e24ba413381a501b202e443280fb1bca27f41a18073050a4c643ce8bb5174a1f544ab95df0eb60a0ca9185f1018200aa05cc0af002a02345ab8b5d2632255caef8343081a019c0e48478810b02bc0468085016f2d5cb0a8099811a000406484ba810b02bc04694bf010a5d2c064802a810b00045e04031802a085c0ff8279015e08640c189a90062188c13187ff249e216c45d80850092040408380a3283a51ac2b5817b1595021600a8033034e01f4042808f81e23fac81880bb204d02160578623010a42448d386452c2a0b142524085834e03c4042908f210a46cc04c80b90f4e1ea48f1879d07fe26749b2408581e20b142c6824f20f2002405b407d802a03c47888f231e9e3d1416288f28063005410b89a9030609e40468b4f16de00c4b0b8941034e0bcc85982331db60d0c0c180af011a01f41f085bb2c3a2de45ba877f03c2149448f8e0a80fb0a140468b4f002a00cc07880790f3e1e743d587d500fa0a0c1278fea80fb03c48f890852366026405c4031802a085c13c808d0092040408380a3283a51ac2b58acb037a00c4198890f05aa2daa01ec01504fe036cacc9100805303c48f8804a802b00f436b8029020a01f407e80290b2a01ac0258105002a00f4047827f14265dac04284510baa118c1a540858052023c13f852b2b1204ca014c06b0096041400a803d011e038c229802908b2284cbb58463028e005408280e3007a042434c86888053005408280e308a600f4014807d010a10ec2e840e38dae00f2014c08d03de169c7c58518802b005401e808f00d6012c0148a12802b041400a827f007a023cbb59015005203d404680f104f2069c08182f301c6178408c802b18d2133cb3641198f8e5d8c21881d481c7005408282f304fe00f4047976b202a00a410a808d0f2a48f4a849382802b09fc01e808f2ed640540828015011e00f4014834301c609e42f09763042a2ad42d29283007a1b0c8e7943b00324a3404ac3db0f8d00a6a4685990dad00561a1803d011e5dac00a80e32782023c07a803d012a046413c82152cea00a204ac08d06e900a601e8015011e00a404a411981ea488a081c06b009503d6758803c812b023413f8c591b3600ac6cf8d61193e0c143ae96891aa234aa01ed32f0e6e0254047806b011a09fc0788103020a03d408c807d04f25cdc01e8bc72882284c2f083c92cda5a1c8e74119820a069c04a87c7015e01ac0468279007a33d4a7f8b930906188c0e781450482060c875894521dd03d6047810502120254035808d04fe03d413c803d0f06284ca7394ff2d0e0bcc47e8f8a81eb023c04a806b265a284c02540958e6e040c08c814b265e03d4082808f011a03c405781a7021208549589509178e466c845919d037e16eca0b89a30a9a02544dd411980fa052c0828047011e09fc0c192390b2e4a5483f8ef7198a198c9968121023204240cf8ea72c0e0a4c51d414ba65e03d40828047011e023413f94ff10fe1e6467a807d021209e451184830c4605140c192390dde04820a2c2f3068609fc0d3808f011a42cc0df85bb099e3ecc1d894c725f503f6023808f02424a5495d8eb6809700f402580470212041403e8a270096023c01e8215020a042404680fd028a52cc5ca4145811e41b435a86d90eee1b5c2cc82d30d12523207ec04b01eb023c04680f2809700f402583b701b6060c0468ea9014f28845ac404b84f23d347a782171e46160478882c51d361f643ea880d23b228847a486cd0b860c4c7a082df294900f6025803d011a029c1f9920e814f012c01e808d04f2029ca318b94814f012c01e80af011a09fc053841f0be222147a740a7809600f415680fd0f8d00f607a808f020a069c3e3821504f200f40468b951a5e0ab405386c31c56048e81e82b7211d03d6047810505e60512025c0f50096052c12f808f020a069c3e380af011a09e410a808500fa243451c802d05e61c7c61f809518960534218812306920004632414d8f5e1f1a0a5c7c7011e04140d3803d055a052c20f8e2b042a40f484782b70d8600820a5c7c7011e04140d3803d055a023413c8215014e38ac6b0802b207a423c18882b6814f0d0c057808d04fe10c42178123029a052c0e68b7106b20d7c0538ba70dc22f420a5c14b192d05361a1814d192e0d941af8ca6829b0d0caaf814b86b20d7c6a188e91add048e5ac8c0b1d56312a025cf230f8e03d431f8123055a03f479b80af011a09fc20f85f11e9e0edc0c18615118e012a091c0af04fe048c20f85f11e9e0edc30a8e4b0d6a0082091c2ad01fb38ac79140f58f8e03d407e83f3011a180404681230722169c04683910d6a4cac0c1853d1d51048e0578f4f0be23c8c71582c51e2103f604781050ebe03d43e3808d04fe085407e903d211e0e4436182b7083e1cc494140fd811e09e408281a706861f1c057808d10ae03f455f8b81199a3aac64640fd810a023c10a8105011a09fc30083910b4e41b450c869323ea33147ad8f8a81eb023407a808f020a0bcc30040f59e463cdc3e382bf1c1d02be07880af020a03f407a841f0246) (ReplayFast.packedGroup 6 0x8548e2850b211e36b481e4003800e09f4b43907f025a000c2ca948705a60734ac4803d08ca0a1a01ec12d00060b4c00887c72956001c13e96870e3e51942e48343024e107c2f2859b007a0e3441491e3296636f40718db51b4a318c66d84ff09c610049e74003824e015c0918003000e240c15c4123800e1b5c3938293042a06ca02bc00704fa5a1c36b8727025a049ca73800300ae236414982d1178e09cc0c58263266e452a02bc2cd00ae068c13f82150245000e0018447092d0b460d1813f1fc10b36003827d12060b2410a86110b2e048a13ec12d024e183429386050e4a0004a41827d06b60b6c22f9491000509f609681270e4a520c293827d157e0382096c12d024e0b342938414825b04b41078127059a25c410a82cd024e112cb74819d024504b6107800702ae049c1668527033e04b496842cd82fe049c5a480070b2a184494f82c982ae08542a042c38702076215ec5bb2c5d0ae610a8287a1aa055a091c127083e284c3e38abf295638ac029812283e30facb5541e7842e0716003823a824f061408f9629023e2afc36b9488823f001c44340638a52018a088c0070c2256247d040c583e20a1c1858301018901063398abf008234b4a4180e1032a0b72020c6732906010401f8abf27be3d9c36b80e105ba1f6c3e18263029e049a020cabf2906002c8469093211e009c02093df21221bfc33e88cb23b2085481e899f0592416c08f86d7211603841ea82dd210209d4b74809f1cde055a020d08f0f8e01040e7816a804f520c001cabf0006071484690932112423c2c1938d06fa194c08888c9119e232c43387c31062476426e84df134242140d38df52122085481e81e70b4a16fc3e785e70b9215e4013923a838b000c2758003007e2afc45f87db0f8607148cb9461233d07162c881c502b2464a001cabf206640b481790291fd6160c9c688c911a2217c3ee88bf1c4a000ca1d87c708f6099c34042af98aa3204644857518d90a761da8b4c80cf1884ad040178e4614c438d4015802e0054033404b802a012a02ac01500a9047600b811c8537005478d40f7802e03da028c01500a1057e00a815e852f005c4954295802a3562146c01512150a1e00a88388507005cab941c7802e071a140c0170c6509fe00a951484fb005c36a41b9802e06e20d8c017036109ee00b868c84f3005c41d416d802e05b213ac0150e7109ce00a846684db00544014267802a0db2132c0170535098e00a84d680d3005403440c7802a031a130c0170731097e00a8378849700547c04245802e0dda120c0171a2508fe00b8cae847b005c1c2423b802a092a11cc0152b1908de00a8338846b0054ac74233802a55ba114c0150d55089e00a8f9a844b0054428421b802a09ca109c0170aa9084600a94f0841f0054a16420d802e45c2102c0151b25080e00b90a483fb005413241f7802e39120f8c01515fd07be00b89ea83db005c54e41e1802e24220a9c01702a5077e00a94ee83b3005c34341d5802e28ba0e6c0172dfd072600b8a22837f005473441b3802a5ab20d2c0151635064600b89ec83170054a754189802e3a920c1c0171395060600b89c882eb005c4e0416f802e26fa0a4c0170291033600a80cc82af00541404151802a2b720a6c0151601052e00a8b14828f00545814145802a2c12099c015161504ae00a8b0e823300545644093802a024a016c0170059042e00a8ae4821300545634107802a2b32082c0170af9040e00a8afa8203005456a40fd802a2b8207ac015166d03ce00a8ad081e3005458440eb802a2c42071c0151669037e00a8b0681b7005456d40d9802a2b5a064c01515bd031600a8b168183005456740bb802a2ca205cc015161902de00a8ad8802f005400b40af92020c7204cd0231fc60f3c1ed9024811f2efc6be83a51b0502361778c3c80fb002c01e4073819e06b472f406783ae272c294932513a2249c39c403d807a0c7c075404ba7ce0d740348732807b4cbc6d9803d1b6236ec27f8d6b18c20d549c0403da65e35ac01e804b1b760d540e0404b807a0d0c28886eb111636e41888a5b179900f66d9961d007a36ec986831f0afd00f601e8db30aea06046cd403d807a36cc0e987750f2e208c3db961d1b46509c058804b1b7615d40958d9a809700f46d981d30eea1e5c41187b71b46474c035942701624e0427d961d02de4c3418f8bc6807b0054599403382f61452018c3e1233900a624783e12699005601880290f8e03c438f8033002a085cb158029079a284c2d9806707924114b6440338096382403c4031802a2882014c015144209e40468031005200cc5a78245007a3e2a019c0290062005410b81ff006601cc2f2807d007a091203ec0af0c4600540468b570ee658543fc88c3019e069444a810b2abe2d8c062926c80e7069c057808d01e23e2c03e808f16ae1dcc0399091234e1fe4162858701b241e2039c015011a0004983910109760d0c27d852327022d8a019c27f005200c400a821703fe02341fa959f2ce23e2c9308b5c805300c400a821704f2023406d8101020e00a401980df083202641f895292e0241ec079402981b600540468b4f16de303407d8de500e64244014808587c241da039c0db011a2d3c4328343002a03ec05785f10bde00ac5bd937516ea58741f0839316e100ce06d8031002a085c0ff80af011a)) (q (ReplayFast.packedGroup 6 0x1bec53581750a062904030888f00de336c4a6861f0fe63be41a1834d18ae095a01cc0732866051c6668b7f00e2002c66c831f19ba1d944ec8cd7099e549c0ae937103e22244058803901a60354068886f19163944077850f0a26334ca6981e3195a055e1038a18815b33440058cd9028e03840568ccd0b76055c0398b7f16fa01c4a538cd32d6a134caa5883f07c9055e070800b19b2051c64585c703b902b60058cd100e62df40ab863901da081c9ff91e9036602b490291e7100107de005815683bb2dfc039d32f00e506fe237847d2846334a030cccf19b2079c0fb818519aa337428086df0bda1d940a38c1b016a01846458639041a32f41a681dd08e23eac38588e511c608640df83870f6e1fd445c92d1202603e412d864320160eb2106c1e7199e335466c8cdd1836018464581f7030a4b041068e8480c3051c05a86df09ca265403081cb16fd083686a823b054606fc6ab41f799aa337428085ed0eca051c1a193c724e22394471861d0c461edc42987f51172190c60d8361016a46f412d8259062e03e41fc8035117e49a411541e7999e051c66c8cd519a20fdc42a88bb03ce4e4c66e41e7828e335466c8ccf19a20fdc42a888d296a4e2466b407380e656dc666407399ae079c12a807283cf0f340eb977d143d01ce0398cd703ee08940a3854711261ed407c80b1120d01ce005814703ce035c66880d5191618e40678ccf044a335c66c846b07465dbc070831f00e5079e6678cd7028e002c66c8a5903e2140c26681e680e733740ba8c1a80cf000429580670e2a334a033cccd19ae051c18f80e1099a3364aac889311720894b04861b0e7e019c668889110de01cc058874280e7336466b814700e6038a101c4c30d4e12b40d680e283ef1db43b381e781c2078618f8cdc804b1a4c01241cd84720a6a0e2c021228d06c62c7964e833b18f424041758ece226a0b6c0cb04f1058606397408293031c52e412d818e5b32091c2d300ad012e063804a800f001cb434011855a0042090c00700064e24937411b8006112c09140ef844a09b2054c2ad0de90276994800280c718e431b859a80b7080c560401d862a000e077805700b6049c003800306b205ec887950d0b2e16540314003800e055c0938529024e016c077811b0006001c00e95890c2217541c9965508a21bcc9688216803b165402d8597024e027402b4003824e03bc054826f04e2015c02d801d0006165404ed4a700c5000e00180ef00ae0ab402d8127083e001c30885d5168a11443e380cb018605247158e771e46423c7f5809d29d90076003907f11ee04848f481c529220074155411b800e4a7c2cb863a81df015c02d8127000e1814306820d140203bc3a2875102ea1c5c3c98aa90bbe0a6a077c11b000e1c8402b81270c0a016c306820d02ae03bc16e411b824e181402d860d000e07dc12580a9024e001c0ab860d0836049c1c9805726ae016a077c7190e1e24bc13d405b80b6015a071c4bf0a19016e00381572966031c003878300b6038c83f96870b2a3a0c20d929f1d2e1b04103890d27fe03bc8f3958080b7031c003878301523ae483f968704761b0474b85971426016a071c0e3000e031cb43907f0f06046ca50823b0b2e0b8a08dc007018e5a1c83f8783024e046c096890d0d823a5c2cb8062825b479c10b411b81c6001c063968720fe1fac2cb8e1081c7001c063968720fe1e0c09380ed0c724ff43f2840901c606cc86a821705ae0b3c4868eb281c7049c07680c7000e41fc11e85970de5031e093852700ae031c4f28000818f0d7c02b4015883e1072008c01500220ad202bc015002223fa00ac19d000e3c1400381570b2a001c94f907b2d0e00546848057011608544e190d520fa384202bc18513e6005694380110b2a001c94f94e129be0d3402b80150006031c0b28b94818f0584b2540579296061200ac011000e3c140e2906c8023005402b8011054e19a4af08007049641fc682872e802b0054093805700220a9caf081a1000e41fc293934f0153000c10b401580ae00441538007271241fa008c0a9018e082c08b8057024e00440718165000e09c400a85730aca07845be40158152031c1058127002a18343028104802b031c054826f1d4e076c02b80c70152045c093801101c6068408d8eb913ee4f8400a411b82ca001c9fe82bb14425a3c0af8b58818f001c0ab4011800e055c10a820b04e209bc063801108960fca063c1172c4e008c73e811b03420a84a3f823d031a571c4fb80c7247d048e9c481848153045c054821701c7000cb8f820e8153015c0d08007024e02a436b8e8320f605b46848a508153015c05480c7824e001c1c9892d27d102a6093805703423e1a02bc057024e02a40718091236d02a600381570476165433282170836022c15481b1018e02a2071c007047654240ab81270dae084400091f505e219bc2cb83972b12270a02bc0e3030a4e2402b40e380ae146c0e2874680af000c0f3403d9002055a00ac003000e005411d8216802b068409385290929004600382a50cd641fc3908970800704b40088263000e049c001948728ca14a431382c8800704b40088263042a083c001800704fa41fc36b801523ea0a9ca848bc72296271a00ac00311fd004609681270d5e0052001c2ad025a049c20f800329060b4c008871f0f8e52ac90b882b23b2) (q (ReplayFast.packedGroup 6 0x208c44a81c301c2072c1b081d9270207b490995b7028223720f6c0e102561344914970f171107664a1812a8397070c0708343025600e40e581ed2c39072eadb8000838706dc1a1812b00724fb4411885b03ee00041b081cb03860314b0e9305250e1b5c11e94e1045e09a483d81f1018a084c0ec82c3053a38fc1d18a7f297a13145c2423d89f64c040d0801f0726124a0e1c1c303ed072e1b08343025600e49f68823112a07dcb0e9381250e072c0e1c23b20da286419581c3050209da0e5c4fb025600e43ba8b95110625dc3598d7f28bd06de18f8a688257000c0e58b8b025634440db81b9063e32d20dcc23b0a5606e20dbc12b1a22072c5c581f70006009465a823b256e312403488e0825704ac01c81d1036e1dcc6138fdd06aa17bc77292fb103a1cf445187070ce60a220ffc52b009507b646e87151405072e01c81b70256072c18880e1063e344461385ef06aa073e97d873d12de4dca0dec47d0dc606f42794191ad5e475c264819083734adc9a3845725650666544849482d72cf48bf8d40825b57747fc40ad957e001401f801d21420f343e38feb21160564386403f800a014c00e90a107ce00fc7f58abf2102423c0ac85c30fce22aa01fd08b000b520c7d6801d079a001401f80ad1c1e459a056d5e91f5a3be4b0c8f670ab608543ec8d17219500fe00283cd07ce467c8cd9175205600fc3a04005815a04b400e84bd02d608541f39033079a07dc12e90211ff200143a0416b825a40ba056c12d1f5a1b5c07082db003a12f41e680ad1c1e4072056c0e1003a0f344a2901f042a3fdc2d296191f86492c002824304ba02b4a26412d82b23eb401f801d0ff63d9a066c27120da07c2063c2c50d4901be295806f018e02940b580cc80df01bc048800080df14b406380cb00dd031e0e781b9018e04b44d580690d26073c0639255033e06647c5835f03ae243ca57412d839e06e406389ab025a031c95994b9039e49542ec8f8b0eee06640eb8abf295d073ea62804b252506e60fb90d5042a1f020b5c0450f8101be052823f000101062d78002801b085481e908f001a52ac41b908a801b1f1c845908f0d9a010408d848f21220a14845908d02d642140dc848d211200340379080801b170c00688a483734234842908b07ce42042e188a50de20036213800c82d7422c08d828500821664247843f014a46bc1e683e7091a42043fb9089082e168c2e1849f08b65c34452404182d61f1c133908f212605ac3e3908b0d8e3fac08d90910b06421402083e72102170c45288a910be228470e81b920b6065484686ff149619f484482ad016501060b587c7212601047f5416b870e073c849908f00a652ac55f816a83730bbc53b8868827b008c0f6413b84da0c4411e40f581fa17bc0a840e780be17bc03e405f80be4cbc6db40bf84ba07da02fc0e717a235bc09d805f0ace02fc9bb405f98ca039c02f853f1ffa4ddc07a968c8277039c6b78bd100be14fc9bb830b02b633ac7fe80f583723dba05fc0f500fa5424a5381ff017e329a073c05f01ce20f46b78f6f2701039e27d816500be14fc00181d724260b9c0b68697027604f40ea839d1b3d017e6de805f05061a140739190850703d403e802f12fe319213ec6b3007b032c06182828017002c01e41cd801607320afc00b02bd09ee005833a84f3002c1d841c180160702139c00b100d09c6005883484df002c181426d8016371212dc00b0cbd092e005824a84ab002c807423b801608ea11cc00b047108d600582348467002c119421b8016086a11ec00b1b2108960058cfe8423002c3cc420d801626320f8c00b173d06ce00581b283cf002cb1c41e380161e0a0a8c00b02a107860058b7683bf002c5f141dd801630020e3c00b17f503ae00580ea837f002c5c641b7801634320cdc00b17d905d60058d1482bb002c5fa414780162ef209ac00b19e504c60058c028223002c68340bb82de0bd2047c08f017501de522807681df142c8b640198ebe0062056c0a3053251aa04ec09d0309026eb6495bd04ed025e22692fe800f000c0c2844d000e165400e80572862152c0db811111020082039c34303b61484843819a80e30ab4af0406f846e0174023848d0b32411c0d186bb038e5102036c04903bd00ce019836080cf188c06a836b03a655240f8897f25c63bbc071888d113201b4037924f24e6235c2e6809700ce026c1924067826a0f5c72181310fc500e602b800b19b2019c66e80ef015a50cc66b8039199e17b428191a2807302b4a198cd700ce33740a3807316fe072c01c800b19b218840ae882d023a334c26280712a910576056943319ae019c66e814700e62dfc0e58039001633643108fc7183502b601c845b00160384056815d2652079a0aec0ef015a01cc5bf8039001633640a392d70e8a580ca6b83f5037e216498140ef8072116c00585290a26079a056c00b19b200e4310806719ba01cc5bf8cd729f201c644988b90e55019e0a3807316fe072c01c8057001633649c4852b19ae019c3b8806101c213442a19317052a0fd421580b1043a333a030c3d3212d00e666880ad286607dc1128cd70072002c66c863901da01cc5bf80612d5e4ff4b8291e919a60e8c2038137098a5524448886f095211bc29481d9092901860398b7f00720f3436181e1199e051c60d80b5001633642f8822519ae) (ReplayFast.packedGroup 6 0x74c20f893300022da488f85ed05d62654448888f169e21bc4278439086e0fd400f83cd006e116c39a83a307662d7c4448959148206b406880d30b1e1cfc30f861d095e496c8f581b0806f006c0e9800116d20bac44988b90bda1dc4b588b5c803f107c000911f16d217b400d81d305d6223c427843707ea10e44468855132a2d3c29f800316b2069c8f481fd2e4e2d7492094bd07b2190200dc037007206ac08480f501fa007c0078357265e036c001815101820dcc3f688230202225409c801b005500e601c800101f900e637d803901ea042201cc0b70dbe4cbc06d84ff265e036c00f800f018208a41a992e0806f030400080fd265e03cc06d801f001e0d4c186961d0aea4e0406484c1005613fc06c811d016d007e0a8801f0182042401b80fd01ea0d5401c86dd0dbe1b8405b810711be0d6408087ed2e3a036a01cc0c1021200dc07e835501ea07dc00f81510072036c11487ed0d62040427f9323016d00e6994801e806f007c34f8160803f4cbc084802b01b600dc1af801f01f900de00180372cf203f201bc02b01b6042400fc0a10181006e0a880db045229aa007d32f007200f427d801f001e042c01b94af16a225e44be812b0006018461686d10a06307c08e8c23098a5874033953106860d3460386b50036497413291ba807b04ac007803716a2007c08594af017e301ca9886b524ba06d400d930500020d344a783430006065c058826524b6095459c4037801e042c095804b260a0d0c0eb803d082a3e5c01b825f1521012e007812b09f6012c02f8c2509fa307c0c184130d59017e52d804b80960384007812b0686587443984cd028257ec60e404b89f6003c00180610da229a452d401f8382003e09581c3001e00e400f814f06220384012817506aa15d4b0e9381026a089427f811d0221007e00781bf003e070c01b403d804a20f41a68d450829007e01c800f01d6070c0958135016a007c0708025107a05d41a68574803f075c361801f11261ed407c806b21fe09ba01bc5290829007e3b681d30a8a13ec20a400f803e000400785f1007a007c01b8cdf038614ac0bb403d806e070c00f802501c204ac296978d0096017c65f80b90079017e0e1801f0a5a05da01bc00f0be200dc06f812b0386007c01280e1099a14b4025814d007b282401c40378256070c00f802501c213342dd800f0be2000c367867311c200e40fb830718920524658401f801e076409581c32b4a007c12d803703ae00f402f84c12efa340a02fc14b01c6033c20a805b1f2d00f6ad2814b01620944124819f259a13ec28b8ccb25b2349c685403784b6052c3b88b9126e2133c128961d0071007e0ec800f2b4a17c42f581c30256000c1e685290726007c22c94070f8e02c41c48829006e05dc0958b910f1213440c880e0806f27fc4fd814b2d5625fc07188931922034406987b5043e03e408680370f09007e00795a503b214a40e18cfb0e0a07640a580d7001e569429481c30256000ca1380e30f6221540bb930317221e241fa84d1043a09f4070400f8386003c27d805f02ee04ac0ec80810296007c0e9931719f6589439f897f19222e4402f88d51a0604dc394401f810207645c8800f00be13ec09581c3000613443c480e10d66007c359811d27c611f46bf81bd2376562c2ee401f803e0e4c01e84588103070c00784fb082a000202fc00f038604ac02f802501020514078897f005d03c607084fb11ba280c0a080b98826072a040c02501c216ec2668643118622544a1803880bf003c0ec805f09f604ac3b881c3029610545c8870526e1003e0ec812b0ee2070c07881d325b24e740078081004a324402f8039260a0d3441e8b9126e20c140588cbb17d2055a040c00f025603c40e9877125b24e7407080b9005d003e09580f125b25a44310861b0e7a1cfc0e98771273a003c0ec81c30206046401280e1010200e4183829112be105465881d704bd020609581d9001e03c40e9877125b24e74b48873f0e7a186c3108103010204663b88c9119f633dc99188d527fa03b46858d0307461f9425683f5035213a2081c12b01e25a44310861b03a61dc496c939d001e07640e18003020603840128c9119f633dc46a80ed0f121f948d1844302f1040e09580f10d9a4bb2040c003010103c600781d90006052c06f80818a4e468a007c1d9038604ac007814b010202c44af40818256076400781c30296009407080b9028a000c040846f01e213441138119250214ac9d940f182560764007928b2a8e1884311888f01e221dc08140b9899a0af2040c1c303b204ac007814b004a038420f81e5017201bc099928b09a2089c08c8141010104ce095861b0c42188c078810301da11b41d183b30266089c253954683cb0764095800f029606ae037952c801f1dc40e992d92d224bb405a91c9112222344478899273a1cfc39e86210c3e1874bd0880f10fa1fcc42781ab035a034406991eb086e10e41bd83df0b0a04540d884e708063904426884b03da1f241478327001e19720d8ca611086100a08ac1e503d2095a007c58507be0dec10987dd03da556c12b81e90632003c11584031092478c45088290362265c08a422b89ce11cc46481b08427213446884030362139a0f6c7ef0fba08acaad825683b317bc0e1800322660d5401c41cb8d862374b8a8a0283870d0c095803927da)))) (q (q (ReplayFast.packedGroup 6 0x1c10b402182423e2a006c05103ee00f4090802100fe021c0eb8025001a0b9c7c5802704d60f1424782450aca376c0f5402780fe07dc09080071f1606cc509826b03de3b12006c1d7010e01fc0a781f70242001c0ca800d0366009c3488a132eea539c76280a90ad60504a5d82970cf23032013ce3b02da02a48238199001d009601e802103ae01441ae8359001e00944878abf0376003c0fb8007142600344878abf2eea34d419f90a3255e435410d809a804b01441ac800f06ba00f401081f705ce009c012804f29ce4abc55f4027942600962478abe804300f401080471426014401e8021008e009c1ae826303ee0094027c359001e0d74090800721aa0cac057956104d9009e5098007000206cc012c3a3265a08440b581a5004a013a010c05104c6062c107834303ee048400380930f76017402c818d004e07ac05d86731f164f445be835f06b208cc949933d042205ac02786210041009e0498051004e24f402e8051041e0d0c01e8007055608cca4886692a0a023c10881a526ba013a013c09300b201440fb820f0f7606340c580072a120bec14f874f0eae09dc47a8e95267a121c013405183ee001c033804502fe018402a805b2e4e07f402e805900a20bec91995d080a3083c03486652bc20aac0bd92cb077e078c350805080ab019c022805500b707dc090841510ca0a34135805a80ab019c030817f0cca01140fb8007041e062c02a92d10eae1d4450895ba80ab07dc033972700ba4ff40bf806100d201ac01e8121011a01b40ed80550b120d546f3406d83ee03a402c80071222244c0558bad2a1206bc047406782423e9a01ed32f007a001c10b94b3063e039c090800f2d1e02bc0338a6923ea098c063909080cf41bc1629012807b36d40fb825d005d00e65108036804333e4010400780724e2404e803d000d012e1c98498807300e401ec26903ed00e60018007800e3e2a010c56f297d001e003804b0de5001e01e8021042a002c00340218006025c08f4007842a00f401c80210bc6001c0e68152800f00f4003821500424a1c18f823900be5382010c021042a08ec0b28b7c8043085411c824b009600e45a2802080c30b54832800e800f07dc134803d0096085403080032712047c003844d003a2024039404b8236012c030c1f704d22192025c11b007a012ca2382152b6e00dc68e806d042a00dc4bd824311cd012e1a1803903ee08548f483932d92059451082bb0002057a01ec17f042a07dc11a823904d2065473b81eb022e00f2016c0cb018600b201ec49b02420594024802d0186012a01cc121042a00e401e843f0f8e26a46068039007a10fc348841f002e26a432b9543242e20cc3e280fb02aa04944c3405f8476063c944403d93523e2a01cc03d042a26a401c80a5031e049c0c0804b806e25ec47382431a3900f610a812713523c646ab82670d22356c123837f070500e64d481271f1500de00f802a804b1d942f7924880370704997802502ba006c0e381d3000204c4a178899104a24640a34025804a051c0e0801f265e00ac01b801b02fa071c3ba800306e6208c44a94071356062403e86550335009699781c7028e1dd40e081f7003e00ac00d80b12646077c06b935900020d54098401f803e009401bc0010261009600d801f004a071c0e981c1016a0bac28185f31112223c06a80d7109e078440c81de804b007ca1981dd03824e2409885f3003602d40fb8273028e3b941aa8823103a1edc3f993d504b2077c10c863901da4ffc0f3401f803e00dc012803903fe4cbc3b585f1003602d41148bbb17fe3b947ee8f2d06aa50341b292fb103e208c5f984fb0e7a21bc3db9439061a4dcc07c846f08fa0884363960f17d500e6000801f00724cbc5d54039803e00dc01281f716aa00e43b585f1003602d4370932f12c225941148bbb09564ebc7728fdd1e5a0c34a0692fb26e6034441185b70b7616e4707861d0cea214c21a855f108e100a01cc76b0d8617c400d8bc1175e07447da969325f6206c39e861b101e1fc4103816a804b007c012803900022ffa01cc01f004a50cc01e4025803e00949978bfc804b50cc00f8037004a0d0c2f88229039e2eea012c01f007200f4012943317fd00f6602938917f900e601b85f1003e006c01c8bfd177e07441aa940d2e3a2fda01cc41f0df6061401b85f1226600dc00f835528662eea01bc01f265e2d8a00fc1f70036007c05a80b103a6107c0008b69223e17b44ac8a4125da1cf4310832916ba0d0c339841f16d22d5c5aa83530d92003c5b389252d4609a4a8194c2803f07dc00f80370be2006c9e78bb5014200045f34037803e17c420f803700720ecc39a83f500de107c00d803d25b24a6c174403d8036223c449884f0f6a10d407c838700d60fb201cc53f0006069c8f481fd2e4e099c7a787c7212240c4044919c806f007c01b803900022fc201cc0a1176d00de00f85f10036107c01c803710da21c442787b501f201ac8f483f307ea0e1c21a40398a7e000c0e981a723d24ff40fe972704ce0e8c75c8f4f0f8e080c8d390c30b0a424481883df06fe01d201bc6390036007c20f83cd006e13ec28184fd23d201bc5fc817d034e094c13040378be24f3c0e9877125b225348e497a12d22223c0d680d101a647ac39f861f0c3a1fcc4278115087210dc2c281b107ea1a6c257401f8036) (q (ReplayFast.packedGroup 6 0xf84815401b863e082200ac00f121e000e01d800f10c2005400d803b001e2184001803b001e0054332845700860114019815b091a06ec4fb8027003d00ce00282c51e25007e00780450082031c00281650066007a022c2c52069010e00180150082009c01d81bb0cca001410b848d13ee0594361823b000a000c8da803b001e031c73987d523b21f4c8ef858728f20c5c02185c3008a3c3c16294a51dfa3c2412e8222808b39cc3ed887b02b60f8426d853f003f007c6334043858a40047b28e49206d005600a803b800600ec02181f7000a085c0b288010416099c08d82dd0cca166408285e30019010e01d8003149e067a01fd02b2aba464a01dc2d3000a059436b8023842e0036003803a8007000c01181f7000a085c103800302fe00340b28005042e001c01f86f316b100fe34c8df68047218400740038006006c00283f30006048c1698027000a05941a1802327de0e42011c005001e031c0b293ef00462d640028a1b2806229a011c00f018e001400b869103f21f6c418816527de008c94b8b94804700140b28023283e229a011cbb127022f2a00dc005042e0b4c11c805e8007003400a800302d2001400b82ad03f61f6c418941f0f8d003600293ee8007000ca028126800b00140078861003600340118091001a006c83d831f0d86085401f8047000a003c03582c505620b1c15f801d079a00b4a1d80431ff2394c817401b801a02440068083042a00140078fad00360b14158801d079a09c44e38b9303e6010c02280af17ca40148068ff50be21b3415b4045aa1207dc19f867708ae43542b082f1032a0f2c0ea80b30925010e00780c70666013a00dc00d0122003483d831f000a003c03582c7057e0854045801b005b02c400781f7032a1a54a1884b7045203140f880f90f661ed43db88a31042230c98c802125e603fa00dc00d063e1b0c002800f058a0ac400e83cd0036031c8fa804e804700140078057007d006e3af869103f21f548ec801b289e010ca21401b9ebe4074ae08ff6801b0014007800d008a006c7d6886104ea411c26a80230059006e002800f10c200341318059000a003c430800d008a00140078263150a04f436b95e1121d0036002800f003608547d68861001a015e0dd890e801b0014007886128760c7c53486c3001a00140078fad058a0ac4023820f031608dc25b95e117ca3fd4806900707aa394a00dc0570036016610a8013000a003c1628a91038a5dd404c405780360014017c013138d006e002800f10c200bc0028a690d26006a017c21500361a4c361800d0ebe001402b869103f21f4c8e691df041e003c0fb8361005e47d4487402f862e097400790d5121e069caf0822305be4cb4853891521c1006e00280159f5a003a002c01501220054017801d000a016401b94b30d3e006c0ac902f20621b3413d401b8d3e0f9c00e806b03ee4cbc9fe919d0036016a02cc015072600ba021cffb1b5a3d62017c015055a061a012c01329fd00569978015004a011c82394b32906003416e83430e3a0aba012c2ad002a1f1c0218003005e5bdc90c81fd042a062c04f871528820094715812d2bea20dc4de402f855a000c00981f7042a09743e3850b0f8e010c348976306de2ad49e5869c802b00bc00981f7002a01ac11b827f00b24ff403d94b300b707040ce820500ca451202ac2ad08390056156801480a71a7c007404983ae04fc7f090fe807b52cc0074013802607da01dc23b29fd00be0eb818302c500967628a12804330bc5ab401b827600da009c01b001a1b0c009825d0242001c01080251f22410c2dd86c9007a00ec01780cd256e09ba017c00d0d8604847c890430b76001c364803d007600bc1568f310c6a043c024909904024322024c1211e6218d48458007049e019a01dc2d3007500f609080532356093caab403b824209c413781b923e900be037905e804b00340108013098e134c00d802500a9009e22b82ec804b003436686cb005e1b0c090800703761234036803b0566009481f81132129009608782b30e96515c2c687bd13ae46b2010c01b0026001c010802504ea018c34a402580264fbc010c01304ce008401e91e9004e009415d403d8026003426384cd00360654361800704ea098c07280a30d2a39bc3ab8749264e4d1c95383c3060e34ea010c02104ce04848f49077004b012400d826b014628b473b40218026576c00d812104ea028c83b401b801a1b0c0098073004a01f4022805b0126017402c81fd083e006c246808d09724ca4838803c80370034012807d008a016c04981fd083e017400981212996026461e824d0596006c2dd802080b70094006807d008a016a03ec1210f2228fa00dc02500260484022801b02da0a3200dc00d0242006c04984d300ba532c1268f3a80eb084400085ef02d501ce0068121196637fc1268052809f04848088fe5049e3d72017c121258e427a010c0ef2139004e00686c304ba00bc00980f6801b013c0068021036e52cc006406f8242444c1278f9c80db04847b04055824201b2010c00d00aa1a64010406d812a42ca010c04f000e085c131802100aa083c47a8069921e003a033cf9d15163e1202ac6d7001901467a78631234d013e0338025001a018402280070dae41ec33281f70d2a1e1c25b820f29660a9a01ec12114e1009e0908de5010a03ea006c00d004b) (ReplayFast.packedGroup 5 0xf400c801d000a005c00440058032085400e8007000a02b401e802d003e003c8f3802b004a0b841918053035e4c6a012caa10029006601e8025007a004c016926700290036006830b1cb900365e082ff1745000e36b8061000a01c416084b70032003402383db000500ee43581f6805f0ab40174039855a29a201bc2ad10c500d6156827080670ab415481f680630ab4944402da94e07da015c23103ed00a615681f0801f28e4007401f921a003a00dc2ad2a61000e0018fe68033000c7f7400d80063fc2005c00320dd001e1a1800700d607dc04882150116006c007800d063e1b5c83d83610ce600b411684b700164cbc3a9806923ea199400c8fb9004203745ce400b8006001c048801b042a022c006831f20f60d0c03586d70ce600b400a8feb02b2002a00dd4b30019005e03a94fe801b000c00380912116423c7f590910d9a05640008278800f085c00381f7040e003418f835f1521003600681f7042e20041038003042e001c156836104720d0c0b28b93250e1b5c00d85770342064c0ed897b29ae2d8c5ab8b6910162d82005c393091e002a006c00f2966003410b40158006422a005c00308d200aa004c003212100168348003824200140058217000656dc0008037000e070468e823b1275000e002800b042e001c0048003002a56ac10381c102ca00049078037187600a42f68030802b000c03080050016002455b8015002e0d7c10680348013001400a8217001256dc00f40098012000ca2381ea8017002c0048003000a10fc10b804b000a085c00382bb006500c60098c328017107c01840098242002c0028009002a0ab40fb825d11a500360b2800c806b00140048015055a3d547a1877b1ea500ce0b283f1014d002e002800a80130484004403180aa0052014c00500a100260048b39006a005415680050006085c00381f50fb61f0c0149115025240e2014c009167200a400a82ad006a001410b800703ea1f6c3d18009006200ca014d031001300240148005042e001c001919b0a6a442a019c7c300ed00a60028015055a00a49f78170805300242c6800303d600d400a82ad0066107c0149447079a1234145803e805300240198005006a0054156800303d6085c00381f50fb61e8c3e18029144200d400a82ad00ed00ce0028165006a00541568217000e07d43ed87a30f8628840158077000a05940018217002a0f3415d8eb92d9216cc24c920b080e09040124009801240ba00fd4b300190026004841f000a059401c4009806a0054156801f0b1a00140018217000e07d43ea91d90fb61eb43d18061068640ac51086710d9a5b4c03c8009009a05cc05e9450803f))) (q (ReplayFast.packedGroup 2 0x364758004801300bc0024003800a004436b831f20f6000c003800f00520024006800b8bde0d5c005400f847641b450c82170cca00cc045816e8007004c83d86d7000a059c004823b20da286401d8217004e050c0c580028013008400d812e800b00f40118019003a001c002808b0106076c0e4851e800b) (q (ReplayFast.packedGroup 1 0xc00086d7063e2a1401c80610346075c0184003a65e0004adb803d0002004c38a8a2900290006002801100060024003800d006a002c00080371655) (ReplayFast.packedGroup 0 0x12b6e001400980030002068c0248c38800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35759 : (runProg 6 (evenMask 217) (s35759,get4 s35759 0) p35759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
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
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h40 h74 h78 h82 h84 h86 h88 h92 h96 h104 h106 h108 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35759 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3543,(R (R Z7077 u74 74) u108 108),(R u1 Z3 1)⟩,⟨(R Z939 u20 20),Z4420,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1896,Z5054,Z1896,Z1896⟩,⟨Z2781,Z5998,Z2781,Z2781⟩⟩,⟨⟨Z176,Z3739,(R (R (R Z7258 u40 40) u82 82) u104 104),Z176⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4626,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2113 106),(R Z5413 u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2990 u42 42),Z6346,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u88 Z382 88),Z3976,Z7588,(R u88 Z382 88)⟩,⟨(R u28 Z1397 28),Z4814,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2356,Z5575,Z2356,Z2356⟩,⟨Z3195,Z6721,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z657 79),(R Z4262 u86 86),(R (R (R Z7798 u40 40) u104 104) u108 108),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4969,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),(R Z5739 u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3298 127),Z6917,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3617,(R (R (R Z7138 u40 40) u74 74) u104 104),(R u65 Z27 65)⟩,⟨Z1037,Z4478,Z1037,Z1037⟩,⟨Z1929,(R Z5332 u86 86),Z1929,Z1929⟩,⟨(R u63 Z2814 63),(R (R Z6075 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3773,(R Z7292 u82 82),(R u65 Z225 65)⟩,⟨Z1280,Z4686,Z1280,Z1280⟩,⟨Z2192,Z5467,Z2192,Z2192⟩,⟨(R u106 Z3011 106),Z6498,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z455 u74 74),Z4026,(R (R Z7698 u40 40) u104 104),(R Z455 u74 74)⟩,⟨Z1465,Z4848,Z1465,Z1465⟩,⟨Z2388,(R Z5602 u96 96),Z2388,Z2388⟩,⟨Z3218,(R Z6755 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u78 (R Z723 u74 74) 78),(R Z4304 u86 86),(R (R (R Z7827 u40 40) u104 104) u116 116),(R u78 (R Z723 u74 74) 78)⟩,⟨Z1761,Z4989,Z1761,Z1761⟩,⟨(R u49 Z2596 49),Z5764,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3355,Z6983,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R Z7186 u82 82),(R u1 Z44 1)⟩,⟨Z1082,(R Z4532 u96 96),Z1082,Z1082⟩,⟨Z1958,(R Z5354 u86 86),Z1958,Z1958⟩,⟨(R Z2880 u40 40),(R Z6146 u74 74),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z277,Z3830,(R (R (R Z7380 u40 40) u104 104) u116 116),Z277⟩,⟨(R u28 Z1300 28),Z4728,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2247,Z5523,Z2247,Z2247⟩,⟨Z3068,(R Z6582 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z545 79),Z4071,(R Z7727 u116 116),(R u79 Z545 79)⟩,⟨Z1499,Z4879,Z1499,Z1499⟩,⟨(R Z2475 u40 40),Z5652,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3244 63),(R (R Z6849 u40 40) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4346,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1811,(R Z5011 u96 96),Z1811,Z1811⟩,⟨(R Z2670 u20 20),Z5805,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3417,(R (R Z7009 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3699,(R (R Z7224 u82 82) u116 116),(R u65 Z127 65)⟩,⟨(R Z1150 u24 24),Z4570,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2002 u40 40),(R Z5379 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2943 113),(R (R Z6214 u82 82) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3875,(R (R Z7454 u40 40) u104 104),(R u79 Z334 79)⟩,⟨(R u28 Z1343 28),Z4750,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2303,Z5543,Z2303,Z2303⟩,⟨(R u63 Z3128 63),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4105,(R (R Z7753 u40 40) u104 104),(R (R Z613 u74 74) u108 108)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z4947 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2525 113),(R Z5708 u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R Z6892 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z793 79),Z4388,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1838,Z5030,Z1838,Z1838⟩,⟨(R u113 Z2745 113),Z5863,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3500,(R Z7035 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R (R (R Z7100 u40 40) u74 74) u104 104),(R u1 Z8 1)⟩,⟨(R u84 Z949 84),Z4438,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1901,(R (R Z5316 u86 86) u96 96),Z1901,Z1901⟩,⟨Z2791,(R Z6010 u108 108),Z2791,Z2791⟩⟩,⟨⟨Z182,Z3749,(R (R (R Z7272 u40 40) u82 82) u104 104),Z182⟩,⟨Z1242,Z4634,Z1242,Z1242⟩,⟨(R u106 Z2167 106),(R Z5417 u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2995,Z6414,Z2995,Z2995⟩⟩,⟨⟨(R u88 Z396 88),Z3994,(R (R Z7605 u40 40) u104 104),(R u88 Z396 88)⟩,⟨(R u28 Z1404 28),Z4818,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2376,Z5579,Z2376,Z2376⟩,⟨Z3200,(R Z6733 u74 74),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z705 78),(R Z4274 u86 86),(R (R Z7802 u40 40) u104 104),(R u78 Z705 78)⟩,⟨(R Z1733 u42 42),Z4974,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2546 49),(R Z5747 u96 96),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,Z6935,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R (R (R Z7152 u40 40) u74 74) u104 104),(R u65 Z31 65)⟩,⟨Z1048,Z4498,Z1048,Z1048⟩,⟨Z1933,(R Z5337 u86 86),Z1933,Z1933⟩,⟨(R u63 Z2826 63),Z6098,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3797,Z7305,(R u65 Z233 65)⟩,⟨Z1286,Z4696,Z1286,Z1286⟩,⟨Z2211,Z5486,Z2211,Z2211⟩,⟨(R u63 Z3025 63),Z6530,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4036,Z7710,(R Z483 u42 42)⟩,⟨Z1471,(R Z4857 u96 96),Z1471,Z1471⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z5607 u96 96),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3223,(R Z6763 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z731 15),Z4314,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u15 Z731 15)⟩,⟨Z1786,Z4993,Z1786,Z1786⟩,⟨(R u49 Z2610 49),Z5775,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3373,(R Z6989 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,(R Z7194 u82 82),(R u65 Z68 65)⟩,⟨Z1086,(R Z4540 u96 96),Z1086,Z1086⟩,⟨Z1968,(R Z5362 u86 86),Z1968,Z1968⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6162 u74 74),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u78 Z288 78),Z3842,(R Z7390 u108 108),(R u78 Z288 78)⟩,⟨(R u28 Z1304 28),Z4737,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2251,Z5530,Z2251,Z2251⟩,⟨(R u28 Z3086 28),(R (R Z6602 u40 40) u104 104),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4080 u96 96),(R (R Z7734 u40 40) u104 104),(R u79 Z556 79)⟩,⟨Z1504,Z4897,Z1504,Z1504⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5658 u96 96),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3250 127),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4356,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1815,Z5016,Z1815,Z1815⟩,⟨Z2700,Z5824,Z2700,Z2700⟩,⟨Z3460,(R (R Z7016 u40 40) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3706,(R (R (R Z7241 u40 40) u82 82) u104 104),Z139⟩,⟨(R u88 Z1156 88),Z4581,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2027 u104 104),(R Z5386 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6230 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3880,(R (R Z7468 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1356,(R Z4787 u86 86),Z1356,Z1356⟩,⟨Z2319,Z5549,Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R (R Z6647 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),Z4110,(R Z7761 u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4951 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),(R Z5713 u96 96),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R Z6899 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4404,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5042,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2761,Z5872,Z2761,Z2761⟩,⟨Z3519,(R (R Z7044 u74 74) u82 82),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z7105 u74 74),(R u65 Z19 65)⟩,⟨Z960,Z4460,Z960,Z960⟩,⟨Z1913,(R Z5323 u86 86),Z1913,Z1913⟩,⟨(R Z2801 u86 86),(R Z6030 u74 74),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u84 Z187 84),Z3760,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u84 Z187 84)⟩,⟨Z1259,Z4644,Z1259,Z1259⟩,⟨(R (R u106 Z2183 106) u108 108),Z5430,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3002,Z6426,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z415 1),Z4002,(R Z7618 u108 108),(R u1 Z415 1)⟩,⟨(R u28 Z1413 28),Z4823,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u106 Z2380 106),Z5583,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3209,(R (R (R Z6741 u40 40) u74 74) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u78 Z712 78),(R Z4282 u86 86),Z7813,(R u78 Z712 78)⟩,⟨(R Z1737 u42 42),Z4978,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2550 49),(R Z5751 u96 96),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3327,(R Z6941 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R (R (R Z7156 u40 40) u74 74) u104 104),(R u1 Z36 1)⟩,⟨Z1065,Z4510,Z1065,Z1065⟩,⟨Z1943,(R Z5342 u86 86),Z1943,Z1943⟩,⟨(R u127 Z2846 127),(R Z6126 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z247,Z3811,(R (R Z7355 u40 40) u104 104),Z247⟩,⟨(R u28 Z1290 28),Z4706,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2229,Z5512,Z2229,Z2229⟩,⟨(R u127 Z3049 127),(R Z6550 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4048,(R (R (R Z7715 u40 40) u104 104) u116 116),(R u15 Z513 15)⟩,⟨Z1481,Z4864,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5616,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3227,(R Z6788 u108 108),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z741 15),Z4322,(R (R Z7846 u108 108) u116 116),(R u15 Z741 15)⟩,⟨Z1791,(R Z5002 u96 96),Z1791,Z1791⟩,⟨(R u113 Z2635 113),Z5780,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3392,(R (R Z6994 u40 40) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3675,(R Z7200 u82 82),(R u1 Z92 1)⟩,⟨Z1096,(R Z4548 u96 96),Z1096,Z1096⟩,⟨(R Z1972 u104 104),(R (R Z5369 u86 86) u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2912,(R Z6190 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z302 15),Z3849,Z7434,(R u15 Z302 15)⟩,⟨Z1308,Z4741,Z1308,Z1308⟩,⟨Z2261,(R Z5534 u96 96),Z2261,Z2261⟩,⟨(R (R Z3118 u108 108) u116 116),Z6626,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u28 Z568 28),Z4087,Z7742,(R u28 Z568 28)⟩,⟨Z1511,(R Z4938 u86 86),Z1511,Z1511⟩,⟨(R (R Z2505 u104 104) u108 108),Z5663,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3254 127),(R (R Z6868 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4366,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1821,Z5020,Z1821,Z1821⟩,⟨(R u113 Z2727 113),Z5832,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3467,(R (R Z7020 u40 40) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z159,Z3721,(R Z7247 u82 82),Z159⟩,⟨(R u88 Z1162 88),Z4590,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2096,(R Z5393 u86 86),Z2096,Z2096⟩,⟨Z2961,Z6310,Z2961,Z2961⟩⟩,⟨⟨Z353,Z3886,(R (R Z7472 u40 40) u104 104),Z353⟩,⟨Z1382,(R Z4791 u86 86),Z1382,Z1382⟩,⟨Z2342,Z5555,Z2342,Z2342⟩,⟨(R u127 Z3163 127),(R (R Z6678 u108 108) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4118,Z7774,(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4956,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),(R Z5719 u96 96),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),(R Z6906 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4412,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5046,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2769,(R Z5958 u74 74),Z2769,Z2769⟩,⟨Z3527,(R (R (R Z7050 u74 74) u82 82) u116 116),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R (R (R Z7130 u40 40) u74 74) u104 104),(R u65 Z23 65)⟩,⟨Z1023,Z4468,Z1023,Z1023⟩,⟨Z1920,(R Z5328 u86 86),Z1920,Z1920⟩,⟨(R Z2805 u86 86),Z6062,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u1 Z201 1),Z3764,(R (R Z7285 u82 82) u108 108),(R u1 Z201 1)⟩,⟨Z1267,Z4676,Z1267,Z1267⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z5455 u96 96),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u106 Z3007 106),(R Z6439 u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4012,(R (R Z7690 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1452,Z4828,Z1452,Z1452⟩,⟨(R u78 Z2384 78),Z5589,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3214,(R Z6749 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u78 (R Z719 u74 74) 78),(R Z4296 u86 86),(R (R (R Z7823 u40 40) u104 104) u108 108),(R u78 (R Z719 u74 74) 78)⟩,⟨(R u106 Z1752 106),Z4983,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2575 113),Z5757,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3347,Z6962,Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R (R Z7170 u74 74) u116 116),(R u1 Z40 1)⟩,⟨(R Z1072 u86 86),(R Z4520 u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1950 u40 40),(R Z5350 u86 86),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2852 127),(R Z6138 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z269 u14 14),Z3823,(R (R Z7370 u40 40) u104 104),(R Z269 u14 14)⟩,⟨Z1296,Z4716,Z1296,Z1296⟩,⟨(R Z2237 u108 108),Z5519,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3057 127),Z6570,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4062,(R Z7723 u108 108),(R u15 Z531 15)⟩,⟨Z1494,Z4871,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5630,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),Z6837,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4332,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,(R Z5007 u96 96),Z1799,Z1799⟩,⟨Z2658,Z5786,Z2658,Z2658⟩,⟨Z3399,Z6999,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R Z7219 u82 82),(R u65 Z116 65)⟩,⟨(R Z1100 u24 24),Z4556,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z1976 u104 104),(R Z5373 u86 86),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2930 49),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3866,Z7444,(R u15 Z317 15)⟩,⟨(R (R Z1337 u74 74) u92 92),Z4746,(R (R Z1337 u74 74) u92 92),(R (R Z1337 u74 74) u92 92)⟩,⟨(R Z2266 u42 42),(R Z5539 u96 96),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z6635 u40 40) u104 104) u108 108),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u28 Z581 28),Z4098,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u28 Z581 28)⟩,⟨(R u78 Z1532 78),(R Z4942 u86 86),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u49 Z2514 49),Z5686,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),(R Z6885 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4377 u96 96),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1828,Z5025,Z1828,Z1828⟩,⟨(R u113 Z2738 113),Z5858,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3493,(R (R Z7028 u108 108) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3729,(R (R Z7252 u82 82) u108 108),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4610,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2107 u42 42),(R Z5405 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2978,(R (R Z6323 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3955,(R Z7486 u116 116),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1390 u92 92),(R Z4798 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2347,Z5564,Z2347,Z2347⟩,⟨Z3175,(R Z6706 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4257 u86 86),(R (R Z7780 u40 40) u104 104),(R u79 (R u78 Z646 78) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4964,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R Z5724 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3292 127),(R Z6911 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z887 u20 20),Z4416,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1880,Z5050,Z1880,Z1880⟩,⟨Z2776,Z5978,Z2776,Z2776⟩,⟨Z3536,(R (R (R Z7061 u40 40) u74 74) u104 104),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3553,(R Z7080 u74 74),(R u1 Z5 1)⟩,⟨(R Z940 u20 20),(R Z4426 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,Z5055,Z1897,Z1897⟩,⟨Z2782,(R (R Z6002 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u84 Z177 84),Z3742,(R (R Z7260 u82 82) u108 108),(R u84 Z177 84)⟩,⟨Z1235,Z4628,Z1235,Z1235⟩,⟨(R u106 Z2115 106),(R Z5414 u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2991 u42 42),Z6406,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u88 Z385 88),(R Z3986 u86 86),Z7591,(R u88 Z385 88)⟩,⟨(R u28 Z1398 28),(R Z4815 u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2362,Z5576,Z2362,Z2362⟩,⟨Z3197,(R (R Z6724 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z658 79),(R Z4266 u86 86),(R (R Z7799 u40 40) u104 104),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4970,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),(R Z5741 u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3316 u96 96),(R (R Z6925 u40 40) u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R (R Z7140 u74 74) u108 108),(R u65 Z28 65)⟩,⟨Z1044,Z4480,Z1044,Z1044⟩,⟨Z1930,(R Z5334 u86 86),Z1930,Z1930⟩,⟨(R u63 Z2815 63),Z6078,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,Z7294,(R u65 Z226 65)⟩,⟨Z1282,Z4688,Z1282,Z1282⟩,⟨Z2193,Z5469,Z2193,Z2193⟩,⟨Z3013,(R (R Z6507 u40 40) u104 104),Z3013,Z3013⟩⟩,⟨⟨(R Z480 u14 14),Z4030,Z7701,(R Z480 u14 14)⟩,⟨Z1468,(R Z4849 u96 96),Z1468,Z1468⟩,⟨(R u78 Z2389 78),(R Z5604 u96 96),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3220,(R (R (R Z6757 u40 40) u82 82) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z726 15),(R Z4306 u86 86),(R (R Z7828 u40 40) u104 104),(R u15 Z726 15)⟩,⟨Z1765,Z4990,Z1765,Z1765⟩,⟨(R u49 Z2597 49),Z5765,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R (R Z6985 u40 40) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R Z7191 u82 82),(R u1 Z45 1)⟩,⟨Z1083,(R Z4534 u96 96),Z1083,Z1083⟩,⟨Z1959,(R Z5355 u86 86),Z1959,Z1959⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6154 u74 74),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u78 Z282 78),Z3831,(R (R Z7381 u40 40) u104 104),(R u78 Z282 78)⟩,⟨(R u28 Z1301 28),Z4730,(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2248,Z5524,Z2248,Z2248⟩,⟨Z3071,(R Z6590 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),Z4072,(R Z7730 u116 116),(R u79 Z550 79)⟩,⟨Z1500,Z4890,Z1500,Z1500⟩,⟨Z2477,(R Z5653 u96 96),Z2477,Z2477⟩,⟨(R u63 Z3247 63),Z6854,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4350,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1812,Z5012,Z1812,Z1812⟩,⟨(R Z2671 u20 20),Z5812,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3418,Z7010,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3701,(R Z7225 u82 82),(R u65 Z128 65)⟩,⟨(R Z1151 u24 24),Z4574,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2015,(R Z5380 u86 86),Z2015,Z2015⟩,⟨(R u113 Z2946 113),(R Z6218 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3877,Z7459,(R u79 Z335 79)⟩,⟨(R u28 Z1344 28),(R Z4784 u86 86),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2304,Z5545,Z2304,Z2304⟩,⟨(R u63 Z3137 63),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z4106,Z7757,(R (R (R Z614 u74 74) u92 92) u108 108)⟩,⟨Z1553,(R Z4948 u86 86),Z1553,Z1553⟩,⟨(R u113 Z2526 113),(R Z5709 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z6894 u40 40) u74 74) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z811,Z4392,Z811,Z811⟩,⟨(R Z1840 u40 40),Z5033,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2750,Z5868,Z2750,Z2750⟩,⟨Z3505,(R (R Z7038 u74 74) u82 82),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3582,(R Z7101 u74 74),(R u1 Z9 1)⟩,⟨(R u84 Z950 84),Z4440,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1905,(R Z5317 u86 86),Z1905,Z1905⟩,⟨Z2793,(R Z6018 u116 116),Z2793,Z2793⟩⟩,⟨⟨(R u84 Z183 84),Z3756,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u84 Z183 84)⟩,⟨Z1247,Z4636,Z1247,Z1247⟩,⟨(R u106 Z2168 106),(R Z5420 u96 96),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z2997 106),Z6418,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z401 u104 104),Z3996,(R (R (R Z7615 u40 40) u104 104) u116 116),(R Z401 u104 104)⟩,⟨(R u28 Z1406 28),Z4820,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2377,Z5580,Z2377,Z2377⟩,⟨Z3201,(R Z6735 u74 74),Z3201,Z3201⟩⟩,⟨⟨(R u78 Z706 78),(R Z4276 u86 86),Z7806,(R u78 Z706 78)⟩,⟨(R Z1734 u42 42),Z4975,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2547 49),(R Z5748 u96 96),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,Z6936,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R (R (R (R Z7153 u40 40) u74 74) u104 104) u108 108),(R u65 Z32 65)⟩,⟨Z1049,Z4500,Z1049,Z1049⟩,⟨Z1934,(R Z5338 u86 86),Z1934,Z1934⟩,⟨(R u127 Z2834 127),(R (R Z6102 u74 74) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3799,(R (R Z7325 u40 40) u104 104),(R u65 Z237 65)⟩,⟨Z1287,Z4698,Z1287,Z1287⟩,⟨Z2212,Z5504,Z2212,Z2212⟩,⟨(R u63 Z3031 63),Z6534,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4038,(R (R Z7712 u40 40) u104 104),(R (R Z484 u14 14) u42 42)⟩,⟨Z1478,(R Z4858 u96 96),Z1478,Z1478⟩,⟨(R u106 (R u78 Z2393 78) 106),Z5608,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3224,(R (R Z6772 u40 40) u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z732 15),Z4316,(R (R Z7832 u40 40) u104 104),(R u15 Z732 15)⟩,⟨Z1787,Z4998,Z1787,Z1787⟩,⟨(R u113 Z2632 113),Z5776,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,Z6990,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3668,(R (R (R Z7195 u40 40) u82 82) u104 104),Z88⟩,⟨Z1093,(R Z4542 u96 96),Z1093,Z1093⟩,⟨Z1969,(R (R Z5363 u86 86) u96 96),Z1969,Z1969⟩,⟨(R u88 Z2889 88),(R Z6166 u74 74),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u78 Z291 78),Z3843,(R Z7391 u108 108),(R u78 Z291 78)⟩,⟨Z1305,Z4738,Z1305,Z1305⟩,⟨Z2252,Z5531,Z2252,Z2252⟩,⟨(R u28 Z3087 28),(R (R Z6603 u40 40) u104 104),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R u79 Z557 79),Z4084,(R Z7736 u108 108),(R u79 Z557 79)⟩,⟨Z1505,Z4899,Z1505,Z1505⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5659 u96 96),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3251 127),(R (R Z6865 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4358,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1817,Z5017,Z1817,Z1817⟩,⟨(R u49 Z2706 49),Z5826,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3462,(R (R (R Z7017 u40 40) u104 104) u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3716,(R (R Z7243 u82 82) u108 108),Z141⟩,⟨(R u88 Z1158 88),Z4584,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2028 u104 104),(R Z5387 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z6266 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3881,(R (R (R Z7469 u40 40) u104 104) u108 108),(R u79 Z344 79)⟩,⟨Z1361,(R (R Z4788 u86 86) u96 96),Z1361,Z1361⟩,⟨Z2326,Z5550,Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R (R Z6650 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,Z4112,Z7764,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4952,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),(R Z5714 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R Z6901 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4406,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5043,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2766,(R Z5887 u82 82),Z2766,Z2766⟩,⟨Z3521,(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R (R (R Z7121 u40 40) u74 74) u104 104),(R u65 Z20 65)⟩,⟨Z969,Z4462,Z969,Z969⟩,⟨Z1917,(R Z5325 u86 86),Z1917,Z1917⟩,⟨(R Z2802 u86 86),(R Z6034 u82 82),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z189,Z3761,(R (R (R Z7277 u40 40) u82 82) u104 104),Z189⟩,⟨Z1262,Z4646,Z1262,Z1262⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R Z5432 u96 96),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u106 Z3003 106),(R Z6430 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4006 u96 96),(R Z7625 u108 108),(R u1 Z426 1)⟩,⟨(R u28 (R Z1418 u20 20) 28),Z4824,(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z5584,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3210,(R (R Z6745 u74 74) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u78 Z713 78),(R Z4284 u86 86),(R (R (R Z7818 u40 40) u104 104) u108 108),(R u78 Z713 78)⟩,⟨(R u106 Z1749 106),(R Z4980 u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2551 49),(R Z5752 u96 96),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3328,(R Z6943 u116 116),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R (R (R Z7157 u40 40) u74 74) u104 104),(R u1 Z37 1)⟩,⟨Z1069,(R Z4514 u96 96),Z1069,Z1069⟩,⟨Z1944,(R Z5343 u86 86),Z1944,Z1944⟩,⟨(R u127 Z2847 127),(R Z6130 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z259,Z3813,(R Z7357 u108 108),Z259⟩,⟨(R u28 Z1291 28),Z4710,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2230,Z5515,Z2230,Z2230⟩,⟨(R u127 Z3050 127),(R Z6558 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4057 u86 86),(R (R Z7716 u40 40) u104 104),(R u15 Z517 15)⟩,⟨Z1482,Z4865,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5619,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3228,Z6791,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z742 79),(R Z4326 u96 96),(R Z7852 u116 116),(R u79 Z742 79)⟩,⟨Z1796,(R Z5003 u96 96),Z1796,Z1796⟩,⟨(R u113 Z2636 113),Z5783,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3393,Z6995,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,(R Z7216 u82 82),(R u1 Z104 1)⟩,⟨(R Z1097 u24 24),(R Z4550 u96 96),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R Z1973 u104 104),(R (R Z5370 u86 86) u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6194 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3854,(R (R Z7437 u40 40) u104 104),(R u15 Z305 15)⟩,⟨Z1321,Z4742,Z1321,Z1321⟩,⟨Z2262,(R Z5536 u96 96),Z2262,Z2262⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z6630 u40 40) u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z574,Z4088,(R Z7743 u108 108),Z574⟩,⟨Z1513,(R Z4939 u86 86),Z1513,Z1513⟩,⟨(R u49 Z2509 49),Z5670,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3255 127),(R Z6876 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4368,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1822,Z5021,Z1822,Z1822⟩,⟨(R u113 Z2731 113),Z5853,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3488,(R (R Z7021 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3722,(R Z7248 u82 82),(R Z162 u20 20)⟩,⟨(R u88 Z1165 88),Z4604,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2102,(R Z5395 u86 86),Z2102,Z2102⟩,⟨Z2965,Z6314,Z2965,Z2965⟩⟩,⟨⟨Z354,(R Z3911 u86 86),(R (R Z7473 u40 40) u104 104),Z354⟩,⟨Z1387,(R Z4795 u86 86),Z1387,Z1387⟩,⟨Z2343,Z5556,Z2343,Z2343⟩,⟨(R u127 Z3164 127),(R (R Z6679 u108 108) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4120,(R (R Z7776 u40 40) u104 104),(R u15 Z633 15)⟩,⟨(R Z1630 u24 24),Z4957,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2534 113),(R Z5721 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z6907 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z881,Z4413,Z881,Z881⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5047,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2773,(R Z5959 u74 74),Z2773,Z2773⟩,⟨Z3528,(R (R Z7051 u74 74) u82 82),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R (R Z7132 u74 74) u108 108),(R u65 Z24 65)⟩,⟨Z1025,(R Z4470 u96 96),Z1025,Z1025⟩,⟨Z1922,(R (R Z5329 u86 86) u96 96),Z1922,Z1922⟩,⟨Z2806,Z6066,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z211 1),Z3765,(R (R Z7286 u82 82) u108 108),(R u1 Z211 1)⟩,⟨Z1273,Z4678,Z1273,Z1273⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R Z5460 u96 96),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u106 Z3008 106),Z6442,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z449 65),Z4014,Z7691,(R u65 Z449 65)⟩,⟨Z1453,Z4836,Z1453,Z1453⟩,⟨(R u106 Z2385 106),(R Z5598 u96 96),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3215,(R Z6751 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u78 (R Z720 u74 74) 78),(R Z4298 u86 86),(R (R (R (R Z7824 u40 40) u104 104) u108 108) u116 116),(R u78 (R Z720 u74 74) 78)⟩,⟨(R u106 Z1753 106),Z4985,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2593 u82 82) u116 116),Z5758,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3351,(R (R Z6964 u40 40) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R Z7173 u82 82),(R u1 Z41 1)⟩,⟨(R Z1074 u86 86),(R Z4522 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1955,(R Z5351 u86 86),Z1955,Z1955⟩,⟨Z2855,(R (R (R Z6142 u40 40) u74 74) u104 104),Z2855,Z2855⟩⟩,⟨⟨Z270,Z3826,(R (R Z7377 u40 40) u104 104),Z270⟩,⟨Z1297,Z4718,Z1297,Z1297⟩,⟨(R Z2238 u108 108),Z5520,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z6574 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4064,(R (R Z7724 u108 108) u116 116),(R u79 Z539 79)⟩,⟨Z1495,Z4872,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5639,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),Z6839,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4334,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1800,(R Z5008 u96 96),Z1800,Z1800⟩,⟨Z2664,Z5787,Z2664,Z2664⟩,⟨Z3410,Z7001,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u65 Z117 65)⟩,⟨(R Z1102 u24 24),Z4558,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z1977,(R Z5374 u86 86),Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3868,(R (R Z7446 u40 40) u104 104),(R u15 Z320 15)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u92 92),Z4747,(R (R (R Z1338 u74 74) u82 82) u92 92),(R (R (R Z1338 u74 74) u82 82) u92 92)⟩,⟨(R Z2268 u42 42),(R Z5540 u96 96),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z6636 u40 40) u104 104) u108 108),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u28 Z585 28),Z4100,(R (R Z7750 u40 40) u104 104),(R u28 Z585 28)⟩,⟨Z1533,(R Z4943 u86 86),Z1533,Z1533⟩,⟨(R u49 Z2515 49),Z5700,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3260 127),(R Z6886 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4378 u96 96),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1832,Z5026,Z1832,Z1832⟩,⟨(R u113 Z2739 113),Z5859,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3495,(R Z7029 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3730,(R (R Z7254 u82 82) u116 116),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4616,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2108 u42 42),(R Z5406 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2986 u42 42),(R Z6330 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3959,(R (R Z7581 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1392 u92 92),Z4799,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2348,Z5565,Z2348,Z2348⟩,⟨Z3177,Z6710,Z3177,Z3177⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4258 u86 86),(R (R Z7781 u40 40) u104 104),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4965,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),(R Z5728 u96 96),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3293 127),(R (R Z6912 u82 82) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z888 u20 20),Z4417,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1892,Z5051,Z1892,Z1892⟩,⟨Z2777,Z5979,Z2777,Z2777⟩,⟨Z3538,(R Z7066 u74 74),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3555,(R Z7097 u74 74),(R u1 Z6 1)⟩,⟨(R Z941 u20 20),(R Z4428 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1899,Z5056,Z1899,Z1899⟩,⟨Z2787,(R (R Z6003 u40 40) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u84 Z179 84),Z3746,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u84 Z179 84)⟩,⟨Z1236,Z4630,Z1236,Z1236⟩,⟨(R u106 Z2116 106),(R Z5415 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2992,Z6410,Z2992,Z2992⟩⟩,⟨⟨(R u88 Z391 88),Z3990,Z7597,(R u88 Z391 88)⟩,⟨(R u28 Z1400 28),Z4816,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2369 u42 42),Z5577,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3198,(R Z6726 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4270 u86 86) u96 96),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4971,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),(R Z5743 u96 96),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,(R Z6927 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R (R Z7142 u74 74) u116 116),(R u65 Z29 65)⟩,⟨Z1045,Z4482,Z1045,Z1045⟩,⟨Z1931,(R Z5335 u86 86),Z1931,Z1931⟩,⟨(R u63 Z2821 63),(R Z6082 u108 108),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,Z7296,(R u65 Z227 65)⟩,⟨Z1283,Z4692,Z1283,Z1283⟩,⟨Z2197,Z5471,Z2197,Z2197⟩,⟨Z3018,(R (R Z6508 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4032,(R (R Z7705 u40 40) u104 104),(R (R Z481 u14 14) u42 42)⟩,⟨Z1469,(R Z4850 u96 96),Z1469,Z1469⟩,⟨(R u78 Z2390 78),(R Z5605 u96 96),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3221,(R (R Z6759 u82 82) u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z728 15),(R Z4308 u86 86),(R (R Z7829 u40 40) u104 104),(R u15 Z728 15)⟩,⟨Z1770,(R Z4991 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2598 49),Z5766,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,Z6986,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R Z7192 u82 82),(R u65 Z62 65)⟩,⟨Z1084,(R Z4536 u96 96),Z1084,Z1084⟩,⟨Z1960,(R Z5359 u86 86),Z1960,Z1960⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6158 u74 74) u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u78 Z284 78),Z3832,(R (R Z7382 u40 40) u104 104),(R u78 Z284 78)⟩,⟨(R u28 Z1302 28),Z4732,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2249,Z5527,Z2249,Z2249⟩,⟨(R u28 Z3081 28),Z6594,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u79 Z551 79),Z4075,(R Z7731 u116 116),(R u79 Z551 79)⟩,⟨Z1501,Z4892,Z1501,Z1501⟩,⟨(R Z2478 u40 40),(R Z5654 u96 96),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3248 127),(R (R Z6856 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4352,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1813,Z5013,Z1813,Z1813⟩,⟨(R Z2672 u20 20),Z5814,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3420,Z7012,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,(R Z7226 u82 82),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),Z4576,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2024 u104 104),(R Z5381 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3878,(R (R Z7461 u40 40) u104 104),(R u79 Z340 79)⟩,⟨(R u28 Z1349 28),(R Z4785 u86 86),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2316,Z5547,Z2316,Z2316⟩,⟨(R u63 Z3140 63),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z4107,(R Z7759 u108 108),(R (R (R Z615 u74 74) u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4949 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),(R Z5711 u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),(R (R Z6896 u74 74) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4400,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1843 u40 40),Z5034,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2753,Z5869,Z2753,Z2753⟩,⟨Z3506,(R (R Z7040 u74 74) u82 82),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3585,(R (R Z7102 u74 74) u108 108),(R u1 Z12 1)⟩,⟨(R u84 Z951 84),Z4448,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1906,(R Z5318 u86 86),Z1906,Z1906⟩,⟨Z2796,Z6022,Z2796,Z2796⟩⟩,⟨⟨(R u84 Z184 84),Z3758,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u84 Z184 84)⟩,⟨Z1248,Z4638,Z1248,Z1248⟩,⟨(R u106 Z2170 106),Z5421,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2998,(R (R Z6422 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨Z406,Z3998,(R (R Z7616 u40 40) u104 104),Z406⟩,⟨(R u28 Z1407 28),Z4821,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u78 Z2378 78),Z5581,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3202,(R Z6738 u74 74),Z3202,Z3202⟩⟩,⟨⟨(R u78 Z707 78),(R Z4278 u86 86),(R Z7808 u108 108),(R u78 Z707 78)⟩,⟨Z1735,Z4976,Z1735,Z1735⟩,⟨(R u49 Z2548 49),(R Z5749 u96 96),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3325,(R (R Z6939 u40 40) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R (R (R Z7154 u40 40) u74 74) u104 104),(R u65 Z34 65)⟩,⟨Z1063,Z4502,Z1063,Z1063⟩,⟨Z1941,(R Z5339 u86 86),Z1941,Z1941⟩,⟨(R u127 Z2837 127),(R Z6110 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R (R Z7346 u40 40) u104 104),(R u65 Z239 65)⟩,⟨Z1288,Z4702,Z1288,Z1288⟩,⟨Z2214,(R Z5510 u96 96),Z2214,Z2214⟩,⟨(R u63 Z3037 63),(R (R Z6542 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),Z4042,(R (R (R Z7713 u40 40) u104 104) u108 108),(R (R Z485 u14 14) u42 42)⟩,⟨Z1479,Z4862,Z1479,Z1479⟩,⟨(R u78 Z2394 78),Z5613,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3225,Z6782,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z735 15),Z4318,(R Z7840 u116 116),(R u15 Z735 15)⟩,⟨Z1788,Z5000,Z1788,Z1788⟩,⟨(R u113 Z2633 113),Z5777,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3378,Z6992,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3670,(R (R Z7197 u82 82) u108 108),(R u1 Z89 1)⟩,⟨Z1094,(R Z4544 u96 96),Z1094,Z1094⟩,⟨Z1970,(R (R Z5364 u86 86) u96 96),Z1970,Z1970⟩,⟨(R u88 Z2900 88),(R Z6174 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z296 u86 86),Z3847,Z7412,(R Z296 u86 86)⟩,⟨Z1306,Z4739,Z1306,Z1306⟩,⟨Z2259,(R Z5532 u96 96),Z2259,Z2259⟩,⟨(R u28 Z3091 28),(R Z6618 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z562,Z4085,Z7739,Z562⟩,⟨Z1507,Z4900,Z1507,Z1507⟩,⟨(R Z2503 u108 108),(R Z5661 u96 96),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3252 127),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4360,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1818,Z5018,Z1818,Z1818⟩,⟨(R u49 Z2707 49),Z5828,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,(R (R Z7018 u40 40) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z146,Z3718,(R (R Z7245 u82 82) u116 116),Z146⟩,⟨(R u88 Z1159 88),Z4586,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2029,(R Z5388 u86 86),Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R (R Z6267 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3882,(R (R Z7470 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1367,(R Z4789 u86 86),Z1367,Z1367⟩,⟨Z2327,Z5553,Z2327,Z2327⟩,⟨(R u127 Z3154 127),(R (R Z6651 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4114,(R Z7766 u116 116),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4953,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),(R Z5715 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R Z6902 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4408,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5044,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2767,Z5951,Z2767,Z2767⟩,⟨Z3524,(R (R Z7047 u74 74) u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R Z7128 u74 74),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4464,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1918,(R Z5326 u86 86),Z1918,Z1918⟩,⟨(R Z2803 u86 86),Z6042,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z194,Z3762,(R (R Z7280 u82 82) u116 116),Z194⟩,⟨Z1264,Z4648,Z1264,Z1264⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5441,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u106 Z3005 106),Z6434,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z429,(R Z4008 u96 96),(R Z7630 u116 116),Z429⟩,⟨(R u28 (R Z1420 u20 20) 28),Z4825,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2382,Z5585,Z2382,Z2382⟩,⟨Z3211,(R Z6746 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z717 78),(R Z4290 u86 86),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u78 Z717 78)⟩,⟨Z1750,Z4981,Z1750,Z1750⟩,⟨(R u113 Z2572 113),Z5753,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3335,Z6944,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R (R (R Z7164 u74 74) u108 108) u116 116),(R u1 Z38 1)⟩,⟨(R Z1070 u86 86),(R Z4516 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1947 u40 40),(R Z5348 u86 86),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u127 Z2849 127),(R Z6131 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z263,Z3814,(R (R Z7363 u40 40) u104 104),Z263⟩,⟨(R u28 Z1292 28),Z4712,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2235,Z5517,Z2235,Z2235⟩,⟨(R u127 Z3051 127),Z6562,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4058 u86 86),(R (R Z7717 u40 40) u104 104),(R u15 Z518 15)⟩,⟨Z1490,Z4866,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5621,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3229,Z6817,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z743 79),(R Z4328 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1797,(R Z5004 u96 96),Z1797,Z1797⟩,⟨(R Z2645 u116 116),Z5784,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3395,Z6997,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z113,Z3680,(R Z7217 u82 82),Z113⟩,⟨(R Z1098 u24 24),(R Z4552 u96 96),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R Z1974 u104 104),(R (R Z5371 u86 86) u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6198 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3860,(R Z7439 u108 108),(R u15 Z308 15)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u92 92),Z4743,(R (R (R Z1335 u74 74) u82 82) u92 92),(R (R (R Z1335 u74 74) u82 82) u92 92)⟩,⟨(R Z2263 u42 42),(R Z5537 u96 96),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z6631 u40 40) u104 104),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u28 Z579 28),Z4090,Z7744,(R u28 Z579 28)⟩,⟨Z1515,(R Z4940 u86 86),Z1515,Z1515⟩,⟨(R u49 Z2510 49),Z5671,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3256 127),(R Z6881 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4374,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1826,Z5023,Z1826,Z1826⟩,⟨(R u113 Z2732 113),Z5855,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3489,(R Z7024 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3725,(R (R (R Z7250 u40 40) u82 82) u104 104),(R Z164 u20 20)⟩,⟨Z1168,Z4606,Z1168,Z1168⟩,⟨(R Z2104 u42 42),(R Z5396 u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2966,Z6318,Z2966,Z2966⟩⟩,⟨⟨(R Z374 u24 24),Z3915,Z7477,(R Z374 u24 24)⟩,⟨(R Z1388 u92 92),(R Z4796 u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2344,Z5557,Z2344,Z2344⟩,⟨(R u127 Z3165 127),(R Z6686 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4254 u86 86),(R (R (R Z7777 u40 40) u104 104) u108 108),(R u15 Z634 15)⟩,⟨Z1659,Z4962,Z1659,Z1659⟩,⟨(R u113 Z2535 113),(R Z5722 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3274 63),(R Z6908 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z885 u20 20),Z4414,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1871,Z5048,Z1871,Z1871⟩,⟨Z2774,(R Z5962 u82 82),Z2774,Z2774⟩,⟨Z3531,(R Z7055 u74 74),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R (R Z7134 u74 74) u116 116),(R u65 Z25 65)⟩,⟨Z1031,(R Z4472 u96 96),Z1031,Z1031⟩,⟨Z1923,(R Z5330 u86 86),Z1923,Z1923⟩,⟨(R u63 Z2808 63),Z6070,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3767,(R (R Z7290 u82 82) u116 116),(R u1 Z213 1)⟩,⟨Z1274,Z4680,Z1274,Z1274⟩,⟨Z2189,(R Z5462 u96 96),Z2189,Z2189⟩,⟨Z3009,Z6446,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z450 65),Z4018,Z7695,(R u65 Z450 65)⟩,⟨Z1454,(R Z4838 u96 96),Z1454,Z1454⟩,⟨(R u106 Z2386 106),(R Z5599 u96 96),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3216,(R Z6753 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u78 Z721 78),(R Z4300 u86 86),(R (R (R Z7825 u40 40) u104 104) u108 108),(R u78 Z721 78)⟩,⟨(R u106 Z1755 106),Z4987,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2594,Z5759,Z2594,Z2594⟩,⟨Z3352,(R Z6966 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R (R (R Z7181 u40 40) u82 82) u104 104),(R u1 Z42 1)⟩,⟨Z1075,(R Z4524 u96 96),Z1075,Z1075⟩,⟨Z1956,(R (R Z5352 u86 86) u96 96),Z1956,Z1956⟩,⟨Z2859,(R (R (R Z6143 u40 40) u74 74) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z272 u14 14),Z3827,(R (R (R Z7378 u40 40) u104 104) u108 108),(R Z272 u14 14)⟩,⟨Z1298,Z4720,Z1298,Z1298⟩,⟨(R Z2240 u108 108),(R Z5521 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z6575 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4068,(R Z7725 u108 108),(R u79 Z543 79)⟩,⟨Z1496,Z4875,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5648,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R (R Z6841 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4338,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R Z5009 u96 96),Z1808,Z1808⟩,⟨Z2668,Z5788,Z2668,Z2668⟩,⟨Z3412,(R (R Z7002 u40 40) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R Z7221 u82 82),(R u65 Z118 65)⟩,⟨Z1129,Z4560,Z1129,Z1129⟩,⟨(R Z1998 u40 40),(R Z5376 u86 86),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2935,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z328 79),Z3873,Z7447,(R u79 Z328 79)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u92 92),Z4748,(R (R (R Z1340 u74 74) u82 82) u92 92),(R (R (R Z1340 u74 74) u82 82) u92 92)⟩,⟨Z2295,(R Z5541 u96 96),Z2295,Z2295⟩,⟨Z3124,(R (R Z6638 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z587,Z4102,(R (R (R Z7751 u40 40) u104 104) u116 116),Z587⟩,⟨(R u78 Z1536 78),(R Z4944 u86 86),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u49 Z2518 49),Z5704,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R Z6888 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z789 79),Z4384,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1833,Z5027,Z1833,Z1833⟩,⟨(R u113 Z2743 113),Z5860,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3496,Z7032,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3733,(R Z7255 u82 82),(R u84 Z173 84)⟩,⟨(R u88 Z1218 88),Z4618,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2110 106),(R Z5411 u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2988 u42 42),Z6334,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3971,Z7584,(R (R Z378 u24 24) u40 40)⟩,⟨Z1393,Z4803,Z1393,Z1393⟩,⟨Z2350,Z5573,Z2350,Z2350⟩,⟨Z3186,(R Z6713 u74 74),Z3186,Z3186⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4259 u86 86),(R (R Z7788 u108 108) u116 116),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4966,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R Z5730 u96 96),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z889,Z4418,Z889,Z889⟩,⟨Z1893,Z5052,Z1893,Z1893⟩,⟨Z2778,Z5990,Z2778,Z2778⟩,⟨Z3540,(R Z7072 u74 74),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3560,(R Z7098 u74 74),(R u1 Z7 1)⟩,⟨(R u84 Z948 84),Z4432,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1900,(R Z5313 u86 86),Z1900,Z1900⟩,⟨Z2790,Z6006,Z2790,Z2790⟩⟩,⟨⟨(R u84 Z181 84),Z3747,(R Z7266 u82 82),(R u84 Z181 84)⟩,⟨Z1239,Z4632,Z1239,Z1239⟩,⟨Z2135,(R Z5416 u86 86),Z2135,Z2135⟩,⟨(R u106 Z2994 106),Z6411,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u88 Z393 88),Z3992,Z7599,(R u88 Z393 88)⟩,⟨(R u28 Z1401 28),Z4817,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2370 u14 14) u42 42),Z5578,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3199,(R (R Z6731 u74 74) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4272 u86 86) u96 96),(R (R Z7801 u40 40) u104 104),(R u79 Z660 79)⟩,⟨Z1712,Z4973,Z1712,Z1712⟩,⟨(R u49 Z2545 49),(R Z5746 u96 96),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,Z6930,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R (R (R Z7145 u40 40) u74 74) u104 104),(R u65 Z30 65)⟩,⟨Z1046,Z4494,Z1046,Z1046⟩,⟨Z1932,(R Z5336 u86 86),Z1932,Z1932⟩,⟨(R u63 Z2824 63),(R Z6090 u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R (R Z7300 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1285,Z4694,Z1285,Z1285⟩,⟨Z2210,Z5472,Z2210,Z2210⟩,⟨(R u63 Z3024 63),(R Z6522 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),Z4034,Z7706,(R (R Z482 u14 14) u42 42)⟩,⟨Z1470,(R Z4855 u96 96),Z1470,Z1470⟩,⟨(R u106 Z2391 106),(R Z5606 u96 96),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3222,(R Z6762 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z730 15),(R Z4310 u86 86),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u15 Z730 15)⟩,⟨Z1782,Z4992,Z1782,Z1782⟩,⟨(R u49 Z2609 49),Z5767,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3372,(R Z6987 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3665,(R Z7193 u82 82),(R u65 Z65 65)⟩,⟨Z1085,(R Z4538 u96 96),Z1085,Z1085⟩,⟨Z1967,(R Z5360 u86 86),Z1967,Z1967⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6159 u74 74) u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z286,Z3837,(R (R Z7389 u108 108) u116 116),Z286⟩,⟨(R u28 Z1303 28),(R Z4735 u86 86),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2250,Z5528,Z2250,Z2250⟩,⟨Z3085,Z6598,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z555 79),(R Z4078 u96 96),Z7733,(R u79 Z555 79)⟩,⟨Z1502,Z4894,Z1502,Z1502⟩,⟨(R Z2479 u40 40),(R Z5655 u96 96),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3249 127),(R (R Z6863 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4354,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1814,Z5015,Z1814,Z1814⟩,⟨(R Z2673 u20 20),Z5816,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3434,Z7014,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,(R Z7238 u82 82),(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),Z4578,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2025 u104 104),(R Z5384 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6226 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3879,Z7467,(R u79 Z341 79)⟩,⟨Z1355,(R Z4786 u86 86),Z1355,Z1355⟩,⟨Z2318,Z5548,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R (R Z6646 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4108,(R (R Z7760 u108 108) u116 116),(R (R Z616 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4950 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),(R Z5712 u96 96),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R (R Z6898 u74 74) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4402,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1848,Z5035,Z1848,Z1848⟩,⟨Z2756,Z5871,Z2756,Z2756⟩,⟨Z3517,(R (R Z7043 u74 74) u82 82),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R (R Z7104 u74 74) u116 116),(R u1 Z18 1)⟩,⟨(R u84 Z952 84),Z4456,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1911,(R Z5319 u86 86),Z1911,Z1911⟩,⟨Z2800,Z6026,Z2800,Z2800⟩⟩,⟨⟨(R u84 Z186 84),Z3759,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u84 Z186 84)⟩,⟨Z1254,Z4640,Z1254,Z1254⟩,⟨(R u106 Z2179 106),Z5429,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3001 106),(R (R Z6423 u40 40) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u1 Z414 1),Z4000,(R (R Z7617 u40 40) u104 104),(R u1 Z414 1)⟩,⟨(R u28 Z1410 28),Z4822,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u106 Z2379 106),Z5582,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3208,(R Z6739 u74 74),Z3208,Z3208⟩⟩,⟨⟨(R u78 Z711 78),(R Z4280 u86 86),(R Z7810 u108 108),(R u78 Z711 78)⟩,⟨(R Z1736 u42 42),Z4977,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2549 49),(R Z5750 u96 96),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,Z6940,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R (R (R (R Z7155 u40 40) u74 74) u104 104) u116 116),Z35⟩,⟨Z1064,Z4508,Z1064,Z1064⟩,⟨Z1942,(R (R Z5341 u86 86) u96 96),Z1942,Z1942⟩,⟨(R u127 Z2840 127),(R Z6118 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z244,Z3810,Z7349,Z244⟩,⟨(R u28 Z1289 28),Z4704,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2215,Z5511,Z2215,Z2215⟩,⟨(R u127 Z3045 127),(R (R Z6543 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z512,Z4046,(R (R Z7714 u40 40) u104 104),Z512⟩,⟨Z1480,Z4863,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5615,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3226,(R (R Z6786 u40 40) u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z739 15),Z4320,(R Z7844 u108 108),(R u15 Z739 15)⟩,⟨Z1789,Z5001,Z1789,Z1789⟩,⟨(R u113 Z2634 113),Z5778,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3380,Z6993,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R (R Z7199 u82 82) u116 116),(R u1 Z91 1)⟩,⟨Z1095,(R Z4546 u96 96),Z1095,Z1095⟩,⟨(R Z1971 u104 104),(R (R Z5365 u86 86) u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6182 u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z300,Z3848,(R (R Z7416 u40 40) u104 104),Z300⟩,⟨Z1307,(R Z4740 u96 96),Z1307,Z1307⟩,⟨Z2260,(R Z5533 u96 96),Z2260,Z2260⟩,⟨Z3092,Z6622,Z3092,Z3092⟩⟩,⟨⟨Z565,Z4086,(R (R Z7741 u40 40) u104 104),Z565⟩,⟨Z1509,(R Z4937 u86 86),Z1509,Z1509⟩,⟨(R Z2504 u104 104),(R Z5662 u96 96),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3253 127),(R (R Z6867 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4362,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1820,Z5019,Z1820,Z1820⟩,⟨(R u49 Z2719 49),Z5829,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z152,Z3719,(R Z7246 u82 82),Z152⟩,⟨(R u88 Z1161 88),Z4588,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2083,(R Z5389 u86 86),Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6298,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,Z3885,(R (R (R Z7471 u40 40) u104 104) u116 116),Z349⟩,⟨Z1381,(R Z4790 u86 86),Z1381,Z1381⟩,⟨Z2338,Z5554,Z2338,Z2338⟩,⟨(R u127 Z3162 127),Z6670,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4116,(R (R Z7769 u40 40) u104 104),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4955 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),(R Z5716 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R Z6904 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4410,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5045,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2768,Z5954,Z2768,Z2768⟩,⟨Z3525,(R (R (R Z7048 u74 74) u82 82) u108 108),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R Z7129 u74 74),(R u65 Z22 65)⟩,⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),Z4466,(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨Z1919,(R Z5327 u86 86),Z1919,Z1919⟩,⟨(R Z2804 u86 86),Z6050,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u1 Z200 1),Z3763,(R (R (R Z7284 u82 82) u108 108) u116 116),(R u1 Z200 1)⟩,⟨Z1265,Z4674,Z1265,Z1265⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z5454 u96 96),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z3006,(R Z6438 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z446 65),Z4010,Z7688,(R u65 Z446 65)⟩,⟨Z1447,(R Z4827 u96 96),Z1447,Z1447⟩,⟨(R u78 Z2383 78),Z5586,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3212,(R Z6747 u74 74),Z3212,Z3212⟩⟩,⟨⟨(R u78 (R Z718 u74 74) 78),(R Z4294 u86 86),(R (R Z7822 u40 40) u104 104),(R u78 (R Z718 u74 74) 78)⟩,⟨Z1751,Z4982,Z1751,Z1751⟩,⟨(R u113 Z2573 113),Z5755,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3341,Z6961,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R (R Z7165 u74 74) u108 108),(R u1 Z39 1)⟩,⟨(R Z1071 u86 86),(R Z4518 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z1948 u40 40),(R Z5349 u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2850 127),(R Z6134 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z268 u14 14),Z3817,(R Z7365 u108 108),(R Z268 u14 14)⟩,⟨Z1293,Z4714,Z1293,Z1293⟩,⟨(R Z2236 u108 108),Z5518,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3056 127),Z6566,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4060 u86 86),Z7719,(R u15 Z519 15)⟩,⟨Z1491,Z4867,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5623,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3234 63),(R (R Z6832 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4330,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1798,(R Z5006 u96 96),Z1798,Z1798⟩,⟨Z2652,Z5785,Z2652,Z2652⟩,⟨Z3397,(R Z6998 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3682,(R Z7218 u82 82),(R u65 Z115 65)⟩,⟨(R Z1099 u24 24),Z4554,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z1975,(R (R Z5372 u86 86) u96 96),Z1975,Z1975⟩,⟨(R u49 Z2927 49),(R Z6202 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3861,Z7442,(R u15 Z309 15)⟩,⟨(R (R Z1336 u82 82) u92 92),Z4745,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R Z2264 u42 42),(R Z5538 u96 96),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z6634 u40 40) u104 104) u108 108),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z580,Z4092,Z7746,Z580⟩,⟨Z1518,(R (R Z4941 u86 86) u96 96),Z1518,Z1518⟩,⟨(R u49 Z2511 49),Z5679,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3257 127),(R (R Z6884 u74 74) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4376,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1827,Z5024,Z1827,Z1827⟩,⟨(R u113 Z2733 113),Z5857,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3491,Z7025,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3726,(R Z7251 u82 82),(R Z165 u20 20)⟩,⟨Z1181,Z4608,Z1181,Z1181⟩,⟨(R Z2105 u42 42),(R Z5404 u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2972,(R (R Z6322 u40 40) u104 104),Z2972,Z2972⟩⟩,⟨⟨(R Z375 u40 40),Z3918,(R Z7481 u108 108),(R Z375 u40 40)⟩,⟨(R Z1389 u92 92),(R Z4797 u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2345,Z5558,Z2345,Z2345⟩,⟨(R u127 Z3166 127),(R Z6702 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4256 u86 86),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4963,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R Z5723 u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z886 u20 20),Z4415,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1873,Z5049,Z1873,Z1873⟩,⟨Z2775,Z5970,Z2775,Z2775⟩,⟨Z3534,(R Z7058 u74 74),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R Z7135 u74 74),(R u65 Z26 65)⟩,⟨Z1032,Z4474,Z1032,Z1032⟩,⟨Z1924,(R Z5331 u86 86),Z1924,Z1924⟩,⟨(R u63 Z2811 63),(R (R Z6074 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R (R Z7291 u82 82) u116 116),(R u65 Z221 65)⟩,⟨Z1277,Z4682,Z1277,Z1277⟩,⟨Z2191,Z5464,Z2191,Z2191⟩,⟨(R u106 Z3010 106),Z6494,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4020,Z7697,(R u65 Z452 65)⟩,⟨Z1464,Z4839,Z1464,Z1464⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z5600 u96 96),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨Z3217,(R Z6754 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u78 (R Z722 u74 74) 78),(R Z4302 u86 86),(R (R (R Z7826 u40 40) u104 104) u108 108),(R u78 (R Z722 u74 74) 78)⟩,⟨(R u106 Z1756 106),Z4988,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2595 49),Z5760,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3353,(R Z6968 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3652,(R (R Z7185 u82 82) u116 116),(R u1 Z43 1)⟩,⟨Z1081,(R Z4530 u96 96),Z1081,Z1081⟩,⟨Z1957,(R Z5353 u86 86),Z1957,Z1957⟩,⟨Z2860,(R (R (R Z6144 u40 40) u74 74) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u78 Z275 78),Z3829,(R (R Z7379 u40 40) u104 104),(R u78 Z275 78)⟩,⟨(R u28 Z1299 28),Z4726,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2241,Z5522,Z2241,Z2241⟩,⟨(R u127 Z3063 127),Z6578,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4070,(R Z7726 u108 108),(R u79 Z544 79)⟩,⟨Z1497,Z4878,Z1497,Z1497⟩,⟨Z2454,Z5650,Z2454,Z2454⟩,⟨(R u63 Z3241 63),Z6846,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4340,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1810,(R Z5010 u96 96),Z1810,Z1810⟩,⟨(R Z2669 u20 20),Z5803,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3413,Z7007,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,(R (R Z7222 u82 82) u108 108),(R u65 Z126 65)⟩,⟨Z1142,Z4568,Z1142,Z1142⟩,⟨(R Z2001 u40 40),(R Z5378 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2940 113),(R Z6210 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3874,Z7451,(R u79 Z331 79)⟩,⟨Z1341,Z4749,Z1341,Z1341⟩,⟨Z2300,Z5542,Z2300,Z2300⟩,⟨(R u63 Z3127 63),(R (R Z6639 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z612 u74 74) u92 92),Z4104,(R (R Z7752 u40 40) u104 104),(R (R Z612 u74 74) u92 92)⟩,⟨(R u78 Z1545 78),(R Z4946 u86 86),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u49 Z2524 49),Z5707,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R Z6891 u74 74),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z791 79),Z4386,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1834,Z5028,Z1834,Z1834⟩,⟨(R u113 Z2744 113),Z5862,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3498,(R Z7034 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3735,(R Z7257 u82 82),(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4620,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2112 106),(R Z5412 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2989 u42 42),(R Z6338 u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3974,Z7587,(R (R Z379 u24 24) u40 40)⟩,⟨(R u28 Z1395 28),Z4813,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2351,Z5574,Z2351,Z2351⟩,⟨Z3194,(R Z6714 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),(R Z4260 u86 86),(R Z7789 u108 108),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4968 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,(R Z5731 u96 96),Z2541,Z2541⟩,⟨(R u127 Z3296 127),(R Z6915 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z917,Z4419,Z917,Z917⟩,⟨Z1894,Z5053,Z1894,Z1894⟩,⟨Z2779,Z5994,Z2779,Z2779⟩,⟨Z3542,(R (R (R Z7075 u40 40) u74 74) u104 104),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35759 ok35759)
