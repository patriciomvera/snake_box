import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s37983 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375457) (lf 882803388063301644) (lf 90117)) (node (lf 11142328850567594852390) (lf 138552156643452) (lf 12348686378) (lf 11142328850567594852390)) (node (lf 1089990970954113218) (lf 981897974504865832) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2007157) (lf 122605478903828) (lf 2007157) (lf 2007157))) (node (node (lf 15944059559947) (lf 783715955024183312) (lf 747678907372978196) (lf 15944059559947)) (node (lf 7010591510958326464662) (lf 7379481334988652527632) (lf 118760813297738) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 1135019268364009524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 860285396503117862) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 98966046916740) (lf 107215269134376) (lf 8560280123490093989908) (lf 98966046916740)) (node (lf 1614019) (lf 8855446040869469945872) (lf 990910678565617734) (lf 1614019)) (node (lf 1876131) (lf 981890279936835648) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 945863686705791044) (lf 3285391) (lf 3285391))) (node (node (lf 1564827) (lf 1080963977066709046) (lf 7248412708) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 8265105201110486532124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 9298167932724164952142) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 115455969452114) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3195245) (lf 909834881834975244) (lf 1335435)) (node (lf 1466419) (lf 1008923977362178134) (lf 1044946171204288554) (lf 1466419)) (node (lf 1531274456344330260) (lf 1135030259721961512) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 138554908754100) (lf 1004418175557320724) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 13892722831) (lf 927848735286345744) (lf 7305712375291212873748) (lf 13892722831)) (node (lf 11585104751532957909034) (lf 8264952072126085890064) (lf 1044956072177893468) (lf 11585104751532957909034)) (node (lf 139103322218715) (lf 1080962874669400116) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056887) (lf 105014501408806) (lf 1056887) (lf 1056887))) (node (node (lf 270357) (lf 131952334995496) (lf 12348375076) (lf 270357)) (node (lf 1630279) (lf 1134992876326158364) (lf 1044953874362597450) (lf 1630279)) (node (lf 7852630117) (lf 8265069196502723313736) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 909835982755938374) (lf 3457297) (lf 3457297))) (node (node (lf 4362346513) (lf 1008913531397734458) (lf 801731996492840998) (lf 4362346513)) (node (lf 13758972100) (lf 1008901980485435432) (lf 13758972100) (lf 13758972100)) (node (lf 7584211023) (lf 9298239996915272777818) (lf 7584211023) (lf 7584211023)) (node (lf 3293509) (lf 122610311331932) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13154549893) (lf 3449251) (lf 120952453726220) (lf 13154549893)) (node (lf 8929061901273685835922) (lf 123158389522528) (lf 118759605289010) (lf 8929061901273685835922)) (node (lf 9076798002144061571270) (lf 1135019267961356334) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 105015306240036) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 810737553593761820) (lf 882786896194338836) (lf 3422724115)) (node (lf 12953493661) (lf 8265006115321614434320) (lf 8117477227315245695044) (lf 12953493661)) (node (lf 794719) (lf 8265042167208377647162) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 127550328922154) (lf 2056415) (lf 2056415))) (node (node (lf 8043618171440365453450) (lf 1008901984982138926) (lf 108863999754276) (lf 8043618171440365453450)) (node (lf 8486430125394151096454) (lf 7084387479601361141788) (lf 1099005860212703312) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 1135017065582624840) (lf 16040927463) (lf 16040927463)) (node (lf 3440927) (lf 1004418179181199434) (lf 3440927) (lf 3440927))) (node (node (lf 10773132748219717271556) (lf 105564055994432) (lf 1044936279760633894) (lf 10773132748219717271556)) (node (lf 999912930287337614) (lf 1135007169977434152) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1974385) (lf 105013292728332) (lf 1974385) (lf 1974385)) (node (lf 3440975) (lf 118757188075532) (lf 3440975) (lf 3440975)))) (node (node (node (lf 335877) (lf 3539327) (lf 81366679322644) (lf 335877)) (node (lf 16443187381) (lf 8264843985735028801552) (lf 9003056040948131495986) (lf 16443187381)) (node (lf 67626072694859) (lf 8855301945472603127860) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255332443) (lf 115461539381284) (lf 8255332443) (lf 8255332443))) (node (node (lf 3556941843) (lf 1008913529384468508) (lf 9002920916466635718676) (lf 3556941843)) (node (lf 1564847) (lf 1080976070419546128) (lf 9003002007648207601732) (lf 1564847)) (node (lf 141302345474209) (lf 963882483328925760) (lf 141302345474209) (lf 141302345474209)) (node (lf 8657969217) (lf 12819300432) (lf 8657969217) (lf 8657969217))) (node (node (lf 270359) (lf 1008905283517022260) (lf 107759387836452) (lf 270359)) (node (lf 128107668906183) (lf 900805695434719260) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129453998121) (lf 123158993502304) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195179) (lf 120952655151184) (lf 3195179) (lf 3195179))) (node (node (lf 819750800901554310) (lf 109964249989192) (lf 9002956955159259398182) (lf 819750800901554310)) (node (lf 12396716465226540187664) (lf 112163608395816) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7986913395) (lf 12818448396) (lf 7986913395) (lf 7986913395)) (node (lf 3490133) (lf 134148203511820) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155659) (lf 3490145) (lf 1098976173398310924) (lf 155659)) (node (lf 16040452263) (lf 981897979403911246) (lf 127555697705002) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 1135020364117164072) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329415221) (lf 1004400583371014164) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1206980094371930122) (lf 810727102260609040) (lf 747678909252026388) (lf 1206980094371930122)) (node (lf 9076653868811560468630) (lf 8264925050528321617936) (lf 14497022032) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 8855364995867386429492) (lf 6510321755) (lf 6510321755)) (node (lf 14020102025499227553884) (lf 882796792805621798) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 188435) (lf 13690535971) (lf 9003056024455457079316) (lf 188435)) (node (lf 1613893) (lf 1134986279257047056) (lf 990900776921169990) (lf 1613893)) (node (lf 1892515) (lf 9298167925027583557696) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 122610043617348) (lf 3350935) (lf 3350935))) (node (node (lf 1826967) (lf 1135014320695902262) (lf 1044950569250865188) (lf 1826967)) (node (lf 129207314784459) (lf 981870488727535644) (lf 129207314784459) (lf 129207314784459)) (node (lf 7181262891) (lf 8265123247394833252438) (lf 7181262891) (lf 7181262891)) (node (lf 3522875) (lf 1099000918718709842) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3342701) (lf 107759387836428) (lf 1089541)) (node (lf 63225878470707) (lf 1135024766928781398) (lf 127550328799274) (lf 63225878470707)) (node (lf 12618104422856248672326) (lf 810743598491795502) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023543) (lf 990873288258060308) (lf 2023543) (lf 2023543))) (node (node (lf 13892968591) (lf 981891930814890000) (lf 801722104780570644) (lf 13892968591)) (node (lf 16845856947) (lf 7084369458605781860368) (lf 1099005864776204392) (lf 16845856947)) (node (lf 139103053766813) (lf 918844287360761910) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 1098969576328912934) (lf 1007727) (lf 1007727))) (node (node (lf 3959660571) (lf 138546787147816) (lf 14495858724) (lf 3959660571)) (node (lf 98531217785703672605851654) (lf 8264925057125391384604) (lf 1044946171472969802) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 8043744296414825070664) (lf 7852564517) (lf 7852564517)) (node (lf 3408153) (lf 1004418178912763974) (lf 3408153) (lf 3408153))) (node (node (lf 15100813469) (lf 1135009371618508858) (lf 91264834158630) (lf 15100813469)) (node (lf 1695823) (lf 900818886352863272) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 1135039055815180400) (lf 7449927727) (lf 7449927727)) (node (lf 3227975) (lf 1099005860212703327) (lf 3227975) (lf 3227975)))) (node (node (node (lf 581639) (lf 3219847) (lf 990907372917112844) (lf 581639)) (node (lf 64324987412501) (lf 131954482544752) (lf 1098979476094484530) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 8855446057362144362542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 107764957872164) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10134659219) (lf 837759151358033948) (lf 882786898073387028) (lf 10134659219)) (node (lf 1482909) (lf 918844284810625040) (lf 990899676335702084) (lf 1482909)) (node (lf 1843423) (lf 112162669264954) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 1004411580500721714) (lf 1958111) (lf 1958111))) (node (node (lf 51129237020685) (lf 95668451344430) (lf 14497021988) (lf 51129237020685)) (node (lf 44535120453701) (lf 7600923335263932383260) (lf 9003002015344788996178) (lf 44535120453701)) (node (lf 16040911047) (lf 113263388852302) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 1044946171204460618) (lf 3178789) (lf 3178789))) (node (node (lf 10773348927598900822020) (lf 112163609141320) (lf 7748515307749944885286) (lf 10773348927598900822020)) (node (lf 53331750412361) (lf 1008908577555300392) (lf 53331750412361) (lf 53331750412361)) (node (lf 70926084186217) (lf 6375637004) (lf 70926084186217) (lf 70926084186217)) (node (lf 3178833) (lf 1098959680723648524) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4899282961) (lf 109962102112323) (lf 891794094777729044) (lf 4899282961)) (node (lf 1499191) (lf 810727101253877776) (lf 945863686236028996) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 7600959377255090946100) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 14496292900) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946329093) (lf 1134996726765027356) (lf 1044916484390387732) (lf 1946329093)) (node (lf 1441222253865320480) (lf 8043708236831480463376) (lf 7748542346939895201862) (lf 1441222253865320480)) (node (lf 9445746397716005191840) (lf 112163071918144) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050817) (lf 14967046328) (lf 17249050817) (lf 17249050817))) (node (node (lf 516123) (lf 1135006073083625524) (lf 990900775847247908) (lf 516123)) (node (lf 127556839325892) (lf 981896879422521372) (lf 127556839325892) (lf 127556839325892)) (node (lf 108807751456828358694338600) (lf 138552156323960) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359023) (lf 12818677840) (lf 3359023) (lf 3359023))) (node (node (lf 8486322024707295297670) (lf 113263389204558) (lf 9003001991155533185062) (lf 8486322024707295297670)) (node (lf 6107619411) (lf 1008916274136809512) (lf 6107619411) (lf 6107619411)) (node (lf 7986896947) (lf 14497079308) (lf 7986896947) (lf 7986896947)) (node (lf 3424599) (lf 91264834125836) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 12348686348) (lf 1204357)) (node (lf 1433745) (lf 1080977167783411747) (lf 107757508788266) (lf 1433745)) (node (lf 7852417093) (lf 117655797940264) (lf 7852417093) (lf 7852417093)) (node (lf 8121131061) (lf 1004410478975811604) (lf 8121131061) (lf 8121131061))) (node (node (lf 1140973579) (lf 878304191582781456) (lf 882786895388819476) (lf 1140973579)) (node (lf 105565532897460) (lf 6715425569931664982032) (lf 134152767570000) (lf 105565532897460)) (node (lf 6241869853) (lf 8855401024664405458996) (lf 6241869853) (lf 6241869853)) (node (lf 16980599029) (lf 105014501179430) (lf 16980599029) (lf 16980599029))) (node (node (lf 5838659603) (lf 113260637044776) (lf 101166210138148) (lf 5838659603)) (node (lf 112713432342661) (lf 864776894657396764) (lf 945866977925791818) (lf 112713432342661)) (node (lf 1990819) (lf 927853686846767176) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 107764958199876) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 112162669617210) (lf 14496399396) (lf 1318945)) (node (lf 8634058124478226456770) (lf 1080949680529866780) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930667) (lf 8855446079352376918102) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440961) (lf 127558315868264) (lf 3440961) (lf 3440961)))) (node (node (node (lf 565253) (lf 3482023) (lf 108858899480588) (lf 565253)) (node (lf 100617462112403) (lf 1080983770423492698) (lf 127557845188650) (lf 100617462112403)) (node (lf 119311441748167) (lf 864786794020339758) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 81371108990996) (lf 8121147447) (lf 8121147447))) (node (node (lf 44531361898509) (lf 1134996725959720976) (lf 945857086750343188) (lf 44531361898509)) (node (lf 16980123835) (lf 918836588229115920) (lf 972886384317087812) (lf 16980123835)) (node (lf 139103053652125) (lf 8265069186607118663734) (lf 139103053652125) (lf 139103053652125)) (node (lf 115457138689183988937637950) (lf 107764957872170) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107389979) (lf 837765199141748782) (lf 882803388063301668) (lf 6107389979)) (node (lf 127007486189767) (lf 7379508363183486566428) (lf 1098993765584617552) (lf 127007486189767)) (node (lf 16443547845) (lf 8855419050058031251528) (lf 16443547845) (lf 16443547845)) (node (lf 3244315) (lf 1004423676470984774) (lf 3244315) (lf 3244315))) (node (node (lf 1008911880453062800) (lf 112163072270400) (lf 801731998506172454) (lf 1008911880453062800)) (node (lf 100949364644900102929465358) (lf 981883680853491752) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 12819300447) (lf 16175194319) (lf 16175194319)) (node (lf 3162443) (lf 81366679191564) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 127557845188620) (lf 11208417415)) (node (lf 1387172460461588500) (lf 138551552344184) (lf 9002902918560800620594) (lf 1387172460461588500)) (node (lf 15034163414) (lf 7084387492795500675124) (lf 15034163414) (lf 15034163414)) (node (lf 1693419988264583272) (lf 108858027065380) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013723795) (lf 112163273539612) (lf 972886381095862292) (lf 12013723795)) (node (lf 1135012671697354908) (lf 8265042144118633463824) (lf 972892981386952772) (lf 1135012671697354908)) (node (lf 1843297) (lf 918844288031850560) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 1004423675128807474) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361557) (lf 878304193998700596) (lf 134152767569956) (lf 10537361557)) (node (lf 5436416071) (lf 8855301932278463594524) (lf 120960775454812) (lf 5436416071)) (node (lf 15503777959) (lf 1080981572004216918) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 1098989367538212938) (lf 3326245) (lf 3326245))) (node (node (lf 56628540153895) (lf 963880284506996808) (lf 891803991053746214) (lf 56628540153895)) (node (lf 53331750412305) (lf 112163071459368) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 97862910623756) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3293521) (lf 12348325900) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1812045835) (lf 119859854393379) (lf 118757188206612) (lf 1812045835)) (node (lf 11437512784544503480342) (lf 112159850037264) (lf 107764488437828) (lf 11437512784544503480342)) (node (lf 121510733439131) (lf 900818889574252596) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 122610311200804) (lf 16846315739) (lf 16846315739))) (node (node (lf 434197) (lf 98966985670696) (lf 8117513229723985657876) (lf 434197)) (node (lf 1581217) (lf 9298086833846011674640) (lf 118760544010310) (lf 1581217)) (node (lf 876645) (lf 8265069192104676802624) (lf 876645) (lf 876645)) (node (lf 1157563658807279808) (lf 14966784108) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 86441664369572614215221262) (lf 864791194952532022) (lf 118760812396580) (lf 86441664369572614215221262)) (node (lf 1663051) (lf 1135019266753396764) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461640) (lf 963883578008715342) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522863) (lf 134153237332048) (lf 3522863) (lf 3522863))) (node (node (lf 7046766629) (lf 119860458971226) (lf 101167015542826) (lf 7046766629)) (node (lf 63228026216531) (lf 113263388508200) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 120952655151116) (lf 16443662547) (lf 16443662547)) (node (lf 3391835) (lf 97859890659340) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 127555697704972) (lf 1204359)) (node (lf 1974465) (lf 1135020366734786638) (lf 909835981346619434) (lf 1974465)) (node (lf 6241689621) (lf 119854821228584) (lf 6241689621) (lf 6241689621)) (node (lf 139104664576181) (lf 105013293219860) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5301985295) (lf 900827137522073616) (lf 81371108556820) (lf 5301985295)) (node (lf 1531963) (lf 918833289694183440) (lf 120960776077404) (lf 1531963)) (node (lf 68725987057693) (lf 981883682867068980) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050845) (lf 990896932522786854) (lf 17249050845) (lf 17249050845))) (node (node (lf 12282159239) (lf 123151745089571) (lf 990883183660941348) (lf 12282159239)) (node (lf 918844288368394372) (lf 963856087935942684) (lf 1098989367538090058) (lf 918844288368394372)) (node (lf 7315726437) (lf 1080976074177642568) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 1098986074036666436) (lf 3244301) (lf 3244301))) (node (node (lf 6509830173) (lf 963877535123947578) (lf 1098999263142838308) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 900815587817930792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441600868458) (lf 8855446081551400173658) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3547567) (lf 134154915053663) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3252619) (lf 1044946171204288524) (lf 2483200005)) (node (lf 6863008549520194945170) (lf 1135026965952036954) (lf 1099005860212703274) (lf 6863008549520194945170)) (node (lf 119311441649815) (lf 8855337970971087274030) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 105014500835364) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035389081661512728588) (lf 85766403588124) (lf 101165002752020) (lf 10035389081661512728588)) (node (lf 1532061) (lf 918839886764048400) (lf 9002902928456405270596) (lf 1532061)) (node (lf 9298167940976811278492) (lf 8265006138411358617658) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2105567) (lf 14497079338) (lf 2105567) (lf 2105567))) (node (node (lf 14698127515) (lf 963865988708352046) (lf 1044932977064558628) (lf 14698127515)) (node (lf 127008023109831) (lf 8264952078723155656732) (lf 1044956066809086032) (lf 127008023109831)) (node (lf 7047274535) (lf 1008916275747618888) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 1098987168514957382) (lf 3490077) (lf 3490077))) (node (node (lf 352291) (lf 981890282822516800) (lf 101166210482214) (lf 352291)) (node (lf 113813078204559) (lf 1135006070465789992) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 122610311200831) (lf 16040911055) (lf 16040911055)) (node (lf 3293515) (lf 891794094777597964) (lf 3293515) (lf 3293515)))) (node (node (node (lf 139271) (lf 3383707) (lf 127550597431308) (lf 139271)) (node (lf 12148170901) (lf 7379400270195359711248) (lf 1044932977064804402) (lf 12148170901)) (node (lf 1794139) (lf 7379562419573154644020) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 5369225252) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161436819) (lf 963877533110681628) (lf 909808493958610964) (lf 14161436819)) (node (lf 516143) (lf 927853683088670736) (lf 990910678431400004) (lf 516143)) (node (lf 106390194929471084095471648) (lf 8855337980866691924032) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034801) (lf 1099000916571226162) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506840682645) (lf 112162266964020) (lf 945863679390810148) (lf 121506840682645)) (node (lf 7047028805) (lf 7600959364060951412764) (lf 134154915053676) (lf 7047028805)) (node (lf 62129454243913) (lf 1080983771027472474) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309863) (lf 122609640030288) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120682653817520134) (lf 1008916280780783688) (lf 990883183661285414) (lf 88859811120682653817520134)) (node (lf 62127843385361) (lf 1008911876090232872) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194345) (lf 108858027065356) (lf 16175194345) (lf 16175194345)) (node (lf 3277139) (lf 14495809548) (lf 3277139) (lf 3277139)))) (node (node (node (lf 5033517067) (lf 734172510832263184) (lf 1098959680723779604) (lf 5033517067)) (node (lf 135802102669479) (lf 1080943082922639376) (lf 1044943977549987910) (lf 135802102669479)) (node (lf 120410684874907) (lf 981896881033134132) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 134153237332004) (lf 2072701) (lf 2072701))) (node (node (lf 99516339626117) (lf 102265520603176) (lf 990910675210174484) (lf 99516339626117)) (node (lf 565315) (lf 9298122862643030704144) (lf 1098987168514834502) (lf 565315)) (node (lf 1892581) (lf 8043744292016778559552) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 909834883244310596) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 927848737836482614) (lf 115454224498724) (lf 1564833)) (node (lf 12175328519692063694914) (lf 8855364982673246896156) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 131957033582792) (lf 981897976518230094) (lf 131957033582792) (lf 131957033582792)) (node (lf 3326259) (lf 122610043732050) (lf 3326259) (lf 3326259))) (node (node (lf 10994736874783047434250) (lf 131955086876784) (lf 1044932977064558634) (lf 10994736874783047434250)) (node (lf 133605361377491) (lf 131955086458920) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 7248535564) (lf 16846315731) (lf 16846315731)) (node (lf 3178845) (lf 14495858700) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 97861903990796) (lf 155653)) (node (lf 11142328850567594852366) (lf 138552156905596) (lf 115461069619242) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 1008919572671741992) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867123) (lf 860278798225293332) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944059559941) (lf 878297594512916496) (lf 7748380189865518874644) (lf 15944059559941)) (node (lf 9076653869361651925158) (lf 918829991159250960) (lf 1044946176573243466) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 7896134304032744914996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 1004400584578973734) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 810733704834072708) (lf 109955994943523) (lf 990873289130475540) (lf 810733704834072708)) (node (lf 1630403) (lf 1008885489422041104) (lf 1044953874094161990) (lf 1630403)) (node (lf 1925351) (lf 9298140903429819285568) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 945863680263340100) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 1080971125167358006) (lf 134148203872292) (lf 1826971)) (node (lf 120410416455883) (lf 8855401011470265925660) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742763) (lf 1080977168320561230) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 122609640243282) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3244397) (lf 107757508788236) (lf 1335443)) (node (lf 32439284441139) (lf 1080981571400237142) (lf 1098989367538040874) (lf 32439284441139)) (node (lf 1531287651155066900) (lf 131949449314344) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 134706416615604) (lf 118760074805268) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13892706443) (lf 963859940119330832) (lf 801722102901522452) (lf 13892706443)) (node (lf 11585104751532957909018) (lf 8855247882485865283600) (lf 120958627971164) (lf 11585104751532957909018)) (node (lf 123709890977949) (lf 9298239976024551850036) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056879) (lf 91266713640998) (lf 1056879) (lf 1056879))) (node (node (lf 153933775552532) (lf 10939727912) (lf 107756703268900) (lf 153933775552532)) (node (lf 56630687948871) (lf 6641611578635998052380) (lf 118760812675146) (lf 56630687948871)) (node (lf 7315693637) (lf 8855365006862502707272) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 1004413780866187334) (lf 3490065) (lf 3490065))) (node (node (lf 6509830161) (lf 1080966176089964602) (lf 101166210170918) (lf 6509830161)) (node (lf 14765629642) (lf 95665565057064) (lf 14765629642) (lf 14765629642)) (node (lf 7584210991) (lf 1135026961187274842) (lf 7584210991) (lf 7584210991)) (node (lf 3342661) (lf 1098999263142862940) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3506553) (lf 127550328799244) (lf 1105927)) (node (lf 1482805) (lf 1135030262339436640) (lf 990893085037396018) (lf 1482805)) (node (lf 8191327264458147414166) (lf 8265069182209072152622) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 122607492284452) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 878300893853155356) (lf 7748515297854340235284) (lf 5570207763)) (node (lf 16980123829) (lf 8855301925681393827856) (lf 9002920942854914785348) (lf 16980123829)) (node (lf 778331) (lf 8855337977568157040698) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 134148203995178) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 1008913530592428078) (lf 111063023042596) (lf 1286173)) (node (lf 8486466154191170060422) (lf 8855274910680699322396) (lf 134148204101712) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 981897982155374670) (lf 16577798375) (lf 16577798375)) (node (lf 3473695) (lf 118760812568650) (lf 3473695) (lf 3473695))) (node (node (lf 10773348927599102173218) (lf 105561169879104) (lf 101166210711590) (lf 10773348927599102173218)) (node (lf 1071978770998050958) (lf 864793387331960872) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946281) (lf 81370235961356) (lf 62129856946281) (lf 62129856946281)) (node (lf 3457359) (lf 990873288056143884) (lf 3457359) (lf 3457359)))) (node (node (node (lf 598021) (lf 89619861889040) (lf 801722100888141844) (lf 598021)) (node (lf 134702591025301) (lf 702640714760290320) (lf 1098976173398786098) (lf 134702591025301)) (node (lf 67626072694811) (lf 864790092555223092) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255332411) (lf 115455096930340) (lf 8255332411) (lf 8255332411))) (node (node (lf 172051) (lf 1080953531236483100) (lf 945837291111841812) (lf 172051)) (node (lf 1581121) (lf 112159850692624) (lf 1044942872938086468) (lf 1581121)) (node (lf 141302345441441) (lf 981896881838440512) (lf 141302345441441) (lf 141302345441441)) (node (lf 8657838145) (lf 12348809296) (lf 8657838145) (lf 8657838145))) (node (node (lf 778273) (lf 1080962874132037667) (lf 1098986069003108388) (lf 778273)) (node (lf 128107668906181) (lf 9298059818845317169180) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500509225) (lf 1135030265090900064) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244331) (lf 122610311200848) (lf 3244331) (lf 3244331))) (node (node (lf 1035927981531652258) (lf 1135017065582231587) (lf 1044953871946678310) (lf 1035927981531652258)) (node (lf 12396716473473078771728) (lf 927851479636181032) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7852679251) (lf 6375997452) (lf 7852679251) (lf 7852679251)) (node (lf 3539285) (lf 801731996492808204) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 107764488110092) (lf 77978150488493595035746308)) (node (lf 131403384938639) (lf 981897981551394894) (lf 12348915754) (lf 131403384938639)) (node (lf 6241804357) (lf 981902372551442472) (lf 6241804357) (lf 6241804357)) (node (lf 8389599349) (lf 122607895740436) (lf 8389599349) (lf 8389599349))) (node (node (lf 1206980094170578948) (lf 819744752043212816) (lf 9002758786880050085908) (lf 1206980094170578948)) (node (lf 106115288719541) (lf 8855220860888101011472) (lf 120958627840080) (lf 106115288719541)) (node (lf 68725987057755) (lf 927840487338524724) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050675347548) (lf 1004410480183771174) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 188423) (lf 13691543592) (lf 1098959680724369428) (lf 188423)) (node (lf 4899512325) (lf 783712100156768284) (lf 9003002008747719229510) (lf 4899512325)) (node (lf 1990891) (lf 1080969471739166784) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 990899676537126980) (lf 3178761) (lf 3178761))) (node (node (lf 1564815) (lf 864793393975787578) (lf 1098993765584617508) (lf 1564815)) (node (lf 120410282221707) (lf 9298140883638609985564) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943819) (lf 8855419057754612645974) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 120960775348316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106501) (lf 3285391) (lf 1098986069003108364) (lf 106501)) (node (lf 92487031301390908245950482) (lf 1008926174237950042) (lf 7248412714) (lf 92487031301390908245950482)) (node (lf 12617996332616565440534) (lf 918836590242381870) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147507) (lf 1004423673115541524) (lf 8121147507) (lf 8121147507))) (node (node (lf 7600842263877932630150) (lf 1008895936393117712) (lf 882806691967041556) (lf 7600842263877932630150)) (node (lf 1126004372998078618) (lf 7379517363785671557136) (lf 134152767570028) (lf 1126004372998078618)) (node (lf 139103322218701) (lf 8265042165009354391606) (lf 139103322218701) (lf 139103322218701)) (node (lf 1007711) (lf 1099000915765919782) (lf 1007711) (lf 1007711))) (node (node (lf 6107144219) (lf 810743601377476654) (lf 127550328487972) (lf 6107144219)) (node (lf 98531217821732469624815622) (lf 8855220867485170778140) (lf 990907372917112912) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 8265105225299742343240) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 118760544133190) (lf 3424537) (lf 3424537))) (node (node (lf 12953329809) (lf 1135014320964337722) (lf 1044926379994726438) (lf 12953329809)) (node (lf 44535523139655) (lf 112162266054696) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 105013293342740) (lf 7449731119) (lf 7449731119)) (node (lf 3260743) (lf 134148204101727) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 1044950569250865164) (lf 4765048839)) (node (lf 64324987297813) (lf 1135039058432458864) (lf 882803388868755506) (lf 64324987297813)) (node (lf 123709622509769) (lf 9298167915131978907694) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872528070710259515496) (lf 107758515421220) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10403094675) (lf 878304192388087836) (lf 9002893894868871446548) (lf 10403094675)) (node (lf 2072757) (lf 7600959357463881646096) (lf 1044942872669454404) (lf 2072757)) (node (lf 1827035) (lf 8265105217603160948794) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 97862910869554) (lf 1958079) (lf 1958079))) (node (node (lf 10477894764999764770828) (lf 1135002774548742190) (lf 120958627840036) (lf 10477894764999764770828)) (node (lf 57729259987013) (lf 7896071240443822080028) (lf 1044950569519480914) (lf 57729259987013)) (node (lf 16040911015) (lf 1135020369486250062) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 111063493083210) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 112163609403464) (lf 972885282792177702) (lf 1368103)) (node (lf 62127843434569) (lf 1080966172666970152) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695761) (lf 14965571596) (lf 62129722695761) (lf 62129722695761)) (node (lf 3211601) (lf 91262015537164) (lf 3211601) (lf 3211601)))) (node (node (node (lf 598057) (lf 13691543619) (lf 909808493555646484) (lf 598057)) (node (lf 65424633258023) (lf 837748699420753936) (lf 118760410644548) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 8043681235024925491252) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 14967046180) (lf 16980599019) (lf 16980599019))) (node (node (lf 3557007381) (lf 1135014318951071772) (lf 81371108868116) (lf 3557007381)) (node (lf 1441222253865320480) (lf 8265069165716397735952) (lf 909835983628353606) (lf 1441222253865320480)) (node (lf 1153045214564941984) (lf 1135019269169315904) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17248952545) (lf 122610311954524) (lf 17248952545) (lf 17248952545))) (node (node (lf 778267) (lf 1135014320561684532) (lf 1044943972181000228) (lf 778267)) (node (lf 1044953874296258756) (lf 1008918477186793500) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108807751488355205353373736) (lf 8043744299713359953998) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440943) (lf 7248535632) (lf 3440943) (lf 3440943))) (node (node (lf 2751782949) (lf 113263389466702) (lf 1044926380263669798) (lf 2751782949)) (node (lf 7718232147) (lf 1080973869248479272) (lf 7718232147) (lf 7718232147)) (node (lf 7718199347) (lf 14496292876) (lf 7718199347) (lf 7718199347)) (node (lf 3490135) (lf 118758396182540) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 115461069619212) (lf 1335429)) (node (lf 1974447) (lf 1080977171206242382) (lf 1044942872669356074) (lf 1974447)) (node (lf 5570600981) (lf 1135024762163740712) (lf 5570600981) (lf 5570600981)) (node (lf 68727329300533) (lf 891794096455729172) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1140973575) (lf 864780748316999696) (lf 909808493555695636) (lf 1140973575)) (node (lf 12416630964) (lf 6862999522521609830416) (lf 118761350168658) (lf 12416630964)) (node (lf 68725718605853) (lf 963869284357554228) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599005) (lf 1004418176765280294) (lf 16980599005) (lf 16980599005))) (node (node (lf 5838921751) (lf 117658683621416) (lf 882796790993436708) (lf 5838921751)) (node (lf 125907571875973) (lf 900805692213231644) (lf 990902974870585418) (lf 125907571875973)) (node (lf 1597603) (lf 963882483865796680) (lf 1597603) (lf 1597603)) (node (lf 3326217) (lf 107759388057668) (lf 3326217) (lf 3326217))) (node (node (lf 270365) (lf 112163273785402) (lf 134154915053604) (lf 270365)) (node (lf 8043708269824413548682) (lf 9298239962830412316700) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930661) (lf 1008923972329013334) (lf 68727060930661) (lf 68727060930661)) (node (lf 3473729) (lf 14497079404) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409392645) (lf 3506545) (lf 1098987168514752524) (lf 1409392645)) (node (lf 133602945179827) (lf 119854821228579) (lf 1044956066809085994) (lf 133602945179827)) (node (lf 135804250415315) (lf 9298023799943902789678) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986896983) (lf 122605479493652) (lf 7986896983) (lf 7986896983))) (node (node (lf 2214731789) (lf 1135014318145765392) (lf 118759605043220) (lf 2214731789)) (node (lf 1532085) (lf 8264979093723850162192) (lf 8117459212916736180292) (lf 1532085)) (node (lf 1135030266232520908) (lf 8265123229802647207990) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2105595) (lf 107758515421226) (lf 2105595) (lf 2105595))) (node (node (lf 85232590957988797898440714) (lf 864786796906020910) (lf 891810587452260388) (lf 85232590957988797898440714)) (node (lf 113812943986823) (lf 7600869292068403839004) (lf 127557845188688) (lf 113812943986823)) (node (lf 134155989721284) (lf 981894677983346760) (lf 134155989721284) (lf 134155989721284)) (node (lf 3375389) (lf 1044943972181205062) (lf 3375389) (lf 3375389))) (node (node (lf 1335331) (lf 112163273834560) (lf 8560090982201348735014) (lf 1335331)) (node (lf 100949364644900102929432590) (lf 1008905279020367912) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194287) (lf 107764958093380) (lf 16175194287) (lf 16175194287)) (node (lf 3195211) (lf 801722100888010764) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 134154915053580) (lf 13355901063)) (node (lf 12416622771) (lf 702640709391581200) (lf 9002920932959310135346) (lf 12416622771)) (node (lf 14564376776) (lf 7379535397975390371892) (lf 14564376776) (lf 14564376776)) (node (lf 1693423836756623464) (lf 122608834625572) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 14161207443) (lf 927831143905607708) (lf 8560181044298291658772) (lf 14161207443)) (node (lf 532543) (lf 8855337954478412857360) (lf 8117513256112264724548) (lf 532543)) (node (lf 12987084341976450695248) (lf 7600959383852160712768) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658067569) (lf 1044932977064927282) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230805) (lf 864790095440904244) (lf 891820483057057828) (lf 121506572230805)) (node (lf 7047028807) (lf 864776898415689756) (lf 1098999269853921372) (lf 7047028807)) (node (lf 9076870068535266164902) (lf 117661435363414) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 1099000918181838922) (lf 3162407) (lf 3162407))) (node (node (lf 30239724199943) (lf 981894680869027912) (lf 7748542329347709157414) (lf 30239724199943)) (node (lf 62127843434513) (lf 927847081589604392) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323242064) (lf 107764957872140) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3342673) (lf 107756703219724) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2885787659) (lf 123156241842243) (lf 990873288056274964) (lf 2885787659)) (node (lf 101717107957927) (lf 927820693310341136) (lf 1098986073566904388) (lf 101717107957927)) (node (lf 138003542139083) (lf 9298059832039456702516) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 127550328922148) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004465157) (lf 98960543219752) (lf 8560235087493820203028) (lf 29139004465157)) (node (lf 2105537) (lf 8265105194513416765456) (lf 990900775847329862) (lf 2105537)) (node (lf 876647) (lf 8855365002464456196160) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 134152767569983) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 900827140072210486) (lf 1044946171204288548) (lf 1319067)) (node (lf 58829979639883) (lf 7896134290838605381660) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957033582820) (lf 9298122896727891165262) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162419) (lf 134148203995216) (lf 3162419) (lf 3162419))) (node (node (lf 1333122667058085924) (lf 119860459233370) (lf 882803388063301674) (lf 1333122667058085924)) (node (lf 63227757748243) (lf 117661435084840) (lf 63227757748243) (lf 63227757748243)) (node (lf 16443662515) (lf 122610311200780) (lf 16443662515) (lf 16443662515)) (node (lf 3440987) (lf 12348375052) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 12348915724) (lf 1335431)) (node (lf 1974417) (lf 1135020368882270286) (lf 108857020432426) (lf 1974417)) (node (lf 7852498965) (lf 1135026961187029032) (lf 7852498965) (lf 7852498965)) (node (lf 139104664461493) (lf 81370236452884) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956875) (lf 112161125957648) (lf 1098959680723828756) (lf 9731956875)) (node (lf 32439015923739) (lf 7600869285471334072336) (lf 127557845844072) (lf 32439015923739)) (node (lf 8389369885) (lf 9298140896832749518900) (lf 8389369885) (lf 8389369885)) (node (lf 16980549853) (lf 1004423674323501094) (lf 16980549853) (lf 16980549853))) (node (node (lf 14429642887) (lf 123156241842216) (lf 91266713174052) (lf 14429642887)) (node (lf 8412634141899923931268) (lf 1008892084880736284) (lf 972892981789605962) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 112163608789064) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 1098986069003329604) (lf 3293453) (lf 3293453))) (node (node (lf 270353) (lf 981886984287633466) (lf 127550597431332) (lf 270353)) (node (lf 121509793849541) (lf 112161863352360) (lf 121509793849541) (lf 121509793849541)) (node (lf 1639378441399517284) (lf 1008926171352268890) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3178821) (lf 134155385634932) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 1098989367538040844) (lf 4630683653)) (node (lf 8929061901273753084066) (lf 1080987066810892384) (lf 882806693980307506) (lf 8929061901273753084066)) (node (lf 135804116164807) (lf 900815591039369262) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 122606686879780) (lf 16577880279) (lf 16577880279))) (node (node (lf 10738606222) (lf 107212853018652) (lf 1098979474081218580) (lf 10738606222)) (node (lf 2072763) (lf 7600923328666862616592) (lf 909834882237677636) (lf 2072763)) (node (lf 1135028616763637916) (lf 8855301948771138011194) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105535) (lf 14496292906) (lf 2105535) (lf 2105535))) (node (node (lf 14698111123) (lf 963877534318641198) (lf 97863783039012) (lf 14698111123)) (node (lf 118211393151111) (lf 8855247889082935050268) (lf 120953527566416) (lf 118211393151111)) (node (lf 7986798663) (lf 9298167929425630068808) (lf 7986798663) (lf 7986798663)) (node (lf 3522845) (lf 1099000917913403462) (lf 3522845) (lf 3522845))) (node (node (lf 417827) (lf 1008911880586788928) (lf 945857087958302758) (lf 417827)) (node (lf 131405532717199) (lf 864791188308672552) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911023) (lf 120959097626716) (lf 16040911023) (lf 16040911023)) (node (lf 3342667) (lf 909808493555515404) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4899086343) (lf 3408255) (lf 1099005860212703244) (lf 4899086343)) (node (lf 16443154611) (lf 918820095554453520) (lf 97863783284786) (lf 16443154611)) (node (lf 51133398278219) (lf 918839889179967540) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 12818448420) (lf 8389615723) (lf 8389615723))) (node (node (lf 7748434236364146507923) (lf 981874339434151964) (lf 7748542319452104507412) (lf 7748434236364146507923)) (node (lf 1581247) (lf 963882480107700240) (lf 1044953873959944260) (lf 1581247)) (node (lf 12987084341976450596896) (lf 900825486644019264) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8658034785) (lf 107764958822468) (lf 8658034785) (lf 8658034785))) (node (node (lf 14832378013) (lf 927840490224205876) (lf 118760409694244) (lf 14832378013)) (node (lf 7047094345) (lf 8043681221830785957916) (lf 1044956067077619804) (lf 7047094345)) (node (lf 66528037642341) (lf 119860458618970) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326247) (lf 14496292944) (lf 3326247) (lf 3326247))) (node (node (lf 100617059360903) (lf 1080973872671359048) (lf 1044926379995037734) (lf 100617059360903)) (node (lf 62128917192721) (lf 1080969471201902632) (lf 62128917192721) (lf 62128917192721)) (node (lf 17248952553) (lf 122608834625548) (lf 17248952553) (lf 17248952553)) (node (lf 3375445) (lf 120952453365772) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13624270987) (lf 702640711203520528) (lf 747678904822841364) (lf 13624270987)) (node (lf 135802102669463) (lf 79172890591248) (lf 108864000065606) (lf 135802102669463)) (node (lf 138003407855771) (lf 1008918478797406260) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084845) (lf 134148203995172) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 810733704834072708) (lf 105557411561507) (lf 1044953870738718740) (lf 810733704834072708)) (node (lf 581699) (lf 8265123208911926280208) (lf 972892981521170502) (lf 581699)) (node (lf 1925349) (lf 963875881427320896) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 1004413780731969604) (lf 3227907) (lf 3227907))) (node (node (lf 1826977) (lf 981891933365026870) (lf 14496170020) (lf 1826977)) (node (lf 12175256455500754599946) (lf 927827293198991388) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131957033566408) (lf 9298140911126400680014) (lf 131957033566408) (lf 131957033566408)) (node (lf 3424565) (lf 990907373118521426) (lf 3424565) (lf 3424565))) (node (node (lf 10994736881380117200906) (lf 131955087138928) (lf 1098976173398310954) (lf 10994736881380117200906)) (node (lf 120410953375891) (lf 13691191336) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 134148203995148) (lf 16846315699) (lf 16846315699)) (node (lf 3277149) (lf 127550328487948) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 90119) (lf 3440993) (lf 1044932977064558604) (lf 90119)) (node (lf 11142328850567594819598) (lf 963883580894396494) (lf 14497021994) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 1080977167783411752) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121131123) (lf 1004393986301149204) (lf 8121131123) (lf 8121131123))) (node (node (lf 9887580933094851559428) (lf 810727101253836816) (lf 972868788909555732) (lf 9887580933094851559428)) (node (lf 9076653869361651925142) (lf 7895990169053459496976) (lf 111063023321162) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 8043708256622689763380) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619436) (lf 105015709843494) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 98966516703364) (lf 109962102112296) (lf 9003001981259928535060) (lf 98966516703364)) (node (lf 1663171) (lf 9298167898639304491024) (lf 118760544239686) (lf 1663171)) (node (lf 1990887) (lf 8855446067257749012544) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 1004418178778546244) (lf 3318163) (lf 3318163))) (node (node (lf 1237135) (lf 100066497855542) (lf 118761349333028) (lf 1237135)) (node (lf 129206509478091) (lf 8265123215508996046876) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960523) (lf 9298239990318203011150) (lf 7449960523) (lf 7449960523)) (node (lf 3473723) (lf 1098993765584617535) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3260781) (lf 945863679390810124) (lf 1597587)) (node (lf 32439150206995) (lf 117658683899990) (lf 14496170026) (lf 32439150206995)) (node (lf 1531287650483863572) (lf 1135039055815114792) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 1135041812513980596) (lf 118757188689940) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745222791) (lf 963877532305375248) (lf 972875385979420692) (lf 11745222791)) (node (lf 11585104751532957843482) (lf 810727105817378832) (lf 1098999267706437724) (lf 11585104751532957843482)) (node (lf 139103053766861) (lf 1135006070466347060) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056863) (lf 122606687453222) (lf 1056863) (lf 1056863))) (node (node (lf 1269787) (lf 138546786926627) (lf 111055640805412) (lf 1269787)) (node (lf 98531217821735768226848834) (lf 7600842270470639566876) (lf 1098997069891141706) (lf 98531217821735768226848834)) (node (lf 7315693605) (lf 927851482454802504) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 108858027147334) (lf 3522833) (lf 3522833))) (node (node (lf 6510092321) (lf 1080971125435793466) (lf 882796790993469478) (lf 6510092321)) (node (lf 120960038027460) (lf 1135002771930857512) (lf 120960038027460) (lf 120960038027460)) (node (lf 7449960527) (lf 1080987063925211232) (lf 7449960527) (lf 7449960527)) (node (lf 3162439) (lf 1099000919389798492) (lf 3162439) (lf 3162439)))) (node (node (node (lf 188423) (lf 3539321) (lf 7248412684) (lf 188423)) (node (lf 29140480991253) (lf 1135030264486920288) (lf 1044936280565940274) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 8265123225404600696878) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1112522164304265398) (lf 12819300388) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5570256915) (lf 819744752848519196) (lf 972885281584218132) (lf 5570256915)) (node (lf 1581213) (lf 864770301345923088) (lf 945863679390908484) (lf 1581213)) (node (lf 778327) (lf 9298059835337991585850) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 882810542271004722) (lf 2023663) (lf 2023663))) (node (node (lf 15944730714125) (lf 1080959579020197934) (lf 12348686372) (lf 15944730714125)) (node (lf 8486466157489704943750) (lf 7379562406379015110684) (lf 990910679370924114) (lf 8486466157489704943750)) (node (lf 15638257863) (lf 1008919579919646798) (lf 15638257863) (lf 15638257863)) (node (lf 3490079) (lf 122610043666506) (lf 3490079) (lf 3490079))) (node (node (lf 10773348921001831055364) (lf 1135012670153392192) (lf 1098979475289178150) (lf 10773348921001831055364)) (node (lf 1071978770998018190) (lf 900822184887795752) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946257) (lf 122605478772748) (lf 62129856946257) (lf 62129856946257)) (node (lf 3490127) (lf 1044916484389896204) (lf 3490127) (lf 3490127)))) (node (node (node (lf 335889) (lf 10939293736) (lf 101165002162196) (lf 335889)) (node (lf 16443154581) (lf 9297861653864642740240) (lf 891820490707484740) (lf 16443154581)) (node (lf 104576584825608357357961290) (lf 9298023803242437673012) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255266875) (lf 122609640030244) (lf 8255266875) (lf 8255266875))) (node (node (lf 29139004465171) (lf 1080971123422527516) (lf 118757188567060) (lf 29139004465171)) (node (lf 175926223028256) (lf 1135019265948090384) (lf 9003056050843736145988) (lf 175926223028256)) (node (lf 1153045214564942040) (lf 1008918479602712640) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249050865) (lf 14966784080) (lf 17249050865) (lf 17249050865))) (node (node (lf 221207) (lf 1080962877555081268) (lf 108857020432420) (lf 221207)) (node (lf 1044953874296258756) (lf 927853683893977116) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 108807751488355205487820872) (lf 131955086524528) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3309867) (lf 127550328922192) (lf 3309867) (lf 3309867))) (node (node (lf 1035923583015338118) (lf 1135017068199903304) (lf 1098997067475222566) (lf 1035923583015338118)) (node (lf 12396716473473078722576) (lf 963880277192015912) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7852679219) (lf 115455096930316) (lf 7852679219) (lf 7852679219)) (node (lf 3359063) (lf 101166210138124) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 108863999754252) (lf 1106053)) (node (lf 1071961176664227982) (lf 1008919577168183374) (lf 134152767569962) (lf 1071961176664227982)) (node (lf 7852499027) (lf 1008923970718318632) (lf 7852499027) (lf 7852499027)) (node (lf 68727597867061) (lf 882810540257738772) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1206980094371930116) (lf 878301992559493136) (lf 801722100888190996) (lf 1206980094371930116)) (node (lf 105565532897460) (lf 783705508053106704) (lf 127555697705040) (lf 105565532897460)) (node (lf 53332555816989) (lf 9298086853637220974644) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025498824900700) (lf 1004411579695415334) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 450583) (lf 13690757160) (lf 91262283989028) (lf 450583)) (node (lf 11953940559313576148996) (lf 810733698323644444) (lf 1044943972449714246) (lf 11953940559313576148996)) (node (lf 1925283) (lf 9298239982621621616704) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 1004423676336767044) (lf 3211529) (lf 3211529))) (node (node (lf 1826959) (lf 900822190994817082) (lf 120960775323684) (lf 1826959)) (node (lf 129207314800843) (lf 8855446047466539712540) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 981902374564741206) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 122610312216668) (lf 3375425) (lf 3375425)))) (node (node (node (lf 172037) (lf 3375473) (lf 108857020432396) (lf 172037)) (node (lf 92487031319405306755432466) (lf 1008926176385433690) (lf 134148203872298) (lf 92487031319405306755432466)) (node (lf 12618104422856248672278) (lf 7379562416274619760686) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147495) (lf 1044916484390510612) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 1080953530431176720) (lf 891813891221798932) (lf 1187857)) (node (lf 12953542837) (lf 918834389205827600) (lf 891820483728162884) (lf 12953542837)) (node (lf 123709890863261) (lf 8855337975369133785142) (lf 123709890863261) (lf 123709890863261)) (node (lf 974959) (lf 12819300394) (lf 974959) (lf 974959))) (node (node (lf 3959644179) (lf 819750800632234030) (lf 134148203560996) (lf 3959644179)) (node (lf 98531217821735768159698950) (lf 783712105122873372) (lf 1044950569250865232) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 8855401035659521736776) (lf 16443580645) (lf 16443580645)) (node (lf 3490073) (lf 122610043633734) (lf 3490073) (lf 3490073))) (node (node (lf 15100813457) (lf 900825489529700416) (lf 1098969576328478758) (lf 15100813457)) (node (lf 61028331806795) (lf 927840484519739432) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194347) (lf 12818571306) (lf 16175194347) (lf 16175194347)) (node (lf 3293511) (lf 81366276538380) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 115455969345548) (lf 11208351879)) (node (lf 1387137825643986964) (lf 1135039060579942512) (lf 9002893911361545863218) (lf 1387137825643986964)) (node (lf 123159866687688) (lf 7600878312461798129716) (lf 123159866687688) (lf 123159866687688)) (node (lf 13872528070710259515496) (lf 122608700391460) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013707411) (lf 864780749122306076) (lf 891794095449096212) (lf 12013707411)) (node (lf 16980025501) (lf 7896107262643771342864) (lf 107759387934788) (lf 16980025501)) (node (lf 1827031) (lf 981886981401952314) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 118759201955890) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478164982626875818004) (lf 1135014320159031342) (lf 127555697704996) (lf 10478164982626875818004)) (node (lf 4899528773) (lf 8043645193033766928412) (lf 9003056058540317540434) (lf 4899528773)) (node (lf 16577781959) (lf 981902380201885782) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 111057922941002) (lf 3227941) (lf 3227941))) (node (node (lf 30239724216359) (lf 927851485340483656) (lf 882796793678037030) (lf 30239724216359)) (node (lf 44535523123217) (lf 102262634922024) (lf 44535523123217) (lf 44535523123217)) (node (lf 70926084186193) (lf 105014500835340) (lf 70926084186193) (lf 70926084186193)) (node (lf 3244369) (lf 2818867212) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205152083120275460) (lf 113260637044803) (lf 81369229459476) (lf 9740205152083120275460)) (node (lf 65424633159703) (lf 864770297587630096) (lf 990899682509815876) (lf 65424633159703)) (node (lf 121510733439179) (lf 8265042163909842763828) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 120959097602084) (lf 16980599003) (lf 16980599003))) (node (node (lf 237589) (lf 95668450738216) (lf 1098959680724140052) (lf 237589)) (node (lf 1581241) (lf 8855364976076177129488) (lf 9002920943954426413126) (lf 1581241)) (node (lf 1153045214564909216) (lf 7896134310629814681664) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17248952513) (lf 127555697705055) (lf 17248952513) (lf 17248952513))) (node (node (lf 188431) (lf 837769597188259894) (lf 1098987168514752548) (lf 188431)) (node (lf 127557845983430) (lf 1080976071224852508) (lf 127557845983430) (lf 127557845983430)) (node (lf 132506789404873) (lf 8265105228598277226574) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457327) (lf 14966161488) (lf 3457327) (lf 3457327))) (node (node (lf 57727112241189) (lf 117661435977814) (lf 9003056034351061729318) (lf 57727112241189)) (node (lf 7718264915) (lf 109959216431144) (lf 7718264915) (lf 7718264915)) (node (lf 16577896691) (lf 14967046156) (lf 16577896691) (lf 16577896691)) (node (lf 3539287) (lf 1044926379994693644) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 14497021964) (lf 1597573)) (node (lf 16174669969) (lf 1080977173353726030) (lf 107759387836458) (lf 16174669969)) (node (lf 7852417045) (lf 1008926169741606952) (lf 7852417045) (lf 7852417045)) (node (lf 8389566517) (lf 1004411578487455764) (lf 8389566517) (lf 8389566517))) (node (node (lf 3154255887) (lf 878307490117713936) (lf 81369229508628) (lf 3154255887)) (node (lf 12886417590) (lf 7084360451406527102992) (lf 990907379091210322) (lf 12886417590)) (node (lf 8389402717) (lf 9298122882434240004148) (lf 8389402717) (lf 8389402717)) (node (lf 141304224719069) (lf 118760074952742) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282159251) (lf 117660831105064) (lf 91264834125860) (lf 12282159251)) (node (lf 125907840311429) (lf 112160655343644) (lf 1044946171204337738) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 981896882375311432) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 122608700719172) (lf 3178765) (lf 3178765))) (node (node (lf 2214830097) (lf 927848738104918074) (lf 1044956066809085988) (lf 2214830097)) (node (lf 8634004080183119200394) (lf 810743593928343592) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788193594314408036) (lf 9298167937122211463254) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506497) (lf 14496399455) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 3539313) (lf 111056043720716) (lf 2483134469)) (node (lf 133603213615283) (lf 119854821228611) (lf 1098999263142838314) (lf 133603213615283)) (node (lf 119311441748119) (lf 7600959373956556062766) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986896951) (lf 1098959680724262932) (lf 7986896951) (lf 7986896951))) (node (node (lf 5435957261) (lf 85764591607836) (lf 990893083024130068) (lf 5435957261)) (node (lf 12550840477) (lf 837748703581650960) (lf 8560181070686570725444) (lf 12550840477)) (node (lf 1008927827197264028) (lf 981884782378696758) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105591) (lf 122608834625578) (lf 2105591) (lf 2105591))) (node (node (lf 10537361555) (lf 112163273687086) (lf 97861903990820) (lf 10537361555)) (node (lf 127008023060679) (lf 7896017197248293535772) (lf 14496399440) (lf 127008023060679)) (node (lf 1892455) (lf 9298140907827865796680) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 108858899685446) (lf 3391773) (lf 3391773))) (node (node (lf 303139) (lf 927847087293972544) (lf 801732000385220646) (lf 303139)) (node (lf 100949364644899552838074382) (lf 1080962874132037672) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943823) (lf 115461539487826) (lf 16040943823) (lf 16040943823)) (node (lf 3244363) (lf 101165002031116) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 1044956066809085964) (lf 13356032135)) (node (lf 101716973740181) (lf 6641530507245635469328) (lf 945853783786258482) (lf 101716973740181)) (node (lf 123159866687688) (lf 8855274923874838855732) (lf 123159866687688) (lf 123159866687688)) (node (lf 1693423836756607080) (lf 111057050353700) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 12013756563) (lf 927848736091652124) (lf 891794097328144404) (lf 12013756563)) (node (lf 516155) (lf 900799098364952592) (lf 945863681135755332) (lf 516155)) (node (lf 12986944728738600452128) (lf 8043681241621995257920) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658067553) (lf 97863783407666) (lf 8658067553) (lf 8658067553))) (node (node (lf 14832345243) (lf 900818892459933748) (lf 909834881834975268) (lf 14832345243)) (node (lf 57729796874309) (lf 9298023790048298139676) (lf 127557845221480) (lf 57729796874309)) (node (lf 1908841) (lf 1135024767532761174) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 115454224498751) (lf 3211559) (lf 3211559))) (node (node (lf 56628540203047) (lf 981894683016511560) (lf 945847186716491814) (lf 56628540203047)) (node (lf 62128917192777) (lf 963875879145439272) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577380161132323209296) (lf 107758515421196) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3162451) (lf 5369004044) (lf 3162451) (lf 3162451)))) (node (node (node (lf 5033271307) (lf 10939727939) (lf 1044916484390027284) (lf 5033271307)) (node (lf 135802102669491) (lf 963849490866176016) (lf 108863999836230) (lf 135802102669491)) (node (lf 121510733373595) (lf 927853685504589876) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 7248535588) (lf 16846119099) (lf 16846119099))) (node (node (lf 3557007381) (lf 100066497314856) (lf 945837292856688660) (lf 3557007381)) (node (lf 12953526433) (lf 8855401004873196158992) (lf 1044943972181082182) (lf 12953526433)) (node (lf 942183) (lf 927847084408291392) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 891820484734795844) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 112163273752630) (lf 111057922768932) (lf 1319063)) (node (lf 50033081278475) (lf 8043708243428550230044) (lf 50033081278475) (lf 50033081278475)) (node (lf 1080992019110461640) (lf 8265123242996786741326) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277107) (lf 134155384815696) (lf 3277107) (lf 3277107))) (node (node (lf 32438747488267) (lf 123158993854560) (lf 909824986230177834) (lf 32438747488267)) (node (lf 63228026183699) (lf 119860458373160) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880275) (lf 127550328922124) (lf 16577880275) (lf 16577880275)) (node (lf 3490139) (lf 107756703268876) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 134152767569932) (lf 1597575)) (node (lf 16174817425) (lf 981902379597906006) (lf 111056043720746) (lf 16174817425)) (node (lf 7852302357) (lf 1080987063388209192) (lf 7852302357) (lf 7852302357)) (node (lf 138554908754148) (lf 122605479264276) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731956871) (lf 112163273441296) (lf 828760197903564820) (lf 9731956871)) (node (lf 67623924883483) (lf 7896017190651223769104) (lf 14497022060) (lf 67623924883483)) (node (lf 12839492374438441861148) (lf 8855446060660679245876) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609606975708) (lf 1044940128051331110) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429905047) (lf 123151745310760) (lf 1098969576328445988) (lf 14429905047)) (node (lf 1026930679425286276) (lf 1080949679992406044) (lf 8117513259410799607882) (lf 1026930679425286276)) (node (lf 7047258181) (lf 1135019269706186824) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 1099000917779185732) (lf 3326221) (lf 3326221))) (node (node (lf 532513) (lf 981891933633462330) (lf 1099005860212703268) (lf 532513)) (node (lf 120960038027460) (lf 963865983540641832) (lf 120960038027460) (lf 120960038027460)) (node (lf 1639378441600868452) (lf 9298167939321234718810) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3195205) (lf 1044956066809110620) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 115454224498700) (lf 4630814725)) (node (lf 8929043885775664726162) (lf 1080987068958376032) (lf 891813893235064882) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 927853685101936686) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 12818137124) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 783715955829489692) (lf 7305793440084505690132) (lf 1204243)) (node (lf 16980074653) (lf 7896071233846752313360) (lf 7748542345840383574084) (lf 16980074653)) (node (lf 1135030266232406172) (lf 864793391090106426) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 2056439) (lf 120959097602090) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 981880387217866798) (lf 1098976173398310948) (lf 14698111115)) (node (lf 8486466157489772093634) (lf 810733702887145500) (lf 1098999263142838352) (lf 8486466157489772093634)) (node (lf 7986798631) (lf 1080973869785677896) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 111063492853834) (lf 3359007) (lf 3359007))) (node (node (lf 1368227) (lf 1080969474624847936) (lf 118759605190694) (lf 1368227)) (node (lf 131405532684431) (lf 1008906378532012072) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040714415) (lf 127556167467103) (lf 16040714415) (lf 16040714415)) (node (lf 3359055) (lf 81369229328396) (lf 3359055) (lf 3359055)))) (node (node (node (lf 335879) (lf 3441023) (lf 134148204101644) (lf 335879)) (node (lf 134702322573461) (lf 7895909104260166680592) (lf 1098976173398556722) (lf 134702322573461)) (node (lf 67626206978123) (lf 7896071253637961613364) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615707) (lf 6375997476) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 981891931620196380) (lf 8560199058696801173524) (lf 1220629)) (node (lf 1564859) (lf 981896878617214992) (lf 118760410021956) (lf 1564859)) (node (lf 141302345474265) (lf 9298059838636526469184) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658034753) (lf 107764488331332) (lf 8658034753) (lf 8658034753))) (node (node (lf 14832345237) (lf 963869287243235380) (lf 990899676335603748) (lf 14832345237)) (node (lf 119310502125765) (lf 8265042150715703230492) (lf 9003056064037875679324) (lf 119310502125765)) (node (lf 66528037642313) (lf 1135026966556016730) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424553) (lf 14967046224) (lf 3424553) (lf 3424553))) (node (node (lf 127005875364007) (lf 1080973869248479299) (lf 91266713518118) (lf 127005875364007)) (node (lf 12396716473473078771784) (lf 105561169854504) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140753663541480) (lf 111063492804620) (lf 140753663541480) (lf 140753663541480)) (node (lf 3391829) (lf 127550328438796) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13624369291) (lf 878287698908119056) (lf 828753600833699860) (lf 13624369291)) (node (lf 100617327796375) (lf 1134986279256391696) (lf 1098987173078532166) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 1080976072835465268) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732019293) (lf 134155384815652) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85771907383428) (lf 105564055535656) (lf 118757188796436) (lf 85771907383428)) (node (lf 614467) (lf 981863891657768976) (lf 8560235114981610897478) (lf 614467)) (node (lf 1990885) (lf 8265123235300205346880) (lf 1990885) (lf 1990885)) (node (lf 3252619) (lf 107758515519556) (lf 3252619) (lf 3252619))) (node (node (lf 1269911) (lf 1008906383028650038) (lf 120952453726244) (lf 1269911)) (node (lf 12175328513094792527882) (lf 9298086840443081441308) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1925227) (lf 8855446074954330406990) (lf 1925227) (lf 1925227)) (node (lf 3359031) (lf 1004423677276291154) (lf 3359031) (lf 3359031))) (node (node (lf 1433647) (lf 13691543672) (lf 107764488110122) (lf 1433647)) (node (lf 133605092909203) (lf 138552156323880) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 105013292859412) (lf 16309182643) (lf 16309182643)) (node (lf 3342685) (lf 134148203560972) (lf 3342685) (lf 3342685)))))) (node (node (node (node (node (lf 155655) (lf 3473761) (lf 97863783038988) (lf 155655)) (node (lf 11745419407) (lf 963883583041880142) (lf 120958627840042) (lf 11745419407)) (node (lf 1089990970752647314) (lf 113257751363624) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389566579) (lf 122605478952980) (lf 8389566579) (lf 8389566579))) (node (node (lf 1206973497100812292) (lf 810737552788455440) (lf 8560036929110215540756) (lf 1206973497100812292)) (node (lf 9076653869361651826838) (lf 8043564121643404345360) (lf 115461069619280) (lf 9076653869361651826838)) (node (lf 1810525) (lf 8265069185507607035956) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227619420) (lf 882810541465698342) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1237015) (lf 109964249595944) (lf 1044916484659019796) (lf 1237015)) (node (lf 1728707) (lf 1080943083460100112) (lf 1098997069622706246) (lf 1728707)) (node (lf 1892547) (lf 1008911877701107776) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 118760409915460) (lf 3326211) (lf 3326211))) (node (node (lf 1564823) (lf 1135007172595253302) (lf 990907372917112868) (lf 1564823)) (node (lf 113813212455051) (lf 8855419025868775440412) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255266859) (lf 1135020364117508174) (lf 8255266859) (lf 8255266859)) (node (lf 3506491) (lf 1098993765584724050) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 1044942872669356044) (lf 7158066364012550996100)) (node (lf 63225878454323) (lf 1135024764781297750) (lf 120952453726250) (lf 63225878454323)) (node (lf 1761367) (lf 138546787581992) (lf 1761367) (lf 1761367)) (node (lf 138554908639412) (lf 122610043224084) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13892706439) (lf 981874338628845584) (lf 8560090972305744085012) (lf 13892706439)) (node (lf 12550824091) (lf 9297969740255699828752) (lf 127555697737832) (lf 12550824091)) (node (lf 121510733389981) (lf 7600923349557583544374) (lf 121510733389981) (lf 121510733389981)) (node (lf 1007735) (lf 1098983323579875366) (lf 1007735) (lf 1007735))) (node (node (lf 1946378259) (lf 138549404860456) (lf 5369053220) (lf 1946378259)) (node (lf 98530627489893313900199942) (lf 7895990175650529263644) (lf 9003002010946742485066) (lf 98530627489893313900199942)) (node (lf 7852564549) (lf 9298086864632337252424) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 945864779774967878) (lf 3375385) (lf 3375385))) (node (node (lf 10805813393) (lf 102265521111098) (lf 909818389160345638) (lf 10805813393)) (node (lf 14765629636) (lf 864790088797028392) (lf 14765629636) (lf 14765629636)) (node (lf 7449927759) (lf 9298240000213807661152) (lf 7449927759) (lf 7449927759)) (node (lf 3211591) (lf 127550597431391) (lf 3211591) (lf 3211591)))) (node (node (node (lf 319495) (lf 3187075) (lf 134148203872268) (lf 319495)) (node (lf 64324987412517) (lf 131952335061104) (lf 101167016017970) (lf 64324987412517)) (node (lf 9076798002144061472918) (lf 981880384332185646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393833) (lf 14966784036) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570453523) (lf 878301993364799516) (lf 8117450179329202356244) (lf 5570453523)) (node (lf 2072769) (lf 9298023783451228373008) (lf 118760409792580) (lf 2072769)) (node (lf 778319) (lf 1008918479200059450) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 882803389875388466) (lf 2023615) (lf 2023615))) (node (node (lf 18143888187405) (lf 1080971124630487086) (lf 115461069619236) (lf 18143888187405)) (node (lf 1646665) (lf 918839887569354780) (lf 1098997070428012626) (lf 1646665)) (node (lf 15638257831) (lf 1080977173957705806) (lf 15638257831) (lf 15638257831)) (node (lf 3522847) (lf 1004423676739420234) (lf 3522847) (lf 3522847))) (node (node (lf 88255274414891845003001860) (lf 112163608395811) (lf 882796791798988838) (lf 88255274414891845003001860)) (node (lf 8781650092016033906830) (lf 112162668757032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913489) (lf 12818087948) (lf 62129856913489) (lf 62129856913489)) (node (lf 3539279) (lf 81371108376588) (lf 3539279) (lf 3539279)))) (node (node (node (lf 598033) (lf 105564055560256) (lf 882786895388770324) (lf 598033)) (node (lf 1098979476296319124) (lf 783705503087001616) (lf 107764488208452) (lf 1098979476296319124)) (node (lf 104575551798932480008470554) (lf 918844287226544180) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 14497079332) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946329107) (lf 89620667629596) (lf 990873288056635412) (lf 1946329107)) (node (lf 175930450911294) (lf 7896134284241535614992) (lf 1098986069003436100) (lf 175930450911294)) (node (lf 1013431976714764448) (lf 1080976073640771648) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249050849) (lf 14497079480) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 1080962874132160564) (lf 118760543928356) (lf 221199)) (node (lf 118760746303684) (lf 963882480913006620) (lf 118760746303684) (lf 118760746303684)) (node (lf 108807456308923179341512744) (lf 1135039061183922288) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326251) (lf 7248412735) (lf 3326251) (lf 3326251))) (node (node (lf 1035927981061849222) (lf 1135017065582231619) (lf 8560280133385698639910) (lf 1035927981061849222)) (node (lf 1728595) (lf 981894675969933352) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 122609640030220) (lf 7986896979) (lf 7986896979)) (node (lf 3408215) (lf 882796790993436684) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 111063023042572) (lf 1138821)) (node (lf 1581231) (lf 1008919579315667022) (lf 909834881834975274) (lf 1581231)) (node (lf 6241804309) (lf 1080981565829988392) (lf 6241804309) (lf 6241804309)) (node (lf 8121131109) (lf 882786897200971796) (lf 8121131109) (lf 8121131109))) (node (node (lf 1171471) (lf 837759150552727568) (lf 101165002211348) (lf 1171471)) (node (lf 105565532897460) (lf 9297942718657935556624) (lf 12348915792) (lf 105565532897460)) (node (lf 8389369947) (lf 8043744285419708792884) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 909832139229970470) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 712727) (lf 13691805736) (lf 801731996492808228) (lf 712727)) (node (lf 125907840344261) (lf 819740897712603164) (lf 9003056051943247773766) (lf 125907840344261)) (node (lf 1990851) (lf 1135012667536113728) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 1044942872669577284) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140627507527822) (lf 900827140340645946) (lf 127557845188644) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 9298167905236374257692) (lf 120410416439435) (lf 120410416439435)) (node (lf 137454927306954) (lf 9298140915524447191126) (lf 137454927306954) (lf 137454927306954)) (node (lf 3408193) (lf 127557845188703) (lf 3408193) (lf 3408193)))) (node (node (node (lf 303109) (lf 3457393) (lf 1044943972181000204) (lf 303109)) (node (lf 102816619602099) (lf 1080983768276009050) (lf 1044950569250865194) (lf 102816619602099)) (node (lf 12618104422856248573974) (lf 8265006131814288850990) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147479) (lf 105013293449236) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973581) (lf 89619862323216) (lf 101165002522644) (lf 1140973581)) (node (lf 1581243) (lf 7084387473004291375120) (lf 7748524331441874059332) (lf 1581243)) (node (lf 139103322218653) (lf 1008918478931623990) (lf 139103322218653) (lf 139103322218653)) (node (lf 974943) (lf 14966784042) (lf 974943) (lf 974943))) (node (node (lf 3959644171) (lf 878301994572759086) (lf 101167015542820) (lf 3959644171)) (node (lf 118211393167559) (lf 7084360458003596869660) (lf 115455969345616) (lf 118211393167559)) (node (lf 15638241477) (lf 8265123239698251857992) (lf 15638241477) (lf 15638241477)) (node (lf 3522841) (lf 990900776048754758) (lf 3522841) (lf 3522841))) (node (node (lf 15101075617) (lf 900825483422752832) (lf 828760199111524390) (lf 15101075617)) (node (lf 61028197556295) (lf 963869282075574312) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 105015306608690) (lf 16175194343) (lf 16175194343)) (node (lf 3342663) (lf 747678904554258444) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 1098993765584617484) (lf 13355835527)) (node (lf 1387172460461703188) (lf 138549404860536) (lf 891810588123512882) (lf 1387172460461703188)) (node (lf 123159866687688) (lf 7896026217641687826484) (lf 123159866687688) (lf 123159866687688)) (node (lf 1693423836756623476) (lf 108864469516324) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 14161191059) (lf 112161126055964) (lf 7748524305053594992660) (lf 14161191059)) (node (lf 2072733) (lf 8043681215233716191248) (lf 1098986069003206724) (lf 2072733)) (node (lf 1827023) (lf 8855446063959214129210) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 122610043469874) (lf 2105473) (lf 2105473))) (node (node (lf 10478164982626875817996) (lf 819754099167117364) (lf 12348915748) (lf 10478164982626875817996)) (node (lf 57729796874311) (lf 8265006121918684200988) (lf 1044956074325377116) (lf 57729796874311)) (node (lf 16577781927) (lf 1008923977966157910) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 122609103372362) (lf 3309861) (lf 3309861))) (node (node (lf 30239321546759) (lf 927851487487967304) (lf 9002893904764476096550) (lf 30239321546759)) (node (lf 62128917192783) (lf 900825483422728232) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323242088) (lf 122606686879756) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260753) (lf 97859890610188) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1138699) (lf 117660831105059) (lf 945837291111481364) (lf 1138699)) (node (lf 11437512784544503578646) (lf 900799095143464976) (lf 1044942878038360132) (lf 11437512784544503578646)) (node (lf 138003542139091) (lf 8855337974269622157364) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 120952655151140) (lf 16980598971) (lf 16980598971))) (node (node (lf 172037) (lf 98959536488483) (lf 972892978165727252) (lf 172037)) (node (lf 17248559289) (lf 927820696129224720) (lf 945864778902536262) (lf 17248559289)) (node (lf 843877) (lf 8043708263219759530048) (lf 843877) (lf 843877)) (node (lf 17248821441) (lf 12819300460) (lf 17248821441) (lf 17248821441))) (node (node (lf 778263) (lf 878304194132918326) (lf 111056043720740) (lf 778263)) (node (lf 127557845983428) (lf 112160655999004) (lf 127557845983428) (lf 127557845983428)) (node (lf 132506789388489) (lf 8855401038958056620110) (lf 132506789388489) (lf 132506789388489)) (node (lf 3506479) (lf 134148203872319) (lf 3506479) (lf 3506479))) (node (node (lf 7046766631) (lf 119860458373155) (lf 1098969576329019430) (lf 7046766631)) (node (lf 6107586579) (lf 1135017065582231592) (lf 6107586579) (lf 6107586579)) (node (lf 16846332147) (lf 120959097602060) (lf 16846332147) (lf 16846332147)) (node (lf 3359067) (lf 1098969576328445964) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 120958627840012) (lf 1138823)) (node (lf 1581201) (lf 113260637388878) (lf 1098986069003108394) (lf 1581201)) (node (lf 7852499013) (lf 1080983764853276712) (lf 7852499013) (lf 7852499013)) (node (lf 112434676557187077582389300) (lf 1004413777510744084) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5301739535) (lf 900809545336029200) (lf 1044916484390076436) (lf 5301739535)) (node (lf 12886417588) (lf 7379508356586416799760) (lf 1098993770148298834) (lf 12886417588)) (node (lf 6510321693) (lf 8265123228703135580212) (lf 6510321693) (lf 6510321693)) (node (lf 17249050869) (lf 122610043371558) (lf 17249050869) (lf 17249050869))) (node (node (lf 14429642899) (lf 119857706909736) (lf 118758396182564) (lf 14429642899)) (node (lf 1026932878649893058) (lf 927827290380107804) (lf 111057922818122) (lf 1026932878649893058)) (node (lf 1876069) (lf 1008918480139583560) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 1098986069003108415) (lf 3195149) (lf 3195149))) (node (node (lf 4362346525) (lf 963872585778118714) (lf 120953527566372) (lf 4362346525)) (node (lf 8634058123378647646346) (lf 837765192095219752) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1639371844329750628) (lf 9298239994716249522262) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3522881) (lf 14967046252) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 945866977925742604) (lf 4630618117)) (node (lf 102816619585683) (lf 1135026963804553306) (lf 127550597431338) (lf 102816619585683)) (node (lf 135804250415303) (lf 8265042160611307880494) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 1099000914557960212) (lf 7986798647) (lf 7986798647))) (node (node (lf 44532435656717) (lf 89620666974236) (lf 1044936278552674324) (lf 44532435656717)) (node (lf 16980074677) (lf 7379562399781945344016) (lf 891820485607211076) (lf 16980074677)) (node (lf 1135030266232520860) (lf 918839889582620730) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105583) (lf 12818448426) (lf 2105583) (lf 2105583))) (node (node (lf 10537361547) (lf 927848737299611694) (lf 118759201587236) (lf 10537361547)) (node (lf 118210990497927) (lf 8043591149838238384156) (lf 134154915053648) (lf 118210990497927)) (node (lf 7047274567) (lf 8855446071655795523656) (lf 7047274567) (lf 7047274567)) (node (lf 3473693) (lf 122608834936902) (lf 3473693) (lf 3473693))) (node (node (lf 319523) (lf 963875884313002048) (lf 882806693175001126) (lf 319523)) (node (lf 131405532717255) (lf 98964099989544) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 14497079391) (lf 16040943791) (lf 16040943791)) (node (lf 3260747) (lf 882786895388639244) (lf 3260747) (lf 3260747)))) (node (node (node (lf 891803995751956615) (lf 3359103) (lf 1098999263142838284) (lf 891803995751956615)) (node (lf 134702591025331) (lf 7084252365015470014480) (lf 118759201833010) (lf 134702591025331)) (node (lf 15034163400) (lf 837768494790950964) (lf 15034163400) (lf 15034163400)) (node (lf 2056315) (lf 122609103093796) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 963859940924637212) (lf 9002902902068126203924) (lf 14161240211)) (node (lf 516151) (lf 9298059812248247402512) (lf 9002956971651933814852) (lf 516151)) (node (lf 12987084341976450695200) (lf 8265042170506912530496) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067521) (lf 122607492759602) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805813397) (lf 900827139937992756) (lf 107757508788260) (lf 10805813397)) (node (lf 5436416069) (lf 918844285615931420) (lf 1099005866923688040) (lf 5436416069)) (node (lf 66528037642343) (lf 1008926176989413466) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227943) (lf 115455096930384) (lf 3227943) (lf 3227943))) (node (node (lf 88859811084653856798556166) (lf 1008916278633300040) (lf 118758396526630) (lf 88859811084653856798556166)) (node (lf 53331750363153) (lf 981890277923356712) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577380161132188991568) (lf 108864469516300) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3227987) (lf 115454224138252) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2885902347) (lf 138551552344099) (lf 81371108507668) (lf 2885902347)) (node (lf 101717107859607) (lf 1008885487810969616) (lf 118760544862278) (lf 101717107859607)) (node (lf 138003407855819) (lf 963882482523619380) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 14966161444) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 99516339626131) (lf 107214597963816) (lf 9002956945263654748180) (lf 99516339626131)) (node (lf 1597507) (lf 963849493148254224) (lf 108858899562566) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 9298086860234290741312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 1004411581708681284) (lf 3195139) (lf 3195139))) (node (node (lf 1319055) (lf 927841589735833654) (lf 1098989367538040868) (lf 1319055)) (node (lf 58829174300683) (lf 8265069172313467502620) (lf 58829174300683) (lf 58829174300683)) (node (lf 128108541542600) (lf 8855419053356566134862) (lf 128108541542600) (lf 128108541542600)) (node (lf 3309875) (lf 118761349439570) (lf 3309875) (lf 3309875))) (node (node (lf 58827831894059) (lf 123158994116704) (lf 97861903990826) (lf 58827831894059)) (node (lf 102158438020456222074355730) (lf 123158993305640) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880243) (lf 12818677772) (lf 16577880243) (lf 16577880243)) (node (lf 3539291) (lf 111055640805388) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 891820483057057804) (lf 1204363)) (node (lf 131954281660560) (lf 1008923975214694486) (lf 118760812396586) (lf 131954281660560)) (node (lf 1531287651155066948) (lf 123153356161064) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 1135041812513980596) (lf 945837291984273428) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745239183) (lf 927831143100301328) (lf 7231925398996240449556) (lf 11745239183)) (node (lf 11584834533905444192282) (lf 8043591143241168617488) (lf 134154915610740) (lf 11584834533905444192282)) (node (lf 123709890977997) (lf 1008905280631341108) (lf 123709890977997) (lf 123709890977997)) (node (lf 1056891) (lf 1044926379995160614) (lf 1056891) (lf 1056891))) (node (node (lf 188437) (lf 123158389325864) (lf 97859890659364) (lf 188437)) (node (lf 1026932878448541828) (lf 85769960357916) (lf 9002956974950468698186) (lf 1026932878448541828)) (node (lf 7047258149) (lf 8043708267617806041160) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 909835989198389318) (lf 3375377) (lf 3375377))) (node (node (lf 794657) (lf 1008908582051905594) (lf 134148204101668) (lf 794657)) (node (lf 120960038027460) (lf 981880382318559272) (lf 120960038027460) (lf 120960038027460)) (node (lf 1957999) (lf 1080983765390327898) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 120953527591004) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 14496169996) (lf 13221666949)) (node (lf 8929061900174174208146) (lf 123156242038880) (lf 101167015788594) (lf 8929061900174174208146)) (node (lf 135804116066455) (lf 1008918478394753070) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781975) (lf 14965620772) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 878297595318222876) (lf 7453367392674450538516) (lf 1543675923)) (node (lf 1581237) (lf 8043645186436697161744) (lf 972888583340376132) (lf 1581237)) (node (lf 1826911) (lf 918844287629197370) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 122610311200810) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 981891932828155950) (lf 107764488110116) (lf 14698373275)) (node (lf 7896134315035445444742) (lf 9297969746852769595420) (lf 127550597431376) (lf 7896134315035445444742)) (node (lf 6912794663) (lf 9298239987019668127816) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 111057050402890) (lf 3408159) (lf 3408159))) (node (node (lf 1466531) (lf 105561169854499) (lf 990893084232089638) (lf 1466531)) (node (lf 1071978770998051014) (lf 1080963973643681832) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8855513644349823500462) (lf 134153237332063) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408207) (lf 945837291111350284) (lf 3408207) (lf 3408207)))) (node (node (node (lf 139269) (lf 3506559) (lf 747678904554389524) (lf 139269)) (node (lf 12416622741) (lf 8043483056850111528976) (lf 1098997068280528946) (lf 12416622741)) (node (lf 51133398212635) (lf 8043645206227906461748) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615675) (lf 14965932068) (lf 8389615675) (lf 8389615675))) (node (node (lf 1946329107) (lf 1008895937198424092) (lf 909808495837659156) (lf 1946329107)) (node (lf 1564855) (lf 1008918476381487120) (lf 1098997069488488516) (lf 1564855)) (node (lf 123709890961569) (lf 927853686309896256) (lf 123709890961569) (lf 123709890961569)) (node (lf 8657969249) (lf 122609103994954) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889489084564) (lf 981883685752750132) (lf 1044942872669356068) (lf 990879889489084564)) (node (lf 128106595147973) (lf 8855337961075482624028) (lf 1099005860212736104) (lf 128106595147973)) (node (lf 66528037642281) (lf 1080987069562355808) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 120959097602128) (lf 3162411) (lf 3162411))) (node (node (lf 127005875298439) (lf 1080973874818842696) (lf 1098969576328790054) (lf 127005875298439)) (node (lf 12396644407632502259728) (lf 1135012667535654952) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1990771) (lf 5369225228) (lf 1990771) (lf 1990771)) (node (lf 3424597) (lf 7248052236) (lf 3424597) (lf 3424597)))) (node (node (node (lf 111061010333835) (lf 89619861667856) (lf 7231871355800711905300) (lf 111061010333835)) (node (lf 135801968418983) (lf 6641611572038928285712) (lf 111063023091786) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 112162266611764) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558125) (lf 105014500868134) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 98966516703378) (lf 105557613084712) (lf 1098997066267262996) (lf 98966516703378)) (node (lf 680003) (lf 9298140877041540218896) (lf 9002956972751445442630) (lf 680003)) (node (lf 1876163) (lf 8855419045659984740416) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 122608700489796) (lf 3260675) (lf 3260675))) (node (node (lf 1269903) (lf 1008913531129298998) (lf 127550328799268) (lf 1269903)) (node (lf 12175328519691862294538) (lf 8043744272225569259548) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255283307) (lf 1008919574282502222) (lf 8255283307) (lf 8255283307)) (node (lf 3424567) (lf 1044950569250971730) (lf 3424567) (lf 3424567))) (node (node (lf 61026049810471) (lf 13691805816) (lf 111063023042602) (lf 61026049810471)) (node (lf 133605361344659) (lf 963883575726948392) (lf 133605361344659) (lf 133605361344659)) (node (lf 9224480056519836713138) (lf 81370236092436) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3318163) (lf 101167015542796) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p37983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc9c4549d82ba03faa4dc123100a1cae420872aa3cb172c8a241e58aa2079239fc73f02e1420e84191e4a9331254a3551cf8a0a187a3aec8410eb91fae40587ea8eff21043bf507fa0fe473a105c6cd0416063aa03c0550aa20d12968c507003a4ffa8e5c4c10dc6135a8e4c6e3092e03b4a3d940729294216842841508224312842d0ef083a4b42202c3070809420e8e5841d210941fe83f9083083a472283fc415082241faa4bc49728d552560cb949382520532a48c41525a5523e09e809b031d058636d84c529060fa43f787f110b2213c40087e702c2135aa46c129098a520c1f487ef0fe2216442787330fce05340b0c1610859522e36d849728f652260cc9487901a52160a6873b8f321ceaa35c1a528d5520e098866707d211a226dc4c109b552062a38576a8ff16bc2d68514a8fb201441fc841107d51ee2608199092e135aa3cc90128d6247aa3bc5470ae551d63b9879aa8e744149708413269151c635a86bd0d3910162fe8404a3c3133431f8335088d473e84591e10826473aa37ce371f12104c78e440581b21012a36c06515a951ae26086e309ae4fc4175546982560fa42335467983e019458154658a0e00740f347678f161d9a18fc39b063d518e0678406a8c313342648450a8bf132c2668400a8bb153c2a586cc845706ec115545b860e033c20253eb8dca4faaa2cc3070809515e40e87118ffe1c42a2ad03320760eac82353aba5724b0c1d592ce8ed306f42a381e28e1317549d587688bd30254102453d8a7a17a413584f703b21c2440a54538da218343435451a88a512aa27c51d0ad151362dd85b70a29512e0dc807303f513b637584eca893512496d8353256151261ac834d2605511e2c181b900e650b40fd9445a73e1c52a21c6d30d0d51060dc807903f51e863ff87a0a87f176c2ec86cca87b1a6c31046778a06141433b543b89f613f433b46278aa2189aa1cc0f502990f0e26480a1078550de37784eaa86b168c16c809504050ba636b82e8a867130436f83db09b150c617c8523061950be05a8adea85b01cc9e7542b8a4a160c0dc8073039207e4a14d39f0e91509e18184cf099a0d12a11c6ef2845509603c81f88ee7211c3b95423899206bc2765421814202eaa0fd1b703d644faa0ed41d0a521494973541da2c214848b1541ba8364b342939342a837148429192cea8330364204426f85ae09baa0bc6f90f394d861699360a82b00c418641e5837a015410481e4a82709cc3135411827204dc1c9540f87b60f3c56c540d8f1a502e42c8768a81305e40c580baa80f200ca02c84f0e69500e2ea93ab0f79500633586690a294ffe0de81e48c4f06f431353fd8b1a0e541c880210ce214529fdc1eb23014fe62968572a7ef04ac23553f58b4617529f9c5a3039a08129d7c4cf01524eba9f8c7951013202c40453ef85ae07342d1820502da09c29f6c66702620a8a9f5c5ad0d994fa626582dd0cea1b329f3c5fd01b208f29f2c5ed0c454a7e27b929f0b354f8e28f81c6a7c314fc025832aa7bf07ac40cc1c50e1b01b43a586f990921c32299c6f9253614bc935852d253a14cc80a46f990321be2411c3ab2511206601791488dfb1b9434e46f98a2e452494e81f1038a4a242e5835b0a2e1d2c3a686f90dfa2064411856709e6165a9ebc35b27ad4f763af874ca7b719b434e53d98fca216439353d7816a4f562e583e0a7a707c40e253d18d02166a9e7c02b016a021a9e6c7a50f354f1627b929f903e211c40741c3836a070a0e4c1b5006a072294cc5cb252716042cb52418b06165a859c30d0b361ec63cf875f9072208a37ad3c50ebd14ce8a48035253e06d428b850109fa0c2429987b1279a4f0c0e492412166090c066823f05324814039858303f61d7c37a881f0c2a166a3d8c2f909fe13f43a486f50f62107420b841121664a6494980cf080e1164236928100ea16041bf53cd8376145c2969149253e091c0e453cb8c86047414253c9836a07229e3c7b1278b211c3cd53c38a52092c0e453c18c86047422253bf81164ef63d888470e294eee0a4808ca7731cb44058842a76f0b5c086863104e2194c3be885910750416336848081ff041400880fea76b1324276459d8a8e09dc02881e68b3316742788598a76716042cd431d86020d8c18e53b189e6159a9d0c0cb0192063a3a9c56927421d4a9d7c5bd07850c6618083188eb7133c1e147098e121d6a3d6c7ff0f594eb635885d510ae4eae42c882ca753211c3d853a786020c7a3d2c6f50f494e960668100a7471e949d0c847102d4e261809388a73f211c3af539d84be4e429cdc01f02054e663d387b2a7230bb414b47d98b064e42380c7010fb14e5e29b8328a72b1be440c47758e021dd23d3c6f90f4d4e4e180831ca723207c2cd538f8b364e363d88847103d4e2e36985d48eab21243aa53898a620c7a9c3c02f00563f523dcc0cd02051c1638287b8a70b1d544248760a7071b643275381a0ce097c89f537f908e1d4a3b1c8390ec54df60678102a6f7201c390c8310e414de60d3815ea6ef045c08d8026a6eb046408a8026a6e719b409c84808c4f01540f342eb85a60baa310c62709fa18829b8c13702720e5a9b7c41708164a5a9b6c273052107160da81c4a6d727cc9b4c3e913d94d9e68b83db15914d961ea83cb1a894d8e016802b005e3eb29b0c1a505d1) (ReplayFast.packedGroup 6 0x4fae59e8ca118fe4fac63883d507b2327c55281ad09d6121c10b8c63032e535c3ca873929b5521e19783c0a86f32940d7942309d650dc2258193093e536c6498c990e661fbca6053eb967a2edc6508c7f27d6318ca4394aea9b7127c64c812b29b303b40a65487a9ae1e543c58809194a175ca438c9e8d470cbc1e286c5088d175e65281ad276a13aca1b844b093e324ca608c988ba3175c35185d0a9af065ca6ac6e105d5534e25184eaa7ef1c8c3ca421da7ee0b3c10e54c3895e530aa68c78f05d5531e37182eb27e2136210ecb3d298e327c24b821c98af025c1d8421d967a531c64f821d154a03b4a4b8c5718c5533e2968576a99b20bc2ea421da98e327c59e8497043a4fdc16382972295087659e94c7193e4fdc63f84870332129464c812b01da0534a35940518c6200ca5186df043a3282a65c7971069531e5db94c7295e121ca64c1ad09d5531e9fb94c9035e0a5ca63914aa99313aca63c4ab18fd5316a5e84daa98706a4275472d8e5a1e52a60c12b0cba52fe1f48468a97b202441954b980d22a929fbd4b927ed52ee3de871ea97301ac5db54b78b560812a5ac65d08d152c634494a9906e200a9fbd4a927ee318ca588c9f29323292a58c1a9296213aaa59c1a9276952c62568c7ea95332949fb8c6318e22cf4a5494b1291a327aa58cbb7035a52be0328aa4a95b1d9c3a254a9967a52a465254ab874e0e841c184b6a953065c36b82eb0f221caca468c9f276a112c64980ed291f043c091548d8dae065c17587951012521e24c91caa907203c40054698e0e20029fbc2c527ed50de24384eaa84b1c0c3a1541582e2204a62bc199055e086462b8ca10252521ca1953f7a7224fda9fec5b107894fde59e80ff01da41929f5c065042e2a929f1c5b10bb94f7e1978446a7a31b549e1c49929451e263c4880ca7771e04151539781b217f411f50b3801a006408148618d0e1484344420b85c2082a42fc4912919217617c90b282c318bc0b0453d836e14f242dc02f27bd2166261946889af1b6c26b485780664eea427c52127a12136265948e9093130ca41466b8cd64faa18fc305063d17a616c85e8908f1324a1b42e985a60ba2420c2f9282920e62c494249063130c9fb480b85f64e5a3ffc03927851fd60da93e28f330c149fe41c1836a0702101c2d9040507ee0dc81fa83f306e40fc438185fa0e0226cc4c109b10c9617d832486570bec195427185ae09c20ecc1b703b1075e0db81d6840b0b64102437d85fa0df2150c2d50541080616c8200838f06d40e3422d837608b2173c2d305cd0b9616982e4861b0be4186432785f60c9a194c2fb06510cb617d832c87ef0bfc1fb44678986119a235c4c308d50ec626383b088cb130c232473d8f321cf23cbc7990f2d1e263cc87888ee31e643b8472f8f321cba392c7990e4905c640581708fc3202c3f0473990161ce23e2c80b0f891e2e40587f48e47202c391472d90161cb2005c78b00151d463c587508e3b1e2c38e47138f161c4a3bcc78b0ef11c0e3ff87028fa31ffc3e8471b8ffe1c6a417c831105d1f0e41887c28edb20c43b647df90821f7a3bdc8410ef51fa642087e8906f213c42647f1909e1fc23eec84f0fb91e0e4278782901f2164407470790b21c1a3f7c8590fdd1f9642c87e48f7b21643de478190b21e023bec8590ef920ae41588368ff720ac3fd4133907204ca3e6c8390f991ed641c87b48e3320e438c47cb90921f2a3a3c8470e8d1bce42386f28fab211c3ea46b190c21ac240ac85b0d61204e42f86b090232174358480f90ae1ac227bc81109ed1d1e40784f68e8b205427b4743902613da0b8c74502e11d063a181708e7b1d1c0b847318e8205c2383c73d02e104ce398813280171c1c00547038e06002a37fc6ff00151bee37d800a8def1bdc00546f38de6002a39ac19909821364401884f0e6a04a40a6884d0cbe1a1c40088590f02092415154a7874e0e5aa52c03f274d0a7e16a829e85470b5415142a585aa0a92234c4c308d110a62628428885b1314216442b898a10aa217c4c5085d0ed626383b48767131c1d9437b85fa0dea1bfc2fd06fd0de617e8378a947130426b44d38982134a26ac4c109a9472e0d291ca820b132c08244ed899213b2a31c30728c5504e2a89412a867068ca1953618dc64d82a20c589288150461829410a83317f4a0c54a18a4a07229f6c2d527d94f8617d93e0a8cb14bc18e537389524dca106c2e104190f1e26783c686370c0418d447d899611f218bc301062d0e66182839887270c141c94391860a0e421e0c4cf07810efe26783be878b133c1e2428385be0a0a143c2df050d0a2616f828888030c1c20042ab85ba0aaa0f3c1bd03cd078e0de81e283d306f40f44239837e08e211ec1bf04791026183840888070c1c20141e1837a07821a1c303068511262668448888f13342234445899a1112140c2df05010a1616f8284848306fc120423b837e08ea11fc1bf047d0d16181834486830c0c1a0433d86060cf219fc303067d0e561828394872f0c141cb4407860e101a220c4cd0881110e266844289d31324274448589961212240c4cb090111fe265847e8907132c2415371860a4dc2273c4c909cd139626484e489d7132427554078606501aa2fc30728bd144e2899464a78313349e053e7837e4f9a9e5c2df279516760de859ca93f)) (q (ReplayFast.packedGroup 6 0x538eaf48e392b8e090ca7155e98b0639faaf3c1c12bcb1d3c38d8086abc717cc11d55e1aa3e022aaefc073011557762c1944aabb71c643a655d98b963a42aebc3530a6e5756024832aaba710c4a2d55d188620d84ae7c545068557360678100ab9714947505529815a54a2ae4c2df05b60a32ae3c2df05b60a3474255c58b46174aae1c2d50cbe203a64cc6e103423262565d5c3159634841e98ad095970f6c1e78acaab872b4c69183d11a6d5706a5881c4ab7f0ff422445f78bf617daadec65f0d1156ee857929104964512adcc039038156de37594c8ab6b06b427655b382fa1212a8dc0992a3555be245865d0daa0664ab79508ab6301ec1d055798346025cabc84daab5f15541b455ad827e19d424055ab8136027401355338dce54caad4c1290cbe0a8a423c1af108d569e3208288ab4b1b5424584d8ab4706b49da559f8dc6567aad0c1a307a254aaacfc1a307ae136aacec10f0c5e10b2acdc7510e8956669ba802704620a12acbc3d507922de2acac3cf16bd09c6086863104e1564e2ae8c26ab2304742244c298cba30a2ac7c62f0c9d034e06b80d3031d510e32e848f288554de0ce82e895df029c2d8953695ab2b545778d3d07a63492577c3cd07b2360a56acb0715de0f2c56a558d82720e24241558b8b7a02a41e2558982ae4e8269cc03f02012c0eac48b031afe0f3469c5589ab122bbc1e48ad4ab130f5c1e88d24ab0f0684a1a86e128161e34175457b82561244a1c45798af213e42bd53f58b461ccc39b940b105e4fd2ac2d37b01711d063a080b8a8d31304087946909b555eeabd813b0471560e02381d8aaf74f9cabd823aab031854127557f81d6064c0a6557daab60532abdc5fb090152a624a94a8aaf30ec43e1c7c3100d55de0878170aae312540cf9570aaeb033411c5573823a111aa54d443295250caab8d4a32adf52a43434c298daa30a2ab6c307060a11faab5c38b027a120aab4c3832ac1559e30a80f52209559639e87c6aac704ec0c755618d661adcaafc4832abb05fc3ad555b8e721e1a398c72b0e61556639d86868e6b126439a5557825611a2aaac17f0905554e9ca84f6aa1f0ecc1d885372a1e0dfaaa8c0372a9f0c34043954d8e3a1e8aaa5c1fb008e552638187648c73039431c5547a72a1e72aa2c1a92a05550e39595418f220baaa73c66d29cd54fe19983c0aa7b4e84080442b821e0fa4215553b89f6142c31155398fd22012a5dd4bb076154de19983c4aa6b14b43115533895613aaa98c7f1100554be0d484ad2a05053e175814f2a5b1ce43ca552b812e02e2a94c5c1043d530e37394c2aa4f105409147758216042411587750dfd04d609a8137004d1d063908740aa4b1fc43df55238a62188aa90c59b2a3f1c74414551d8c761b32a8dc5ab076117de2fb86ccaa3316ac10155178ad254569ca874aaa2717943a355118f2a202426d550f8e0a1d0aa86c129029d52eea5d80b8aa171b14106550989321b5426c5507900e20bc400940b0b464fd69fa81ef0bd15416094865f0549540e37584eaaa0314c49c954ff8dae53f6175868929f720dc3c754f98e3a1d12a79c13929cd531e0d294c6a98b53142e954efa72a2082a74c371076131fe3708c7ea9731b9c25594c8a9631d443d154afa8161c7a9fbc09907654fae33a8484994b03b40914639824e0532089c639022610ba31bc65f02520b5424c86d50332130440088030f02501441b82a5054605340a786890d0e218403985830bca03042cb881f273e1dcc3a381f9045618dc2d4880e99430f6ca634c578b42315a64fc09707660d4c2ea4c9985d64fdc05c4c938b4631fea6b94cb0ba531c63f787328e771cec42a4c63826211aa614d4b109b12ede2d985dc954b151c9ff421d843a2edc10d94ae843b31c4614821d154a0b3c3784b3d8272120a552cc29193e31fc10e86b7194231c459e8c6303322a94a774c8b8b420ec2552cb3d07b60f3c5528c8b29d202843ad838327d531c6179821c985331fc10e86cf19422edc37386ef194a318c64c94f3192631c461494b8a9ef0c241d34c29992631c42b094df185153d62a88342a9e731fc64c81a9043a1bbc63186e7194a32845db8c9318e20f2c1ec8c8b28422a92649c4ad0352139c2258c93033a043c17487910e56048c03280dd154a057ca75c17f01753266650821d0dde1b9c6528c9918fd30a69fa82111851326659e8c63032e535c3ca878b0e721e3c41b8c9929d553c609584930cba11aaa75cb3d052e03fc076849b21693266243849f193204ac32e8469029a1054a2154df906a1e5ca6ec19d29a9087610e82cf29ba537ca758c9ea9df125ca6354ed8b4207c42ea54eb967a125ca74d46b18c5539e1c18482a9cb1494a71d4a129c34f742cd54df98fe087425594c9154a01945db54dd858e08729f5c48d1931087663f8ca5043a175c64f93eb18c60694a6e8495298d537665083db154a0f3c6459437834e50829f5c2c50439175e0d484ad09d508765db821d194232943698b3d27d6175c64f849903321364a638801100e318ca05882f042e083c5528c290b464fd40f685e88baf4fac59e8bb7194231fc65286d3286e318ca6b87950f261e2c41785d718e215849fa85d518521aa42d08c8b275e0dc41c18c990256124c23545d7976e175ca575437976e085c552943700d231c2a6dc8330ba9) (q (ReplayFast.packedGroup 6 0xd041ad80b50b960ea41f04f71a53259b497c83a90681386605a808c938f07c40148517038a1d3c3e887490f4a105420784fb001e00341cb8395075259bc70c80b5138d386627d800f072a0ea41cb8415081e003470c89c789f2132c99e8f71266e4be423a83430772271a7dcc005010938661ad93d487df030c27e851709f20bfc9af919d20b6581c1f74dc180ea021a1f7d4a10e9206d4061802905fe0fbc8f680470de601cc91c43ef801a4ffc0fe942b24710df627e84fb0a2e13e41be9107221241d47e2942929421d243a787110e360fbc86e839708b237040f5908727fe07f4a1590969b833f143ea85e309f23704874407185fe031403886f29b8302d49e78005001201b41fb8351084e0d0c86943ef80ea59921bec4fb0a2e13e46e0837d07de386483c90e103e20e540e283a90e9e1f449eb90ec9c3313ec28b84f9081a3864835907120e60e5c1ca847308b258a41d485e309f242647dc881f1f76209ab14ce011bfa07bc832905f2977079c9ff820904f21b3486fc4dd08ad42661d48817103a3eee3d287d50e3659bc8348343084e41b41fb8009279d3ee628b906d06b6172c2cc860b0ad538660f881c50e9e1c4438d8e192c52436274ac139090938660f881c50e9e1c6c3a487d50f4a178c1cb839508b20ea4b378e19000a001c9e783f7084e0d0c8664e1983e207143a487a5075259bc22c874f0e221f542f18e1907ee109c1a190cd06b63a5270cc1f1038a1d243d283a92cde1d3c38d840d00124f3c86681f1038a1d3c38d93cf09960d0c1dc8e1921ce439423a89c7887259e21f7d10b20ee437c2f181f127a60e5c1ca87490e9e11641d487a50faa1c44b3790d50686109c87583f706b602d4003806c86fb0fbc885907706fa162484c437da7a61d249d481b50bc601d417f87470a6e43541a083a906f90fbe7dc83ef2752207c94c906c87df160403a82ff2cda0dfc1d483e907de0d04834853706a6012419589c72bdd3ee62c0807503e207143a4874f0e9a4ea438d875f06fe4f3c045859b08b2123c0a186790976439a6e0c4fb0a2e13e417f8fc71f5a3f240da81f10bc659d42068fc10e921d3c3a6874b1f861e94388875f272a37047dc85372c5e1d1c2c094ba9b8337146e08341068610e4b3b8fbb072e11d41dc9679831e137c22b5677a5323ef2b3ac1f10a2e0712b39c749038959c612390a2acdb01d4b36566f8a6e0d4c0248328acdb16041be56258a6e0d4cb12566b84e6079ab34c2530479599e29c9582acc714dc1a98568acc30d6c2e58566ac0f06d40148011048a598493092a904e647b40f580472472581c0e254298486091cb3190a7216e08fc1398299210e425c0f58583038a50a4a255665a79e43a2b31c243048e08f485356618486091411e9260ab23190cac8565f802e0e529c7c0750b024e3c1be565d8a5600f49e4565bac96193ab2cc5290bca071cb2bc22b2cab1dcc3a441d184c218820e7c1b7039e0744a12565385d21c1c3c6565184c250f20a7c197029d593eaf88812ac9b160c2cd564b8f2e2112b24c22d0ef21d12b23c6dd2c8b193cb21c8452c831e5c175563f8dba0baab1ec4fb0a161872b1dd37f03ad58e628284fd0aed58de10d8574ac6b0b8416d821e909f160c427563388b60dfab18c35906193d7e7af95deac5f0d6c29b80490ace01b41e98328ac5b070cb15d3dd0b2d58960249624ac4f14dc2e59626ac530d6c9e780b5000a01b2b13c34f0acd515e03694570acd1fb639e87ed2b3958961d583288e1301cc3a4874f0e9a4e7c38d875f03f2021c9e785970b36168c36987090bd1588e29b8566ac43022ca8f93b2a9df146429b834f0b96159ca778596a7334e641be429b85361b2c35d961f85c20b6ca0485dd043d58760069392ac371d9438d95deac330b8416d9409043d39fe2f894589cc31a049d94e418182030c7208e7f1cc1585e0398eb0ac2b1eb43a156138b1252b4a20561186b22102b07c0c70de55836087958f2c174ee4091560988da1002b01c03d2c05581e03995ecac0b003400c8100ac07071c3a796018f420c32affc23b0472141400c81e8abfb040c1678624abf701cc04355c1ab820c32a5dc53706a601243a4874f0e961e943889395101601b42b3819b012e170ca5d5553aaa615a2afcd5150acd57de2c18746853757a414d55f58b120df27afcf5f02923862af9c00d274d545e28f95170fe957c6263809902e157be3d386f6abdb1c0c3a755e985be0b843b455d98e921d3c3a693a90e361d7c1be808707a6165aae5d52d0299571e29794a49d4f01d4750c74f0e36022a74ec53706493a662e585969d2b02d40364e9180f216241bf4e3980ea022a6e6c3630af120ae17d80490e050a6e75095e91c72373474e851f2b8e090c14d803927921d343af95d90b2d185e41586169d1f0b7c16d82949b9b38e4ae58dcc9d0f0d8c18b4e858be218726e6cdcd1d4e571c1308e849b9b0a6c6e6841b1d31373671c95c704860a6c01c93c90e9e1c6c20e8e871d2a0e6c6e68e911d1e57ae03a93ce9d2b107474a8e8729c70d8c740c52f062d39fe16e82df1c0703642fe82408537373470195c71d4257a471c82651d4e14a412c8e8104865284a71874d0d021d7c2cb8e7f29421d3c38d8749273e00d4a15944b00e6577c14d85a3010e06542f4814d0e721dbaa32c03f28c9) (ReplayFast.packedGroup 6 0x3a6440f8827273e1c6c0fc95fb03fa02b410f82c705da3bac76f8f4f9b4212346d34eaf8b0601cc01a851f1ec63d3c40f8827273e1c6c0fc8eaf2bf53d3e2c1849b0b353d062c18073006a147c3cd87a30f3e4e7c38e875f03f257ec74c8eaf83fa02b47728e0585da087a27ac58300e600d428f81b5090e53f4702839b09ea58c43cd87a30f3e4e7c38e87510ebe57740fc95fb038a3a642cb8129032a17249fa814c89eb3c1477f8f1d2d320bfc2f184f49c0f3abc7034edf8992132c24984991b313abe9ce8eae9d4b031c1164e1787565a2a1f8d54d01150fae1f583f11c2e3b7c2c0807500563e4428c8ef11c760fac1f88edf1c2e3e447528e5e9de31324265874f0e9a1c6c7784edf9dbe3cee0ae8f1584be03fa778c75f0116166c76bc1432cf93a9603a85192532394ea8f93ce9c2f385c01a8e769c2f3e4470b87a30ea239dc71dc51f27a5385e7a78e171f2239dc0f8851f2ce6385403a82fd036a147c37980bd020200fcb188f149c67147c0e24e1780ea0bf4a7e8f831f22090c77882551cee3b5c0da80352d2a031c3a486f31c2b13342678049008e3cdca038ea49c0b057426484cb2cfd2b9e318880e942338eca038e5293df5a140454705aa9a0c321f8cf911c2e27bc1f88e110a3a00dc1a5830d0f364ea470e83ab2cda38ca1f8c2fd1f223d4c36486b9099a132c2678e1d07560d3c5738e330bba14642c085cb2cda348c5088d771ade1ecc9d48705061e4e5440f87430aca16542ef83f10c0a19e4a2f861d21ed2b9e70e818d02f6133c05a80bb15b127be70b8f911c2a27bc71984cf099a501c702804703de00acb448e21036e01d417e8f530a32160457388172cc23872573c6f307ea1d1a4f7cf911c4e01d40158f3b1c220d6428e830d0f364ea47a0837e87d70fac4f78e2b1c2e38dc57384171c213d4e26684cf0a7214dc70294071c292b9e7c88e2715ce388422d8f3a9e8316047194f3b831a05ec2658e1d1e7602ec1ad95649e7738740c6817b0996133c1ae8e1501765a0a573c30100ea0bf426684cb28323824a2f84030376141405e8019284e385470e802b0756012437b87a72cdd27be1f5818d099205ec26584cf13de3e24a7e8f411ea63cec1ae80bb15ce3d6479483ab016a2bac2448ae895cf0fac4f78f891e823d4c79d840d15cd3cee26484cd089d2b9e7ba818d02f60d7479d80bb15cd3d4ea7e8f531f35559605a8ace9ea710347bc4f41a9fa3d042068f529f1327bc1f5969b081653f420b8f88876355941d8569ba9fa3c742068f04ad33133426785390a6e3a2ca038ef6ad2f0c841b453b3899a133c74b94071e593dc626684cf1d56501c79d4f47819a08fa4f7c3a329fa3df47c886c90d7213342658fa11ec617742e58d5907d235423b3ce9b280e3cc21f5cf910ece3dc47a393b31e1a0e7c01b8f9129ea3df403a86c90d7213347d083eb07d227bc2ee8d5093df172c7b143eb8b02147417e84cd099627bc6a6837f07d64ea4382879b103e1d0c18685590b2d4ece7a3807529ea0e7c9d9851d006e102c7ac8355061a1e8c38e808b0992132c24884971aad4ecea7a84c909963c1422d8d57092a125c6ae82cf16d13d1ea7a8f411e8e102c77d4f718746527a3b3d4f502f6060c7158e1702be388471985190b023dc43dd93a90ece1d4440f93b30cf2381c70095dd29420a64121969305a15a5628f81c8ad270bb470556918be6033412e823ead1f192cb46c83f10212b9e05a83ab15cd3e4626484cd08a23e42b45c04b0a7e0ca237fc7010dfd5a2626684cb0806517c00c8505284d2b9e26684cb099e2b9c1f48ae8ad0f067c36d94a328fa194ab42c14301fd4efe9df837ead0702d41d58ae8ad0317cc11f567b873659eab3fc69b096d59f633c84b6acf7132c26783930722003c27d93a6acf353ec34254bb899a132ca5d5677899a132c267833d067e140c00b8398aceb0b3c07f566b82f6060c0af566581325462b19c199297a1362b17c7190e1d58a6a6682eaac0f1b7c1ed9433297b52f42ea54cda99a1e4aaecc2e92b2f53ec343559585da4db2a7ec4cd099653aaa7ac5f128bd53ae0678402a9770c1ca0c54298496071a6edc2ed0521373e6ed94071b9d4f5e36b865d29f94f5602a94f4a1bb130424a860b09ae51f432750d3ab2e56545ac5099aa8e159a81dc17329d540ce02581d69f77151cb354f7180ea58ca3c1c8150f060a8a73cc0750b0257624e3c54506811ffe36285dc89eb4f1474c43ef8cda11f21bec1b50ffd021601f8531062a0c4c297800d001e0044014837d082a0fbc042905d082a145c7f081f109f607143a5939509f2271c27a9661208d271e0f881c50e921e943a787110e964e544e390330686109c3a6875f0faa030c1fb8459072e40ec94c9046938f58bc8234085801a003c008802906fa103c20a83ef010a467c8cc91931cf239f427d851709f2271c8bb839708e63dc40f79151297644727b8d18306b62f824e3c9c70e3a20a494c9182938f01d49e79182810b0034007801100520df420a83ef0a2e07c44e381c50e9e1c4438d934306b602d4036800501da016404249c7801a003c008802906fa10541f781f1036a030c28b84f905fe07143a487a5138e3dc429b835300920cac379842700ea114c9924f7183e200a40e2874d0ebe1d3c3e88749275200347b892ed2632)))) (q (q (ReplayFast.packedGroup 6 0x5a4e0289692ad57011ca0b56a999e60f4468256a7833a5a96b5282eaad135a248ab56a5ac96194ab51c61101e243fa099c1330df55a86029843906855a7e153823ead3b1afc35b84ab0d395a6e368860d0c9d5056318810d28295a1636d819f09b54e16b42913ea21f092488741d7a70a075ab4cc7590f5a4f82b49c27703cd5a361a6916cad130d348b25685869a4502b41c19d2a2159fe066823caa231b8c046d51126c102263339482800302340008088a82f00c40369417108159f6a3e84daacf75a343295099a1320c32b3bc0c1142159ce40796719076193ab33c0190481327e1ec8c9eac5b1494b16561385fa584aa34c19f28d1529e2c594a690bb148c42e55478c76551a850c1a12141135624484d4acb3091cb2c50dd8da2437270cc02b1c313a6628c8e98acc3099407f4c29891630a2abcc3d12af155c636a957099271b8464955678936559a778c1991de13a0e0d18e829ea7147c7a95631806a0712b13c5192c4d4a6628c9298abe30b64af84ca183463282a60c49129812166248885889af130426b53f385b24fcab08c6db276d56162959584ac0307bcb3355bf8c7656fa131c2632b91534e0d494d2ab1b129cac655f7832e0ba2a84c1992a11539e25294e6a9e7129ca794839837220e29b9c4cb26e5561601e830caae71474b08556597e20f445fb556380e6160c0fc554d88da0e5aaa3c5110a1e4ddc0138337088d472e24491caaa870e1c05183c0a9df190cab9546f8a82150c366545f8be6095c311426f8c6209ba575c4a32a891f0e26c87c307652b2e5758acaa89f04e424054278352139a97ec35b06a24bf2576c67115d95066029833ea5630d5c1a892b095db04e41fc84a709012bae5768aeb079a0f646be4aeb95da2bac1e58b00a7eb162c1cc4aed87ae0f541e48aeca7a715241a052b5809e063a930d26115be0f346a2526187ae0f2456c5251a4a20f5c1ea8ae0a4a32b7c1ec8d5ea2d733c41e68cd6a14f02642d583b4a1430b94a0685e89f1b04040af4f23834e02740c74f1d9f1a3c8c1a98f1c9f1b3c8c78e8f2306b64ab2384c5830e113e268bf835122d53c7678e92ca9e470d5c7914f838a72075a7bacf75048a092c92e4f75ace243b27b8cf71048e091486b4f71a142092c9284f379e6e498412590a69e6f091c12291089e470d641a692f49e3b0d6c1a892b49e0b17dc11f4efb899e02840c74ef7833a048a778c48d29453b2626084c51b253ad607680f1165d3aae1f4849121e1327e2d087950f261f144178c9e9d2716d428a4e8d893e0e0cab484eb02e605dc24186bf0eb53a0e04a83db2b0a50ca73bc09707a616841d94e658be6187272fc6b70d7e1a7272bc4cb2ac539362d0960689ab2124a9884d49c87065ca864dcb8db6563a508c5e504551dde12582491c85038e2aa946101c637b2364c7e510750dde130939081c70fac1bb94f501c6104ca308f7881c7038ca308f0886ef1b2401c80e308123ca426684cb099e1ddc78e824b082a3c14201945f017a007c2ef850b07320ddc77d47778d9200e428f80e301ba102426684cb083a0d2ca378eab060e5064201945f1db202f400c85050bbe09143bb822b04d2079a1bbc51f036a0bec0248f530e921e94379874706ee59ba3bbd6010eed1b2607186c91c9a107473e46c98d9253d473246c981c6104c72640e381ba10240c6817b099e1554741967b26c61b2405d80e31b96395c73b8a111cbd038e02482fb03e2147c0da80f101c6071c3a486f328c23d1403a8dec9d0751847414e8b8f5a1d3a741ce8329ea3e3420d8f9a9d073e342078f78942302d41d585cb15d910262048a109b9f007c1cc4a11899a133c50844098aaa3b2401781f10a3e133426793b308123a4c20a8413081e3dc46e794071d160d74298961d067d373e77b8f312cf6373c7918f37038a01d42c08ef08813102426684cb060e5064a7a840328be3a0c7b880190a0a091cb2c942704d23a340f48dcf03fa3cdca158eb48813030c06084091d2617f47414e3b805e38ea204c4cd099602f406184091d253db61e48c049d0713342678e829ea707c40e34f298a6e14e4a3093b28d931b2435c85dc9d930fac6e74e839d92501c7414e93899a133c74994071e51373e26684cf1b9d3d3e38987ae9e8312546bd4dc587d6371277fc1b90a3257da71fd543024513d67a78b9287d713d41f58f911c7e160c28c8e5f1d323bae4138eaf8e3650b270ad547289d381e2c194ee89eb39dc1f5c3eb1f2213d470380351c2a07c471d874f0e2201b405a8f6c9c3b02b4afd4e07868e59dc79b834f1ed9216e023885a89eb13d4703858300e600d47c8851f0d921ae470e8e990bba207c413939f0e3607e4afd81fd015a5a4c10f44f59c0e0fac27a8eae9dcb1e8c76fc71d2bf53abe26584cf072213ec1c9801f001e3e4436486b90bba160c01a851f0992132c76f874f0e9a1c6c3af95df1d32166c0a1867909723aba76fc583006a147ca5082431dca3b7c7a096309dcb209c38d95df028603ea76fce99294a3bfa27ace070b0600d47c8851f09ea050caef871d0e3620a43a78e992942090c9c88ee489eb381c2c180351f22147c27a95df0e2a1c7438d939f10521d3caee8e990b36528414c867904863b9417682d089eb0fac7038f9109ea160c03980351f22147c36486b90992132c2ee8eaf0b96) (q (ReplayFast.packedGroup 6 0x10548b1580387d203b487157ed83d65fb2c00c55f2f8546f68a481eb2379186e1e58c028c33186c30c947eafff07c48bd57fd93ea0f544fc57fb923623f4a4b88b6aff345ec0f591d6afef46e40f59144afeb4a340f791b8afe70a541299700afe32fe41e58bf0a357499c1ac928ca25744ac0f781f1221944ae89581eb2355476e8ed97d583de07c488a51dba2fe07ac8ed5703ae060d6cbea57ef808e1c32bf6c0470a4a1c36017870d038d5ec62fe97b0abcf01ccaf357eb8a4a071aa90c58300e6548404357e98a4650728e8c049008e4742bc5c19d2f155f9e36f94bca99b1b84a6694d6afcb2db41e58b64afc704a40a7578b833e5e2abe1c6dd2f860baabf0c0d308055f4e0ce862f2d495b8e292885aa18f43c420890c699e733cc66b97d319b133ce67983d52dc55f7e28f96caafbb14acae057db879e3442becc6e10ba55f5e06680fcafab0d5c90957d3879e334aa62c6df29895f469f893608b9f1b842e757cf87060f02be6c175030a02ea214c62f08515f2e181830106cd1a2632f81290d115c3e32e812b092611a2344d70f0d111e26a8487892a095b862a496e0aab74fb4aad857aacfb1b6cb3e8dca84df09bc0b282a2af931834be19536af8f12ac1d357c587a2334abe1d64b0ca15f069cb9590af7f012c0ec54f98c5618b4a7c54d9893653629e1c6d127855ef68f08514af77128c59e57b98c1a1b440d082e92f6f592cac757b5833a064c52b57b3834a136abd8c0d9080d5ebe250869caf5b0d3493957aba59e0d3497c57a9a4c22b22b7cc2b32df15b56b6a93b4af4f0f6c67357a58daa1f0abd1c3cd16915e860b984eaaf3f4f9c2244af187922bc28b5d16b1581459e1a89166af3b08cc2ff4ea58bca3a92b8cc6bf0d8a5c62bcdc0cf01f95e66311869caf2f10c41b457958a920d1289dd077049244eabc9c0a10781341636d86dd1a0942a612390a8ad4b1b74b5256a7805600b47e04819805e2062981c6dd2d4d4bc6017870d03814b1e963835b06a24c0a963d2f106a64cca958d2b1258e0d349785791a58e0d64999578f8a5a5cdabc6c549067913a60d684e8af0b13e4bc2578b83262d3abc4c6dd0dc234f2bc3cce719ca0f3c66f578589f616fa627c62f189d5d8e0cb97632a5a052abc1c58b07295596ab28a70af03003400780aaaeff29dc1e48a72854f03541538238aefb013c1a0577b8c5e5d02bbcc511080d5dde00f80fcaebf06fc4dc96b113155d0e076849b0daa5d0a11ac6bf0d8a0fe411a4ef1aebe1c9a044c4c101123bc239dc65d092604ac39d5775860e56b451c57738fd61e52b98c10f0c5e5cc2b05d60b0ca55dc6368819301da182cbac4ca583263292bb7c3f9094a1202bb6d72702ca522a11ac2350bfd522e076948aaed7125cba157698f8a1e52bb3c01b06815d967ba83511ee15d8e0cb82eaaec3068c1e884daaebf04ac383575d8a0a142c2df575b81d6514e0c9945305d55b0e076819d09360ba4a29c7910f2a1cac39c96c28e77053439d9452aeb304343188c3eaeaf04a4af85755ab861e32ba9c285050604649ff57518daa03ac24c9742acb754dc306965aae9f0434318964eae23126cb88574d821a5c9aba5c129287143760cf90dcae9303b461f5747837a06fc1415745a8fa1942ba1c19329462014401872b280a5b0eb618122ae83570c32f973f90961a1a40ac7f110295cf62a08572ae77126cb9cd5a9025255f2b9bc5410ae13a4e2dc8e92ae6b1b44305864eae5f0474b979590ae6712b4a6453b9a7723bdab98c0f10c2230fab97c5fd05115cb6183830308815cae0df83070bfa1452b94c233050944de1249136ae4f067c076949b28f55c96333813108d11a8611085fe8cab17c431146518caa1a8432857238cbe5c863058686ae3f12942414f8d888e3e34220571d9a821844639571b9ad218446405719890a05f4224571781e22eaab8ac0f101da2c8ab89c65d02565c46343970f8e760532b86c61504390a8632f82a08d0b20fc41b860d0d0955c60cf90dd0c161a9cab8570b89522cf261fd60b0c9d30f661f83d118795c2636d84daae0f0f9c2245705889613b2b81d22906b24842b80c11d05115bfe0d79532aacb1344ab256fdad5e0da2b7dc0ed01e22ceaa44d48909b144e60cf819b14ed44ce36d8c229e6f3cdc899913923393dd67ba918320da092489a4f4f8092575c7a7806c8d0b1a14353864eadf3090413351398492092c89c56f785620b0c11f56f58daa1254a5156f382e61202b78c3e908595bbe22594ee9f1b045c2034137803e04dc7c656ed890611f409d9458add71cb477b442f8c5e10bab74c6df09b55b9e36f84d2a2673cdc83a4f719ee244cab72c4a109055b8e1e58cf0adc30cbc2df47318e62048ab6fc67b101d5b7606095ecadb700bc71d835300921c32b6cc11d050d58eeb1d8748adaf4cfc1a992f699132a8c1e68c88ab8300f4ae050338a7e40cab6ac175088d5b4e0ba93b4ada3499c1a69274ad3f0354b4f56cf8fe21e3ab66c6070e8d5b2e01a96c72bf55b2601a80012d8f576c0e256c581ea522ab61c16502995b061f384228e6b1b5439a56bf99122a8c1e88c9cad7b29e453996bb879e29dab5cc05103cd5ade89f835722895ad61249060a26745b4834824922655ace252869cad6304fc15556af80aa4ffa679ccf307923412b56c261052d) (ReplayFast.packedGroup 6 0x50c47d54d839b060d5c78d4d83868e109471a84c706b60d440168fa91e723e642978545272600341a18dfb086202d47c3840f1d023e8c1cd8fab277a3d42212cfab31763c6c6c18fa90a5e10947a8803f098e130c262858106f21ecc3d398b331824e4a6c1c4251ea2131c2618fab0b020de49d4881f25311096c5d8f1b007e10941cd8fab063e613cae3851731863ea441085cb24823b0a212d8bb1e3600fc26384c11f561094c2793a7068e14bc7d485cb07ba1f243d28f99098a0d74aeb8f38884b10941c18d832de63e62b83c301061e5ef2b79cfab31763c6c26384c5098251947d485cb08ae0d1c1ae83dd1e721f24adbc7a52bad360e7d58fa331763c6c01f95b728ca3ea42e580dd0d5e131c0b1816f0d4a5bccaa28c3f1b055bcebcd80fd0196120408286b30d7e17745bc849b1b0956de272942709ce1accbcd96f2884b3e6421298bb1e363eac01f84c709861314a328fa90b9656dc6b58d77089654bcbbb9870ab6f3eacc5d8f1b28ca3ea42e5842509861314adb98c51b1556de7d598bb1e3651947d485cb1bf6112cadb44259f563e8cc5d8f1b007e0c0406e8dbf098e130c25f81630d4a13142608d891aea28ac1c393771f3251947d485cb1b3216c42ee86b50dca1bb46ce8cfd09360bac5c2879102a2055c3ef818f084a0ee4b8358c98dd61392adbc4c3098262cc05a8d2f1a6256dc56758c79a32344468b98c58dd64f8ac61c34731763c6c26384c509821e9c3e583dd0b963ea4c60c35f317f3ce4c5ec049064d62ee73d98b3098e1304ac2879d0f9662e61ef80b51bf556e626384c12b7162de2f583f6b16b07acbee58b386b60d5c7d48f1b28ca3e62096d39f00ee07ec09686f2b16317ac11558af8b020dfac56c02b00d962ae3d787511c7562a61af839b2f25629e36f84d8b0870264c2158a587b60f4c6434839837220e2bd4d7a91a2e0f44688589f80aa627ac4dc6eb0b6213ac0bb83c4a13f626c1258247213d628e0338a68b143019454b589f8aa20d02c4ec63f088d626e83382492261626628184fb0aed5c76b86971cb12f0194589557d825255f4a824a51ae1a2944308896aae1b182cb8658958bf217d43665893882e107483955b9ab0a62341ee40e181c256e2c48c54703cd623e564806517c162363e6879eb11717bc2f686ccaf6f1b74bdb82eaa96f197424786829dd30264a5b4ee79dd23b9c0c75889834a61f29d1c7910f2a1fa4404842f2ec2588c9d1880aa7b303b409193d90859621ea02878f05c9023637081a507aa0232c42c5a107a6174ac41c62f0ca5620619793df30ff06141e253bd9b824ef4b36587d821e18bc36e82eb0f221cac3f4883f1dee567420a864e885f043c217472d8e5a535226dc6df09b561ee197958ab0f31b641ed84db100a201c41f882f0c9661de35685d489b7068c1ed84daad6b5ad488f58758a5e4e4a2a6c54d0d9961cea378570b0e30e8c1cc84fb27260e9ac37c61130dd30d62d085a318695eb6bd6927cb0df087430a8c26b0db15745da586b837a0832644cc8918d22a5c1e58a9a98d30f641e98c689913322463758698342606aa85d50b05115ee649388f110fe248c47e97b91225619e2569426b0cb13e49c9404f809e0cfac31c1a105d56186aed95de993f06843708c9f05d5610e2d5951b30860812c2fc48f07d24d22c2ec1a12f85616e0d096a4b0b3614c1df57678a125d9ac2bc3d3193161560348aa6b0a70d0c027875ab0a315742b08c18b09f00fc18c584d8dae565ca9b584b8b1a0e42c24c6bf0d661772c23c56d0ade5002c22d6652a36610e3e2876e81c7038c7c855edabda0702b19c6df2c6560e61819838b0831b7c36a8d0cb07f36646d38493171960f660a8c2109262c6a0b0c48902c160462959810af6b066cbda4d058db23412b72c66d2dc95ca631e9728ae5f190cb9753f78b564fda7a9c02f1ea560ee2929630ae1719b4b8556d98c865b62b57c5512d5d56fe08b95beab1b19ccac643b1898e0ec2b24c1bb2c9157f613295fc8eeb04343ba57e7afce5ba2c1cc5490a293b96772830cb06f288c1f48a30b06b162c1c85365b06a4d941e48d46b06b4d946af58338d7e1b14224817d0901601603e847902815f96bf28b56ac0714acb015025882a40929aed35d300a41e29aec411083a41ba8f4d35d233207b48f452fda5fa4cb41a992eeb06351ac58854ad835a50828f3c55f16dd446688c81f103d6479a2a5c54b03c520e62c494ad107160beac88450b047608c5fc582d8b02160c8ff582b979e531c5f458298a3e0d4c024870cb04f03b4a295825a29e07ac8e153fba7f64772c11cbf7079e2fc2a58d42d288a558a8f5d4b123d607ac8cd54b183e252c2c10d28906b64a6ac0fcbe317d20f3c5f5581d813e02eac0dd81b29a95f6ebed8d18b037532cbec55f580f257d27f6cfdd03d63fb2c0cc1eb238950960259424b02f3f740f78fcaa23346540f79118a30f461c8398415233159760ed8294a963446c0f7919aa16342ac85d8411216151e6b2e94b12b09247ea3c891f034a2402c0ac51f26bd604ec09911103de4532c09c1f103d64702c08c5230a3a466ac07c51f0a4a14ac971580d8a964ffaa8bc53903da545ac05c43d09094a5ec04841d08264a5ac04d273082a49a28d6d6772359601e70b906ab00b104c8c557ef83d65fba8acd15920ce))) (q (ReplayFast.packedGroup 6 0x146c1ad85651c951f3e10896ae8ad737fc3e78e35065a00ec0e4835d062e0e6c2b5835b0b96146c73d85651ca915ae28d8dc906b615aa6ffce191bfe0cb401d851b06b639a26ffc7cf1c6a0d74196803b0a3607241ad856b08364e4c01f8dfe9c3300ec1968dc31e160d6c01d8e6306591f3e19685cb06b61f3c01d84c709820f743e487cb0f4a20847cc8e311e5d1f3e1ad803b065a370c2e5851b039239ec70c8ef51e420e6c3e785651ca1386619685cb098e130470c47cfa94a1f3a734c56b1cdd38d601d832d0a360d6c2b58e689c631a042cc4dc38a360d5479c87cb0f3a2102196c03b0a360cb46e18f1306aa3e5420b841d08223e7c7188f811f5210c479a8d290f4a1e6c71a830c9f53033c201846d07413e661a78d289b8737e40e48f9506b60cb401d84c7098202d41ef87c90f4a4ea4694837b1e6a3d341ae839b27263e7c01f841b1c611f3e6e18dd91b923a2c78d47cd8f9a1ea2196cf99065a07247ca83171cea1f3c05a8df89f330cb401d851b098613147898df9006e3b04208830d1f2a3d347c0879b082e1e947cf8d2908da3cd42188d4c9d8300dc1bd93c706193aa6c46830c9cc3131c26180790b120e026fac4c7098613142608d89065e35d2212c6e72b450cb60e4834706aa0c5c78941c98076109429781c9065a0d6c7d3432d8a5e0d6c7c7835b068e14bc27e832d1bea3dfc04283189beb0d1c18c801128b20d443dbc4311e650cb6297835b1ce613f428b84c7098a0c543db839b1bea3e7401a840d0d023dfc73087490e9e1d343d2871b0ebe166c2cc841b09e60f6471680872ba600141968f329cc30df4a508e2d048657323dbcf4906f21eec3db93a90ea21c0440f8ea91efe3b047308f9c9d8337d47cc8fa89d53130c26285e3081a0fdc7ce8415017a031c7168ed302ba0964081481d883638922cacf7b08623e2a0e4c42500760724760456b83e2172c26384c107ba1f4c3e587d10ea2208440e8f530ad6159c30684f30b2939ee26384c106f20f743e587b29cc7172c26384c10d020f743e588210b31386669487a90f9a0f726e8c01901f91f3e262835d1e6a00bc0f88f4e839307242e58df91cea00d46e8814303e202d426384c107be1f4c389871d1f7262b20e4cdd10a2e131c26081c907ba1f243d28d290f9e3cd41ae8f948f9f131c26083dd0f9e1fec3e9871d028638647318e7a9c33050c70c8dc92826092c0ae8dc2839307242978ed4839337440a18517098e130c260830f07ba3aa43e987cf0ea21fec73d8e631bf23e7c24e86150391398e26184c10aca398c6f84e7b8986130473a8e6f1cc71a0424e4dd18a5e13f426384c30982374473a8dc90b960f743e487cf0f4a4ea43fd8d2906f6394472a95c71daa0e6c737840d0d02127473181491cf637faae3c35d1cd13b5626384c1318d374627e8ed51ba2004401f80851b86379412594591ea61d243d28d291bb210c46f54dd19bf2172c26384c11ba20f743e987511ea5570637585dca82700bc0f897eb0e921e946948dd906ba37aa6e8c24b1b86090c1238103019a374276ac4c709823e8c28b85650a2e0724121824b048e38c47d58ed4a71f0ee4bbe4565898e13042e583dd0fa61f2c3e8875110422074a5085970b3213cc30685649d831094297803b1d8237d294cc03f083638b27d4d4a106fa090c9be8e2c9d8314bc7398ec11f4e3ea4a50837d0486091c7168ed31f5700fc3dc4fa9898e13047d1c74f0fa202d41ef4ec19f4e050c7608f9d1f321d3c38d8e189f330df40ae8e2c9d83050c01a84c309821a0424e87fd0e3a577c7604f878e3a3862754c4c30982129c2568d2e9b07112ca1344259d5200ec6ea8e4b084a02d401a84c709820f7c3e9871d1b053d469c7861529413a2e7458d289e73131c26085cb07b93c6e1258f529d87112ca11437b898e130c1bd4ea980761094754879d0f96131c26083df016a372428b80652b813aa628b88409d3b11b47a488410f364ea4744c3791f4d39eeae98e689c6b00f473a4dfb88223dfa212c357084a36fe1a88ef48fab1054707442586ae10947818f131c96375401785e30986131405a8dbf0e921d3c3ea871b07ee00240434dbfa94260ec12381eb1dba3b1ca098e88884b0d5c1a384251e0d360eafd8eb2884b13f427c843106860c9600c9458807700ec78d8d83084a38d426384c31b7e3ea419287c90fa61e949d4871d1a523ce46fd80b51cf63a741bd8f509d3b0e6c42b8fa29cf73a740f88e7a9d3b131c2628be117e20cbc5f94379898e130c2c08378864b36fc1928fa89b7f360c26384c11b7e1ea43e698b89b7f00ec78d8d83098e1314c60803b1e3614bc6c184c5290215dc754854527c23ce2694c4c7098a3a72192cd830982131c6df403b9f32360c192803b1b06131c26284c10f361e743d287cb07ba34a47d48361317d0c96ac28e7a8077109471a803b1b06131c2608f99064a145c186879d0f960f742e08ec30af23ea2761cd830982131c2128e3500763e641928517061a1e743e58dbf87ba34a62e58faa864b109471a832508323e8a192c4251c6a360c2098f871b7e131c26184c509823b0c3cd879d0f4a1f2c1ee85c11f56172c7d49299064a3ce42188d2b093e34a2192c4c7098a0c9429a8574a533130c25f84c11a2a345c23784dd30e50dee03a837a9d87109471a8d830076) (q (ReplayFast.packedGroup 6 0x50ba6ddc065181935b622981d50ad60cb401d84c51aa6582c20d987106c63e722b5c4c7098a36ec2b5838303aa35c42608d6d00763e6471a4dbb8ad60e0c0ea803b098e4f6cc5c8f991b0e5c346dd849b05922dea6ddd3db098e15ac1c198b9142e112cbfe838903aa072401d84bf1b7638a47bd8e0f0dd615e2c5cd3db0ad60e0c26384c11afd61ce7bd8e298822105478594651c51383e182847707f2383abfed3db0ad60e0c0ea832d039200ec26384c130e635fa9edc56b0706075419681c900764f6cbfe987388965bcabfed6f31f3a131c260860b0c22105c206841b1b025ff464353db83aa0cb401d93db06c6582cc38c41d08363c2a9edc56b0982131c1c193db03aa00ec3058d810cda1bf42bc53db8ad60e0c0ea844b0b2b3e64196803b098e182c2ca8d269f331b9c9ed456b83aa15ac7cc844b30e20cb401d84c330e63c8469994c316b662ce076960ab0e7072426384c330e635e4c4dc5790aee1514c4d5873865a00ec2cac3510b2a582e357816302de1a94b054595883610542ca8f2eb0e307542b58f9908965ef619681c92de600ea7ccc1d5065a5ef47ce84c30982366c01d8f991a5e182c3088417081a106c6ce8c972ffb3c3c7bf8e2d06220b34bcd4f339e660d2478757bd898613046cd8a2b03aa0c14196803b0c1618446ce8c9708ae5ef437298470d395ef626084c31b325ddcbbec2c319f95dde35781630d4a194cb2594d49e4f02841e24e1f8982130c69784c71aea3c9c6cc4e13a8ca387c1a884311c255bce7ce84170836571e7878e2d276f00fc9c9456b898a130c2608d89108e33e4196803b1b1a130c26084c51b121abc0b786a50c16363ca618b7f01da4ee432941d58076130c26284c103aa15ac9db8d890956363ca09c60b1b194ede26384c50982127c1c18d6c9f7335c471ac60b1ae537ee1ae83611bf63c3a6f2c4c3098a35322b5c1d5098613146ec856b1a99376626287cd8982353a2b5c1d50076128426283279aaa182c6a941d5865a072426184bf098215ac0ea8dd91bca0c9c1c88397001e01ec3e6831b1e1e36cc71a83c51f02137c6ab4e35897e1adc35f85b130e51f3626184c11c690c9e6ec832d098e1314260839b1e1e37547dc834706c23bd405a804907be1f341934f2787b22bec0508f269f733764196839b1e1e07540e4803b0986115c2558f210aee15146df4de59bb207542b5832d039205fc03e839707320e6c7878de51e4e16c41e283390aed3c9eb9b85710a8a0f126f2cdd509861304225903b276d3766261803b03aa3764225856b1f72379403e8f27072d37660ea8fb91bca00ec29384c7098613142608357108240ec697879b15f637d43d28059064e37629e3c6c5076e11227dcc1d50076130c26084df1b36182c3088d9d0596325a6f2c1d50ad600ec26384c3097e13046f284351f720e646ba8391001e01ec256841d2f3636ac0c74fb99bca10c47dc818b0d960f127dcc1d51bca10d42b584870076130c25f816302de13040c7807b2a9a3ee420e8d9b0c1636742588b85024605ac0b187289bb302d46ec4fb98986112c793c4ab06ae3c8669a860b1a6537960ea856b007637941c88411098612fc2608db51f023c9c6ab8349089634526f2cf2103aa15ac182832d039200ec26384c3097e13042088f7f1b6a37947dc8a2b1aea39447c084492f9a4ede05a8afa9f730c1422584ad1cc63b1c1cc8e511f0211240c283c51f5316c4b9b4f8188720ee40c747298e5250140a6497d883a387a0eac56b065a00ec236847303aa3e044be844b09ba128c6fd8305039200ec25f8f211d8e39447d498730b621b327d4c4111b693cd67638e5126ee03f422480cd0a8a3cd2790c03b083a104470f497d9f0200ec0e4832d0ad60754790846d08223dfc6f28305098227d47288fa91f720cbc4be4fb989820d5c68b4fa9898250ba7ccc34708ad3e0601d8e191e43131c2608f209e6b17fc28a41d58076131c26081d51e43127c25283831cd336043058d7e9c1f51bc28a41d588e611b42b58305065a072401d84bf1cd23c3c6d98f03082a383c0ea844b09ba128cc398e63072a16c43668e511d8f004c01180fc9cc7003cbbb41d5807638640ea803b03920cb42368e690ad60c1473184569d675ff44eb4e7b8a8a15c2734d4a51d0e3dfc20a8e2c9cc70cbc1a3832d039200ec26384c3098a3c3c7818ef50bc6012419387ab0e020fdc0638ec7037e394422481852e7a0f124bed7cd089107562b5832d039200ec22b8e19068e11d4239846d060a1a9426284c1065e5644ac593fd030a112431d863f0a2a004c0d981bf147e21cc4a0897d063e0aac3078605276e3acc77a899f03aa4f840fb96149ca3150c31d85148ad700ec2b58389071a386626384c11a8a12846decd4b0c1635222b5c03b1c32162c2c685030392130c260856b1b7a0c5c71ac44b1aad386626384c309820e146ba84ab1bff35e43058d7a9b7b170419681c9007612fc6e4844b09ba15c46de8f0f0d9a10cc6fd4dc9898613046ab456b898e130c260856b1aea370e1c28d568ad715ac22598988ad7162c2c6832d039200ec26384c3097e36f42b5844b09ba17743668d7708660e147bf831708223c3a2b5c58b098e130c2608d991aea1774372838509651596218846d2a9a142c200432d8ad600ec1968dc31baa15ac01d832d1b86) (ReplayFast.packedGroup 6 0x37fe64b83d91b6f367c3058da0992f2bf43058afe889f131c26184c11aea113c64b80a115f613042618e9c992f130c2608d57098e130c2608d751bfe1d6c2628d89192e0ce42278a2b060e075419681c900760e1428a8f8f0aea366c26184c1097e182c6ce8db70dca62526ffc4c30982113c2638d7503aa0cb40e48dc2992f1304261844f098e35d418381d5065a072464b83c51b8716c4b9b8f8e992f13042618a2b098e35d42628d8903aa07240c2989d088e1b1431d83bf12fb370c28a444f8982130c0ea81c91aae130426184c71aea37d42628d8914560c1caa1844f26ee0c441b3444fb13a4f7c362863b077e08d61c2851483ab0cb401d84c70986131426081d5046a113c6c48d7512fa10c41df85b11b32366c30586112eee3674bbe8c9692fb075411a84c7098613042278d75098a36246fd8df51bfe1d6c0508f2e8fab1f544be8f028fab10443ea4f2f8986130457d8e9d80ce34ba70fcf7f08221054ae34dff8982113c11a84c303aa13146c484c71aea37ec6fa8d2f0b6236641ec8afb1bfe50dc5c24dff8986130411a844f03aa13146c484c71aea37ec6fa85b1065a072401d81431bfe0b2c64b80f501fe387c7164dff898613045c28d9d096e126cc3996f29bf70efc1e086c518370614224444f83aa0cb401d8dff089e306c6fd8e87877e0f0435f8e3582fe121260dcdff03aa38d41df81d51bfe38d47348307046a07242608c1b094a35b41fc89f51d2538d62278347065a00ec1b0835d1e1e149c20b8e9d1f3935b626284c1156639a260dcdff046a072401d84c50982306c663cd950c163b2260dc30707f23a4c51f860b1485113e6ff823503aa072426284c1089e331c1838d6d1c6a36545218c1a9c6b37fc0ea8235089e331c6b685b1060e07242608e351cd212946ec8eb3183538d60ea8dff046a113c6638d6d0b72072426284c108620d0c00693931a9e12941ce4d6d898a13043ad83bf02fe10c46ca94e71a9d331e2278dff046a07540e484c11c6a35b41818cc70eb63a1c0bf8a431df319b42424cc79bfe075411a844f1c9613046638d3b094a345a663c1d50d7e121474a8dff046a113c71a8d6d086e0c0c7258e1309823be41ec8cc7094a3dec5824cc78b621afc243823503921aac0b5816309823acc25e8b6b198e3a4c16585ff18f60884ba593bb0e653be60ea8dff0b6208d42278e4b0982369c2528d5e9c6b392c26284c1199f3654559c4a51a9d113e11a844f03aa3cbc709803b039208d46ff8ef90c2a13046b6830315663a1c00989d7133e4e4c4fa8e35094e237a559c1d51bfe3cbc6b684370606384c11a81c902c6130435f8e951566275c5ae8cc11d2617fc11080ed2e752ace0e482351bfe075477c84871e5e384c6b68303086e1afc74a8ccf090a0f645598f7b82e65082667c5b10d7e058c2608a3b199e3dec5c64ab38d7e058c26088ab14c22acc7bdce930bfe03b47bd4f2f8392075411a8dff09820c1c227843107f20efcbc985b11d26275c45583d9147536461df97930b622bcc1ec8d909df3392c7348431089d39a61df83c10d7e5552725c47d08fe1afcaae4dff846a00ec26384c11bfe39a271ac49b00c703b40314e199cf25282709c13f27d5018e0b186a500c61a226ffc23503aa0cb426084c72e162ddc26084c701da582c6bf4c1b87f23a4a574cd731d1a3552031c35700c601ac77c83790f76392c3a897ea8f6f5014a684235846a0cb401d84c3098a1edc6c6860b1b1e530cc598b7e8f6f08d40ea803b098a16543db8e8d064d1ede26384c51f7116563738e34846b0cb40e4803b0896306cb7985790076072419681d5089608d43db8ae918365bcc6ff8df1098e3754aa286eb09d605cc23f83e7086216545bd8d8701da126c7098f0b06923cba6ffc75b077e05dc19c84eb0dd615c260dcae90076072419681d5089608d43db84c3093e3c846f883c31836130c0338afc95d300ec0e4832d03aa112c11a87b709862ba4b7984df093e3c846f885b11836367c1ec942115f9306e01d84c30c1601ac60d4df1898e130c6ff4ae98bb25cda3dbc4ab297254ccb7981771f321edc7d4875a8f6f131c2618d1f00ce2ba211ac44b03aa072401d82350dce1edc6f88e191c6b1284bd096e49c33131c26184bf13e6350c4f883bf0eb610dc19c818b1c1f500436647b78896072418b8235065a00ec26196f31e1e12842088d151efe0d243db4df1898e130cb9b85b11cbe38646a142358392112c0ea832d0076131c11a86b709ba1bacb7985710a8a0efc6de42359be207540e4803b098e130c0b18e0f29a638d46a489fd13fe2dbc6b480ed2e1a126c74386c50d7e3a4c11a83f90bfe33247bdc2212e713a1e1df875b08620ce40bf8671090938d63058e2980d62ff2707cd5b0c1635726f8c44b0076346c3058d1c9bab34943058d269adb5c641df46718ce219cc28a456b8b621d6a0eac1d50ad635b46ea844b2f7a072418b803b30e20cb40e484c72c16626c6a44dd583aa0cb401d8dd51f3a37c420b8f0e9be307541968dd51f3a15ac0e4803b25324e9a6eac56b03923a1c0ea803b1baa38a426384c10ad635142618d5713ea35b40ea8305039200ec21883f91d26105c1e28e0f1be138a620884171ef537566ea803b03aa15ac6b684c7098235147858f130d0210346b18f031cbe10c41e28e0f8142))))) (q (q (q (ReplayFast.packedGroup 6 0xde61fc83c306f23d2472a85cb2b710fe61aa8f8e87874ea43cd87b30f963ce4ac28e72865b00ec29685310a2e3d347898fa706aa3b046fc41d58d8a36dc6f241c98d7e13040e4817d02ea4ed44fa838330160f020e4c0130b621b2c35f86c50982111c22293df076e4e4c0e48e8d13ae28ec1ec88ab03aa3bec193c471073d07562608e8d0076180435581730356120ca7389bb090e613452141c993ea27e44e495a307b2226a01dc03b03920cb40ea83c307f20c9c3ea93b502ee287c1ff875b07823e3c1978fa895d319c4366875b0c760e3428a4a1f87f207543ea83c309ca128424f94b32846131c6a58cdf2d862d923eac32707f20f0c0ea832d00761ad43598a1f0faa139c0b981750906111c7958e9c8fab0f0c1fc849f0faa1b9c01d84c71b79287e0ea83f90faa1b9c01d84c7143e37d46ea4a1f83aa0f0c1fc83270d6a1f5419681c9062e4e4c24f800d09ce05d422389c71f1d25f635b86b53101207628285090672387a3eac1c907f21bac1e1803b065a075419386b707fe0efc1978f2e864f0fe41e184c7098a0c9c6b886a19d1a354a227c16b02c613146708b672bee54b4a6c432787f20f0c0ea81c90076131c26283270c16113c27293b5094205dc6b983ff0eb5113e01d860b07f20f0c26384c50dce2ba21ffc81d1d390c9e1fc83c303aa00ec26286b709ca127c250832687f30f0c0ea803b098a1304227897d07fe3a743ea832f07f21d6c6c9860b1b2a353c2528e5e87f307240ea83c3089e25f4350830701420fe43ea832f098a13046dd47d592fa00ec0ea83c307fe3a7422784c509820efc1e086c5030a4f7c6b68cc68d4300ec0ea83c307fe3a744be8e87007607541e183ff1d3a25f472584870faa037422781c9098a1304181832f0662287c338843f1d2a2e0466784c50982287c0b18e130eb6332c3628e930d425ce21ffcdeb007607240ea83c312fa2074227832d1f1e0d7c1df83c10d8a061405180a727be25f4180844f0786072426284c1143e3a4c1ff80270622353a1fcc4c5098222ac579832f07f2387a6f5c03b039207541e1897d103a3cd472594a51bd625f422781d5065a13142608f8f06be62a405a8de515e520761c193a7007e20747c5846d1e6b389420a8f769e570d7c7c74f038276009a74ecf070822105c7bb846d1f15364626384c107423512643c4a71a8925f601d84c1098e35fc30586111b020b2c643444f83aa131c260844f1a4225f41a88f2a92fb25f40ea832d0a8a3e3a4bec4c1098e113c6908341001a07540e493931be9113e1e181d5039213044be83071b220fe422789d71d26387c19c86710a2a0e342c74e1f9d260efc1e2838d030a627428a444f92fa0f0c6c883f9060e07540e4844f1b860c5c9c9838300263a4c1df4dc39e0e0d247954c9793ea1452227cc97089e36460ea84c5098234ac6fa84c5098234ac1e18dd9070636440ea832d03923e3c2a28dc29b2313142608d909b8758741a1497d87861314260897d1b8637fe1c18d4e9beb0d5c7834dc387860cb40e4803b1b8612140bf875b0b625cdc70f4dc387861314260897d143e288419681c900761afc33883bf0a8a387a6dbc6bf076e56cc222497d992e07546f2844f867207242bb443f82fe0ee424243c383aa0cb40e484c70986131426083c3089e36246ba8db71bca37d419c8d2f1b8610fc4be844501421ad457d83d91be236626e1c4c1089e130c0ea83c3098a36242638d751bca37d419681c91b8525f6260844f098607541e184c51b12131c6ba8de5067236dc5158a2d065a07243ad843f088a18ec4be4df18aee177221fc4c3098228b451584c51b12131c6ba8339280237d425f8187087e1b343728f029bcb110c22081850d8a0f126dbc4c10986113c01d8db71b39370e26184c1098e370c6ba4db7898613043058d9a889f130c262844f1b6e3dec6c74db7889e0f0c0ea832d039200ec6db83031be20cbc19c8e9d1c3e15c427686eb0b6205d40d484e50eb6111425d8385070e0e6c35e8e510faa004c79a444f83aa0f0c19681c90076530c37384e5276a12ac0ba8de51b6e111431f844f065e15dc64b444f898e130c6ff43c383aa130c262844f07863e646c786e709ca12ac6a64f99898a130c1e18f7ba82600ea1e1c1d5089e0f0c196803b1b6e0cbc6f884c3098e0f0c01d832d03aa113c6db832f0dce1394790c4ab1a8536de26384c31b6e05d40bb81a9088e1b141e28dff9af262cc5ba4db7a76a1ad435b86e7088e61fc6f84c9783aa0cb47c743c3889e3a740ea803b0986325c1e18db7296637fc25d84e49bff130c64b803b03aa113c74e83c3087a36dc9da8179039237fc707c4c70986350a6ffc307098612fc2d89895078a100421d833913e2383a21ecd1515ba0f646ac43c3897e568c0d686b70d761b9c27380d31be212ec201840707860f14285843d26e2063a64bc44f1d3a075419681c9097e325cad195b5035a1aec06984070a0a3c0a64bc44f03aa00ec2618c9709ca36de37586e71bfe3c8264bc44f03aa3dec9da817909563a740e4803b098612fc7908df1192e0f647cc85b11b6d3e661839895078a1d6c200840706720e1401185149ef7113c2558e9d03aa0cb40e4803b097e1adc35d84e10dd637c406983c508063cbe19c8f038ae23e3a74ec1d50076130c0bb93b50dd61b9c7908df10142) (ReplayFast.packedGroup 6 0x98e01d80630c021aac261816b02c61a9426282628d1f3384b618d548b2b130c2628b7f1d1a2d9a21ec063007610f42ca868e8bdf17bc2f8944e8d1f131426084c31b12353c1c18e4b0be21874298839e8b2b00ec21e8063098a13046ca84c31b121804355816b02c61a946a784a706ca2e0221ec4c3098213140318d8900762acc26184c1098a36243368dff2dda17c472543f7ac8221521dec0631d92018c26184c50d4236321dcc4c3098a3632131c3651b1d03be26184c11b35018e26084c301de018c13180a115f6130c260806518290cb629685dc84c703bc0bb803b276a112c2758263065a14c40ea839b09563a146fd432d84c603bc0bb93b50896018c050832d06ae36fa196c4c3159e01945f3426381de05dc9da84eb0896018c050818b0076130c25f83bd077210dcc4586cd0d1e1874298852d0bba0e8421e406381de02840c581770076180435786ab097e05ac0b1816f0d4a098cc45832d07ee4ed4a69844b09d612840ea84870c3a14b42ee89d3077e10dc9f480630786165452d83d916d9274e01d81d5077211b41a795910faf34746548b572ee2346a3eac2eb0bdb592c32643f784c603bc19683f70bda0efc1c683050c7e062c25f803b311613043ea8c97046a00ea3eac03b098207544fa85150a5a0d3c68b45ed8d7a10ec21f43f78142062c0c284bf0d9a0fdc1818339065e00ec26089f50ce214b42ee8447a4a2345a1fbc44908ee0efa1ddc81f24810cb61318383077e0cbc077817f29ce3a340c584bf0076622c30e84570659098e36280ef030a0ef4224803b0be20eec0bf826329ce187429883a084c71b140778185077a112401d85f1060e111c1dd85b10b6a16e4050817f0c021aac0b581630d4a098ca69844b2dca5e3c2f6834f0785098e2d885b50b7200ec26092510393345c4fa87d681df00ec30086af0d56058c35284c107ee03bc13181c9065e0f041e2830507060e344fa8d610faa17c43ebc2350a291f56ac89833195e121cbac864f01da20f45b5883726e61a1c6b141c98392098c22b43558a02144430e4263839200ec1aa8263089603bca698e8d0c021abc355816b02c605bc35283c30b2a1ece0358b148dff0d6c98145958c025d221e1cd1d16ae0d9624d955929b10d56131803b01de3a340e4844b03aa534c30086af02c605bc35284a10b2a13ac0b9810508620f141e1974916ad098e01d80ef1d1a072422581d529a6098c1aa84a109d605cc082843106c90d560e480ef29a6098c01d8e8d0896075425f8355090e13aca6481791a360f0cc45861d0a5a17746b283d915c50d9637f83c486ab072407794d304c600ec746844b03aa1ecc1e28437086200ec3108365007612fcc45861d0d9a14b42398f9d1e163e7c73785cb06aa56e23d9c03b03aa1bfe1e18d1a86cb00ec6da8db3082609946d5426380763a3422581d5078216542188e4b1c26121c03141d58a620c5a031c03b0c42090c68d8b6f1ad2018c66440ef87ee00ec07781d50eb60f042da85b106060cbc13183650bdb14c49c980130a290d9601d978f06ca0de61ad837884c716d401d84c3098228acc1c85310742355a0eac0ef039200ec26184c1060a0754225832f14560f1474982358a6214b41b441d5807603bc1fb81d5046a098c1b243ff8a5a18721b2c4c31a6600ec30086af02c605bc352836487ef16e419c83c484c70f0c1e2833904c50f0e01d85b1076e5e3c1a7cf3306aa0d3c77a437986ae3c3a131c35b00760d5ca678f0e846b115c0e440ef839200ec30086af09861a9426085f1046a0f0c26086a502de058c26186af00760de42f885f30bbe12fc26283ff146628d42f6988b05c20b7c16e829b1b6a36bc6d68263188e32d466681d3018e0fdc07781f50dfd17b626184c11b3600ec2f885b1076e4f1cbc78d9f02ea13ac6ad839b30a23cca1ffc6a502de058c357803b0c020ffc61f42639b56098c6d843ff89821a940b7816309861abc01d837909fa115c076803b0986019c1ab83ff295a297a1ffc1a90bae13ac18b96511db90f0e225832f1b36562c9fe9591188a3664659864f1076502c3be93ef18290de63008378846b00ec30086af0986058c0b786a509821d6c1e085b1065e08d41bccd2f1a660d9661f80ed16b6175c68a423589fa5cdc01d85f10be6177c1ad84c3098a3d247698f7f018e0fdc3eb87b51d11072601d84c3098a07241b282350bbe17cc2f88de5076e3d0c7bb8ecd018e0fdc3eb87b51cc23aea11ac6c52e5a16d401d8f8d065e0edc11a85312726004cc1c42358b6200ec26182351d2614b47ca83f906f20ffc6984365839200ec26184bf09821d6c1e283c3065e0ce40ea823506ca14b42ee83f91a5e1394ad194b3087a12ac2f643f987f23c1a2f6d423098633545ad96c31a690d9618284c30a2a0e146e495a31be210f211ac4c31bea274a0eac3050a624e4c18b8013046907260e4875b078a0e0c19781d5062e0d921e1d88b0be217b21b2c3c506720cbc3ad838d07060c1401d84bf09820d941e1851515d217b62f6818708890f0e6fa89c886cb0c142f8846d0a2a13944fa41d5807614c4783803b1f2a14b41fc8ed50b963e3a0e4c03b098207540e485310a5a0f0c1c1846d076e13946e183651a2d0ffe2e58f0e839300ec0ea85f10d8a5cb42da85b9039214521e1c03b065b14c4296832d1e0e)) (q (ReplayFast.packedGroup 6 0xef421f837900c6180435584c702d6058c352838e877b00ec07780630d56131c261816b02c61a941de8d430c0212ac256868f1af5098e07780630076180435584c7098605ac0b186a504c60ef42238d7b0b2a12b4347c36516e916560318e0e888f03bc03184c709863c821dec4c700c6130c077942319de00ec30086ab02c61a9427286eb0dce35e46bb83bd1af5098e07780630076180435584c702d6058c3528379088e138c1d3826289c703bc031803b0c021aac263816b02c61a9424f8262888f03bc21f8063098e111c24f8b64888f018c26380ef087e0e9c5b2443f8946509a1c7c26316c90de637384a109c9098e1b28d4a846b120435984e483931284082413d827a3c0a077c4c100c6131c0778b7700761804357816302de1a94ba48d7e81df018c26384c3098235d4643803b00c6131c26184c11aea03bc2f7861d059a188a077c4c70982018c01d853101de0e9c6a240ef8076018c26384c3098235d430086ab02c61a942438d45094e12940778d812bb233c2077c063098e130401d852d0a6203bc0e482191afa130c6ba846d09f2083c6218c032dfa08d42e58f7f1d3e3c3c0e6841319623bb4716828b01fd08d67d38e7503da3a8a0e4c03b0a62018c6c840ef807614b42988063098e13041bc8d2080c707241c7826300c6138c4be823501de130421f83831a2d10fe0e4838f04c608d403184e312fa130401d85310742345a1c7c1c900c61ad4271972d12fa08d4077838f0d6e130440e8595087e3acc28a838d0eb60284223443f80c60e3c21f803a8b2b072403184e312fa08d4077838f0d6e1acc01d84c12ad20e0ca7986950eb610fc05085951b4e34ec1ec8b048b2b130411a81c900c6138c4be86a116ba2e341ec8a6089c708d407780630d6600ec30086ab02d6058c35284c50982138cab494f30d2a2e041b28d9489c7131411a87cc887f1b9430e41c9846a03bc03186b70d6607241c183bf087e10c422841c98076018c11a838f098235840e4861d0dd21b946728d5f2eee157c5fb41c980c61adc26284c1046a353c271843101de0efc1c6803b13ee0e3c27c85310a5a0d3c0e444e3846a018c35a86b70787115c228832f08790ee6298861c846b03bc031823509ba3a3437786e70dd60e3c01d86010d5605ac0b186a50c3a14c429683b90896138c1e1834f08621a3c2ca8d6719ce5b0c5b6468f9ad20d945b745958aba3c3c7ce840b1efd138e11a803b00c61aec1c780ef0dce1bbc26e84e32ac20ee4225861d0a5a14c474686010d5e12fc0b186a502723e041a78d1b2c8a33421dcc6211d1a0ee4164859487731314347423581de3a3403186ef0dce1bac2628235077235446708d550076180435581630d4a0ef63ea96792c7d0ee611a80ef1d1a13146a9423580760e3c03186e701de18741318e8d12fa1804355816b02c61a9411a9427078508d6131803b0c021aac0b581630d4a128c1e140ef81de0e3c031803b0c021abc26181630d4a131426083b91b120ef4697832f0c9e08d4422861d0f2e0bac3748cfc877b03bc1de88450f2e0ee4261816309821f5cb1f8cfc8faf018c26184c10dda36641ec821715f50ef601d86010d5e1a9432743b981de131403186eb09860ee46c586ef19f21f5401d83bd0a5a3e9c2af8c0a8773018c37584c307721f5c698844b12f91f5e03186e7071e00ec30e803b0a6214b41bc43b980c61bbc37380ef071e00ec30086af09861a941dc844b0c9e187442285310a5a1e5c3eb837919a91f5e0b186a505d50ee603186ef01de130c4be83b919aa3e543eac03b0c021abc0b186a50b961f521dec0630dce0e3c30e803a8773018c373838f0fae00ea077c3b901de0e3c031803b09861b9c1de897d1a661f5e131861c87f306b427343bd80c6130c373838f0076137430e8531074e356a1c7c0630d6e1ad401d8601098617c41c783bd0dd61b9c37787d7087a0cbc1fc8d331b46367c68083d915fa5b0ca1b8b8887f3018c1de803b0c020e3c37787d70d6a1adc2f8843d065e1abc261816302de1a941fc8cd5187e019c0768abf286e2d323ebc6af0986058c35284c519f259146c645718d0e53ecb1f43f98c021abc0b186a52c890ef61c7803b0be2018c35b86b5098613142608d89087a0cbc69783bd088a130c26080672f9a2bea1dec4c1071e130c03186b50d6e00ec2f884c51b120ef421e438f87f2018c35986b7007617c421f8383071e12040be817f078a1ad426284c11a9e0ef422243f980c61acc35b803b0be210fc1c1838f289e12040bf83c50d5e058c37586e70dde0fe4197857116ae2db45a38b6f0aba5a922b8c57113ae5b0c67445719c523472227c35d03a90e3e031803b0d661adc2f8843f07060e3c2278dd8887f0efc21f875a889f3a34031803b0d2a1bbc1c784a307f313142278d54871f018c01d86950be2144428784fd0a0a1adc35986b5087a0cbc21f875b071e0e0c50f93c1088a4ddc51586eb094615c401d81d507f21f5a515c03b03aa1a5425e85f10c4203e47bb8f070826389250fc4dd077910f660d83c4877b0cbc22b4263807614c429683f880c7018c21e8263298616541de89d780761804357816302de1a94ba449d38c025912131c43d00c6130c26282630bae534c6a64263887a018c2ca843d04c63a3403184c51aaa1a8601d86010d5605ac0b186a506c9) (q (ReplayFast.packedGroup 6 0x383ec0b81f11fd938364bf9591144137fe4f68caf1bf356444ba488d911a56444524df58efe09c2524d4bd09a529066fa8a410dbe29226fac6d90db628f244ac20f112937ce463959111b137c6182830707dd20c66459525106137ae1808305073937a607a86152e2137662518dd4920316f4181830501520f1a44ac89500ca24026eac1392ad9374e2d883be9b935684a5796649b875a049cb80d5020936fe32e94c10da2182c3f7973e9b7b17e42004db59b6a2fda6ddc49b16d536e636684771a3d36dec4683e09b6b2c54a468bfc9b67066424694889b6343b4209933093a7427c4e94daf892a2ff26d6d48d14a536ae40287e9085d368e2f886249b3f43fc83882472149366e23684b6980b30141e88c1c9b3312940824d9380f6163a6c8d80f3022458428c915e9b1f0f6c39a4d8da1fa10749ac4d8b806e0c3225cc46d097135fe050809b07290ff61818335022e11141fe85149af300dc28e8539213135de37384ab09c913c601b8073010e1c5438e939f0f4607e4278830c9aeb1dcc5084d718b625e52042c319010a0c5a6b7c199091a13626b6c4b1074d35ae0d197089ab7190cb804d4d86b23854ab949d393a6458a6a1c46d2f6134ceb0d95dc9a4b0cbc79343f380920bfc3d286f307e6575a239c58d08e60e5a68fd895080d346e239984a99f311b42034ced848661ba66ad7c12795334e0f896da999f0d1c18b4187999e061c0c5817903020b7c16d828f1dcd333e0bc8181030e062c667825f1dcd333e6f48e671c4600e412182e105b63e4ca5085250e9e1d3438d875f1d7201cc9209529010d3336285840699971e543e283d30b42025ca7483a299931334a8e4cc787a6606a65ac20727fd32ce05097cd0d4532c636c87910f2620fc41798770ca532be16b810d0e791f763ee8802829f1b5c0958493029d32a604b9856992f18f4143828904660a5a643c4d92a6211aa638c1ef0ca5311e1979792988713e48e74c3f85165b6260dc5a318171b7c26d83db2979300623784008fab14943ea4b89a52e42c25bfc60b17712d36b86971a95e75ec4ac84ae9936626c40134ab38c5e570c41d9882946b4f2c2294a33818e62c2515c19d30f9287e147901493af035cbbc813493a7427c926824521952076291851d0a4e4d7a3edc03728611c1638280008faf00dc75483e48fab00d470c47cd8a0613ec2b947838a1214042b9477d859218823b3c2c9052d19fea7796af2db107fe297854506be15da0fdc6dd021e4ee4c4141d385b60a6c6d981b71c921d9c12182c905963ac46e98f112c2e00d42c194a128561d243a781ff273e1dcc0fd877d1e321e0c76d825f1c1a0304508826b03a6073438188b911fe24a40a382e50cfe5d523c1c77d1e321d9c16e82df1d8a380c12c8f01082a38323bec76704c23b6a3b3d5c91db51c26292962b30751bfe29c85668d5f1e54404959f0f2220fc3f481a5087e1b6c21798831b96019428d8049274512fe25f8e708d57547caef46a1837201cc3794695836e5092342c3ab17c519ee3cf875f248117be1ed8c02897f37cc2f78fa50a5212fc75f86a12d9512fe75f80730d0a14a434a8035036a36e426684bf099e07ac0f88e9b280e3cc417d86a10d56021c7d08f630e2a160ca908709288e52c409687470cfe19eca5082250b5214ec3c145ef8bde1a5626684cf008e01243b345ef9be63afc03986951e1a14c4a7a8f7d05fe1aac05e85ef018e38ac768803f2d2217cc12e8103057a1892355c035036a1bec38c86aa8d2b00d4295869510821e8c38e86ab810e1a8605a8f628d2b0d1c26684cf06b20d347c883bd1e611a3e1b194808bdf030c06085ee8d0b17942f185ef9da252ec7be45958dae0ba43c886850f1d075e039859509e213bc0eb81f88b2b07142ca874909e64e7c0fc45bb8a3e07c471d95152cc51656b1d81c489c72c740758bb484df088c318865f04de20ecb4d4447835213b2137c77d0f0209ba21fc4db08474fc4a6a438f891e21221bcc4912aad0d3e1f48615091e108c42487ef0fb5098e248857b18e221220b7c16f17a21b745fd416f97f61b6410c8bf882d708645e841638fe21f9a077cef10245018e17085bb0d9900ee263803b00c6130c13180ef098a35ac2258d1f00d6300201dc26301de018c01d86010d5e131c0b1816f0d4a13141bc849f108e05ac2258ced1ae25d243278b73108a2bac3cb94d51add05ae0778379093e211c031803b0c021abc263816302de1a940b58cf5069e5d245a4434f898e018c0778379093e211c0b58cd304c610fc01d94c329a604e42f786b30902187421885310a5a0d3a0b5c0ef06f2127c01d816b298617bc30e8531074d05ae031803b0c021abc35584c702d6058c0b786a5088e138c2ca838f16f5165635786fe871f0d941c744e39a4e5b0c5ac444781de098c21f837900c600ec35784c702c61a94336953302e65dbc0e484310596188ca9a8531069e274c692443f88a6098a1dec54506790de61bc80ef00760ef40d494c302721884132815e877b018c01d86010d5e131c0b1816f0d4a2d94ba48d4886f300ec07784c50d4a058c0b584c70d5618040318263094612841bc83bd16b201ac58b43bd81de1284271438fae92361a1bcc44b1ae60d945b9426381de00ec13183bd046a127c1c7423586f214c427381731d0a08d21c7c03b01de) (ReplayFast.packedGroup 6 0x1cbe26389ff05aa0224437892f0b421ac43978e55194923961828307090e124424b8a3911ca2912437c49b10dd2396ab6847d02e6228635984ea911b131c754486f93fe1b4432f860b0d0e21543cb886f057e57dc4d9486f93fe182c04486d10cbe1a1c4298739025255fc4b548159bf6286a331c0890cc6197c50146638112198c24d8a028cc702244ff8303060e280c368860b0d0e212c42a940b0f2e57dc44a89b3126a085c10c889d13f6243c73a8e8727e637e404489ff140627b4368860b098a5dea044c9ff011238646f884870cc62054437821b042e26cc0cb946b1c1a28f4441c55f2d4921be33180891be2121c70c8217123d2056044830726e6392c468466381120c1c9b98e4b11a202247258e2d02fe049470c82d513fe27dc44e86db033251ec73a880d0cc61304181830728d237fa331c303060a0f441e089ea89ab2054424408989aa0224a61843f0cc6211c43789b290e31b74c13486f93fe1b744688491304d198e04494c3087e13544ff84870cc627ec4688e2313d6084c49a85ab0132241c098866709860b5418183070dba065c43789ed2b2250544ba486f8dba2124b2087f68cc7022421f94c311a2022426a89ff0cc6225436c8487087e04c433384c305aa0c0c18283071d0e24d4393878b109227b4ac88dfb12ea27ac0c9974e8e4f1b6418183071d0e204c31786311bf227b2331c48729ae1e5439c80ed2929135604489f3087f0c0418284ab07390226044843f043628b44ff89070db622a47118a0b2fa25d8221fc1610112241c244946a82c338944fb408993fe0c0c182830714822b9c21f8a3d146205842448a23011251ac44a89470b5637ec50a408986060c1c0b08a232b22260c31882d501123854472443f95ce290433c82d513fe0bdc21f8871145a3a8c26084d514162404724893f1152168c0d183db09b6306c40094c50aae156c40786630cca4a7a26ac4c11d460b542d084d5101e198c33283cf0b4221c433c87272f66201c41781a505ee53142ea855712291c9e16389b289ab2004a3d8e1511b910fe52082d513fe0c0c18384c30cce10fc706894310261e2c26a897f2b2228841f4886e89ab130c520894313fe3834407872709aa0434652486f86f2135674d8dea887f290421f84d51c9221bc2d085a3126e1224a35889490df290421f84d510de0f3c33384c305aa27fc0b0848909a6200440786311492157c47b486f9c920b544ff816112f218c40448e1511a9135633384c305aa27fc1818305060e0584452888d0c62135440788012d0a0f3c6fd88a089ab16842d188a11202220a21fc1310cce0b540d183db09aa27fc26d88010fde0f6c0d184c30cf21224643846907da10fc4378ed30c62203c2d085a3140e240449d4ed389b6201c417880107b60bdc769880f0ba6581c3168581122b156c94f443f89b6203440081a306060c1c21f8ed3101e18a422481070e7a025404b89149da716842d1891592f2240448a443f89b620040d18631101e16842d18ed3087e2252769c303060a0c1c6fd893695cf290416a89ff06060c1c76989f713f63a1c4f9889d02c21304244866728662b9c4f64ed58c6225d2769ce491da627aa751c303060e18bc3188ea29da7131c52082d513fe0c0c18389f713f63a1c4f9816109120f3c33389ed2dce2b9eac8880115ce25d2762c3ab1d893b461808307258a10749984ecda1da10448604ec988220d248764ec586020c0c86b841121793afe1818305060e436c87183ab219d27fe71289fe90fb064c0cd887c925f0c0c183862f125d3aee830908d048e426a75cc10f1ded3aceacb95f69c1b0c0c183862f0c62383250ec4c509862872758c55f310525e6181830712f25644503488d86060c1c4464e5586060c1c087810d1ca9372e36d8303060e193c6e5892f8c62395248ac303060e24bcac8893a91ef0c0c18389152b2223da6f9c303060e18bc3188df29d5316acb274ea3943a56444bd4cc78b42331a74fc6e10ba9250e2d085a3141e24044a14e75812e025473a4e9daafe54b4a9b4e9b91c212c44fb4e89ab96618a4f0d6d3088505360cb812b0299277e32e86d70d0d27660c186cc87774e7c1dd438180161eec1c049d1836a14942c0959b2791273e70984ba920f08644d9489988b60e7c4f941d7806a075a289c02f0a4a58ac0e244f186020c0c95897cb09e2144c44c84ff2f96141c7448906913322644838957a3c607ac8c74899920e208e0f881ef222d13c6be58303060e56444e884f110460a2c4d98a2b13c1208ebe5890706060c149409277237a4b444808823139d13c6be5830109e2456c483830103e23a6c96d44f1af9613c4183918508224524183918512ae0bb44d9841304a2241c3bd80650f2222649b094dd13b256d44ef44f1af96241c0f881eb1d36241c8f192d120a248c40fe806509e13a6e27f85071d1358dc03288989d0f168c2d08e75926a24044f54e7386020c1418392bf08224c6a738c5230b2e39be3d888409ccf14fcbdf4e61a10a4b7c87f8413268d39564c495911451392e2528df09c930c0c18297929c5b0c141838ef89c570254714c1a3017126ce4d98e2586020c141d04e2386060c146e948958422225270fc8cb11d609bc463496b832625ac52883649c3312846f84e1586020c1425883a493ab09e40f3498f860a0c1c4c78e1313a9)))) (q (q (ReplayFast.packedGroup 6 0x44618383051356384c51c82f7060656441178a2907d24bbc216925506460444b244507803a0c1418389931c2627ca22dc3e9085a0594a5a43ad875a0c0418283a10112143c27f861d003a27fc18283071326280c4fb8e130c161254259933c875b27fc1818305060e0e7c6fd87270d490e7e044801d13fe009400a8305060e0e7c30589ab140628a470984d5147203f4c0188ea873f022428784ff0c3a00941808015060e4b3c998841308163b3499e80fd102a12b49b54089873e0224712801d060a0c1c3984089873e116c28784ff0c3a00941808015060e0eb4283840b0111141e0128015060e4d2420c80fd21ed0eb60128015060e105c208841d01fa43c21cfc45b0a0e143c27f861d06060c1418383ad0b0a0e7c0d484eb0d6e0efc39383ab25fe102c9854727803a0ae44ca439f875a0c04182839f073a27da1cfc3ad073e16146ea85070a1e13fc30e801d13fe0c0c1828307092a4c2c9a483ab0e4e388cbc98dfb306e0f6c15c88908e4f21dc1f48a0a873f0c04182839e8b0b16141d6c8151c4a141c01d850f09fe18744ff8303060a0c1c50189f30da2182c32e872707d227b4ac88dfb12ea27ac16b8631075a59ca393c03b13fe0c0c182830725fe3e141d589eb1c4637ec4fd89ed0e4e1facace4815803a0c14183883c88b70074182830708b6205441e881508b6141c4ff830106060c1c424860b140612b4522886f255e0eac50d8e491c4622cc1ed8a4c90df182c24384150cc5212640a845b0a1e13fc30e830106060c1418393ab25ae21bc1f4884913d637ec4f648498a1e13fc30e8301060e4b5c22d8815060a0c0c9d5886f07d227fc25688491c4621da424c9ff109221de50d89790e5e283a424c303060a0c1c7248dfb114a2124510486f86060c1418389f3141612b47248e231bf628b4454884987b660da40ac45b0a0e143c27f861d06020c141838dd50b0a4b8444c92d68b0b27fc18083050c160e7a22dc5070a1e13fc30e89ff06020c0c18283070b0a2124437845b0c1623acbba849125a64acc1f483ab102a28a222dc301060e4b8496b845b11ba126cbba486f8a1e13fc30e801d13fe0c044d5899d0c16123c97048498a1e13fc30e801d13fe0c041818305060e384c73489ab132a182c9d54585803a0c1418385850e63273c4c945858a1e13fc30e89ff004a0c0400a83070b0a4b5c30588eb01fa03b486145858a1e13fc30e801d06020c0c18283070b0a4eac39884b71c2626544d08e491c4622441ed89a48e630c0428784ff0c3a16141828303275627fc0128015093e1a9442483e90e622372424c301004a005446c873181fa03b486546a586060c1418384271bf625e450d977111a91616283850f09fe187400e89ff004a00541818305060e182c20a89ab1c2628e41f48a291bf6286c07e8ec48a0f143c27f861d13fe00941808015060a0c1c2c292bd2586182c20684151406141c85f80fd0cc712b45228663033e3954a4d45858a1e13fc30e801d060a0c1c3528585263e102c2838731107b129c70989928e63143c27f861d060e0c142c2931f0816141c18192ed06924c943528731095a27cc4e583e9089627b2398c50f09fe18741828585060e4c7c205850706020e84259472f8c6243722c2c6a50a1e13fc30e89ff06060c14183860b0c1e105c73984111406141c97484ad0b0a0d245228d8b08a21e6c21395910cc61e944c4880527c237d2352c025002a0c1418386a50822107407e90da8d4b143c27f861d004a00541828307263e104c07e90e08b0b0c141838411206d141e1808305060e4b0498e8411264d134e36d84d288fb0c0418283072576104498843ed860a4c621c7c6310c9d0d3e1818307133256444b7408981fa51ca00ec9ff07da1b4432f850f09fe022430e82d506060c1c2c2801d1bb20d3c4f9860b098611f4ac889ed0c5e617c1f4838f268e1fcc3c584dd107e1c9c409864b13f6167c2aa85dc88fb0d3c1f68585003a27fc6ec89f312ea18c424786d12e6a20f441b9722869f161426a801d8b0a27fc1f686d108fa23446f9801d13660674b219734803b009400a80fd08fa0b8c44a88bf0a1e13fc044861d003a0c042838307069e231c0f4907f039a22ea1a7c50f09fe022430e834f06020c1c1458b88869f0fb44ff847d01120a6418183071186387cac882d111b203c41a78847093e23722c2c3ed13fe0c0c1838e2513ee1614ac88ed521b9169e18183072b22161622884f087db0224501808908fa23ac1f68a4509ab12b46f543ed811211f447584d513fe24bc16a8303060a130436d86a5147204c4244866310021fbc4078c6308d2167c1f683bf14350fb61f685850912198c402883f10ee0bdc18083030b4e0ebc6e5860f08224a7c95b46a5811211f44758dd5094e280a1cfc39f1405198e0cf84d689ab0c1418386570cce3a5451c447d90de02244ff847d148a04a4a45447d93fe0b54044866310de04a423e84d50d4a1b6436e8a4d112a388c4a68a1b013239540c980ed0e6111f618283070cae199c51c849f08f913564ff82d50112198c43788e5125e0c0c18283070e5e286c4808e231d1a25345268dfb143a28e42d184d514511cbe4ff80890cc621bc472892f0e5e29346f5849f14722124109894c9093131c09482d506060c1c2d580990d62204c3c58849145256444c48193195d) (q (ReplayFast.packedGroup 6 0x126ca7d9722804b161c12685110a020094255953302ee61ac16586bf2f31009612685870d3e175c76381bf037a0d54012884709d605d40bb950b052a604c13388b7124e559c4784025849a083c01281850d3e09342c38585090e175c10981bf037a1aa48ed98130b4e00ec14a829705120acc31483bb0b8a17342e580b111260f4c4da40b1833a0bacb52878d149e570c4d34025849a161c345869f0d4a137c2c2844b093e121c1aa85d71d8e084c26481bf037a61ac35f82ad020e05f4155820f07761aa48ed864f004a224c43c8871115d009601d80b707a602c44da88d31432009450446a991fa22dc4388922855b161417081bf004600840de818f2a16050435482ed055a604c4788921122221fc364c3d31ee91aa60de82950566604cbdc46a58b0a1444011801b0a1213949da836d093e05d40bb8345080e61ac36284448d3f1a7c12643bb849a084c4de88e314960eec4d1469f84261e0a345c2130a0214242ba868a8d1b127c1cc468b8b0a5d9c1098501037a004c9c98f1d139a241444b89db0cc70f4c8ed465b8042143437584eb093e0e649da85dd06c60e82327c1bd1c1d183e7f281eb1fa118160df81bd0d6a1adc1448185041916de0d08cc68b4f14040de85090ae647aa2c3c24d0422226c032890a8b0b02a42de986a89ff05dc0bf80230026057c164810089ab03b4755424d849a23b410d806511010eee32f81290dae065cafb97e329fe1e343c78781106e0a94161c8610776558a14fc65f29fd093612688bd059e13fa126c4ff059624ac07582c3126624ac0cb89450dc20bac3c9882f0f1a1e043c8877b09fe0aec49881290cf21614bb182a3049a093c14f86570d52161c294803500e613540fc89410eca4e7c38d881f2bf659341ed97d88b0b24ac111892d037e06f46ad8939058624cc0cb89450dc2143e17587910e563ae226ac2c31266065c4a286e105d61e5439c9495090e13fc26a86e70d3913fe161894b09fe22f4287892b0b0a24f418382d08b0b0b0c499812b09263a72287c94b09fe22f41598931058624cc283c19705d21e5439c812929b113fe4a2894b059223b449582c3126625240ce860d3001135626a84f709fe0b2445e44ff89aa252c30082c31266141c49e84ff09e1141e1618933128a13544a586010dc20c1c498865f09363aca27fc8550f2e57da27bc5110a021892278c49313bd13564a282cf117a0b0c499819711da1804161893330022522269c3db2d050b0e17682c3058e252a161c2c30a2214040de8679057e187c47684afb0324542161c2c3058a22f2161c4af1296134c161892a89a7050c0118013048603ac07d82ed037e42741239064895f182c4a44307827e0c1a23ec5b704191186346869f0d1510fe21893d487db06941e783af8b420c021d6d8830d9210ba1cfc17702fe0c7c0af434fa66217ac92e43238922126c24b8d9c860f06fc33a82aa860b065c0ca8892860725f49f143018dc258a215ec19d0e5a3bda138d14122860eac8a2416186923dc2088c19d05c9022624b974a804b0b4c0959652803b1b54a514015860e0c1400e8e13073e05840cf89ff0db604440128301002a0c0c04480fd1be60c8c26b88050efe20fc329864f210a1144ac888c704e207bc45d4089803a0af4044401d873e05840cf89ff011200744c988cb069e392c4ce848909ae2014395812301e20b344a8434f803a0434087834e873f27fc0b086db02220c04181830728f6201441f9727020e13c422b8451089218a4ad7865282c304440b040ef898603ba191c3230912125c46e432391c21244516411186060c1c08880890dce0e7c191844b13c10e7e181830702225644044801d2972264c2838975057a0434468819301da1244095872902450c8e1818307022256440448323095612bc2838975113a21f446884c305ae043473a80ef81da03ba191c089064610fc4e543239bd6019c44e4111811210fca618111064627ac4688025002a03f40768ebe8647022421f850729862344095811113da386450e89ff06060c144809793078224d444e808f05b2065408787ec82234da428340898646044447583ad0112143c27f861d004a0c0400a80fd01da3b3475f411182220c8c52284d514050c8e18283010646121c247839d0a0d0c8e4ff860b0112143c27f861d06460ebc32e839f07da10b6225933687db141c044850f09fe187400e898f085a00941808015060e11821d7c50f09fe187404489ff0c160c8c7b783ed075a10b41d786d1098e0094180801506060c1c343884b101e18a4318839f2b225cb44ba844b12e6118699e92cf266212b420980fd1d9110b618192f8864727fc30586d1022200741828307134238347098a2d0cba1a1c428883f2e69044608884d10b4d0bde32d865909ed04464ff808905ee12542698805107e0074088832312dd04464ff808905ee12542698805107e0444191c6312e69044618383051c2627fc04482f7092a134c401883702221b6c4bd865d0d0d0bde08889ff01120c1c182801d1356384c51c848909a6201441f8dca822327fc36d84d1075a131c044801d06020c0c18283070c161844307860514a226ac4978e1314721224269880510121fa423e83730222262416b82f70822118495683af10250bde1838305003a26ac7098a030112143c27f861d13fe4cac7688663096d) (ReplayFast.packedGroup 6 0x215401d86dd05ce1e443c6883f28163ba4a568a131d622812114c585037a44442c28511037e008c28081bd002646bc4748585037a243c30f91c30a4a468c2c18fe5037e46bc01281fd29421d243a6939f0ebe577411485a90c9a087c3c182bf2382157c4b2464d837a24548d145a9804a06cc10e88af10ea0afc3a385a91381187e32d85850a2206fc28081bd130a193410c82bf058e26043c1894f0c3e157c8d9824725511936012888b130a16140fe8511037e14040de8971043e068417286dd235e3f948e190a10f222314356859f107e090c12391c50c9a187c2aa84fe918b149401a894f29420b2c16482bf05661d3c3a68987118a25c44b6871b0ebe57dc3c687812a0a387401281fd043e24562e0924091d30914123907d2bfa471246bc887057e224a394c3831079161648a82b3125a086c01281cd122a1ca401282d9037e06f416582c9057e261c4d488e911625ed44e28d5b025202541728a270b0a1e52394c92d043224b410d872900ca224a394c92d04361ca448a892d04360b243548791107e1b5c0df81bd1266356cb6188d70c5e31c2499c915004a0b240e696c3118924b648a802503fa0b2c15f82b3043e24cc0df81bd052a356c42a892d1496289c52789358abe5f4a496c783126e06f40df8d5b10aa1b5c17387910f1a20fc49686292f9a0a22496c6d7125a24d249bc8c703da234249acc71148d24b601285a32b86269c758899690ab00944de89c5131627044db85a30db218162af84c5156500ee0de81bf1ab6009416c803b137a271446689c1136e26ec2d186d90e4e1314317948310a900ee30281bd037e356c49682e500761e34be682890c5224dc49a88df11ce622446b49379496293c2af9302926b009436b948d133e28ec2d195c2926714042848573037a604a498c41d20e924be3ca8739112924569c88914925b5a0c51d8a3f29ba157c658492b8c2a1254343491f8932581a48ac915004a073448780651115243e0de890e922b06f432d890f84361e0cc09465b837a140428498130ae6086432d872980ca22ba32dc1bf037a604c28085090ae65fdc2bb8555004a07f4ba986c50c520a040c28175237a4c0c1b089b127fa196c39449079ab60a52480c18113b123de228836c8113066404448ed8dae56f2475c5a31d3d239693097a88bf317e460048e18cda5c7a46ec6e33081236601d8e1a91ab00ec77e48d180763d92465c03b1ec1232601d8ee2918f00ec72e48c38076378a45fc03b1ed522f601d8f3e917700ec7ab48b380763dca456c03b1e4922a601d8f5a914b0664a44489d89265c4a3bac1bb0ee9226601a95e6912b064ca6c48918db65db2440c6d72cb521f61a98f4e90ef06e4b09486f83e260a242ac193278515ee0cb857a909307ac8d4483d81421d6a40ac1bf037a043408788f51ab6244a3f6c21905291dfe011801302051cc60fe821e8e5b00ec76545a98b524282394c9bb11260f444da47278cae197432f975e8d931e34a05879505b202540d085e904da05c2354c6d730c657dc43c41f7854607dc15246a5851223d234fc7b52be918160ce819f1375161626295768a7b07342af961087db127c42341f783ee14f2126c55f0ba908566ad8450804b09341f680250d3e085430283d110fd08562c2821512220f3c490469f87da093434f821110fd1a7e34f83ed049a083c47e469f804a068ca8846058b0a2442012c3ed004a246a1f6c24d04260fb227fc6e50bb90fb627f83ed004a09342c289f513d20f3c4fc43ed849a084412684ff037a476c2aa820f07da019445643ed804a09342c289f513d20fb44d844ff849a083c27f45cf8c0a22aa2d3c3db07a6283227fc5a7004a09342c285cf09fe22b45098a3b137a238c1e88663892e531a27fc5cf0b4e0094126858509fe22ac449869f10f113fe2e78025049a16140de84ff136a23344dd83d10b42125cbea963289ff173c12685850dc2618c33188d309fe121c66546638b4e009412685850cc6283434fc4970c9d198e37098630f2620bc0de83d30b4253b4a6681ef2229173e2d38025049a161428885010042143416782c90b9e0e641d1848702ba189433188ad142628ec4de83d1298d198e1268585037e198c327889312a60f6c7ba4663804a09342c281bf141a258436488aa8b9f169c16482cf004a09342c284a70b9e198c4dd8a0d11561b84345cccb30c5198e28085110c4a1a2c45889c50cc62862345c4950c9e224c4a983db0c2a4cf2331cccb26c1193e65094c70c0b0f3c44f45cf804a09342c288ad142628ec4de8a4b07a2173624a94c68b4f08441264587a9be173a27fc025049a161446988df11c60f3ca634025849a084401244d59d8e14440119459119a26dc26a89b8855b0684a6a40b79ab6114a012c025037a093435b820d0b0e02dc25684fe816f06fc01286b3037a093435b820d02fe0aac30286ef0dce1b3c109858506aa02c405b88d311c623a446688b71192239c46284c70b420f4c169855f055902de12682130b0a065405b8a4b143227144938a4f0b420f4c1ddc55f060102de2848501049a161c10985730b0a126c1dd80b7136a23f44e089711316131c2d083d30abe0b5c156c6310cbe4eb205bc49b037a535c3c78837016e285c3318922816f06f4b91860b11f247a44ef849f133502c6456889310f222c4457888f29ae))) (q (ReplayFast.packedGroup 6 0x6cc0798227012a09b41828015141a21cc4dd8a43098e1b84c348c990342618c64f85910f2a1e343e2940b0076315c73b9435040a00ac02380750a76022c2c28170802b0c140128227012a173c07985a305b2005446988cd098e1b84c348c990342618c64f88cf0f2a1e343e2940b007639dca1a8205199600ac29d849f1a6605c409888da802b0c1413685cf044e03cc011801b0042004c15c801514022ba43698025012a168c16c81b330d23264c3185930b221e543c6803b132227a443587c528161e0432f84c718ae50d4102880f0056011c03a85e0802b09b416484f7035206fc011801b002612b40fa8101284e3dd40af844b12d204e400a895d2e1a617c4af41f584da0ae418282270b9e03cc0338025012a168c0d989e5135a27344c688690da661a464c9863098e197c03285930b221e34ac390a10f02570c0fa802b008e178604581f70b0b04b438a430581e60b1401d88b684db0b1c079830504da0b3c4694305859e237a136c2270b9e03cc16788cd0dc2618c3ca87c518ae0dc446784ab0745089e0798879113e22ac11382cf1161089e1628893004a54dc3ca87c52a360dc444d84ad074503ce01285cf0b4603cc2c2889f111e131c04c822711621b4c13686d3004a168c17188d7060a20ec2f0888b044656a43c2876d27e621fa2f0c1bf037a356c45188af0c5e5a6a182c1bf037a1e04ae195a90446222c6ad88a30c5e22ba136c129004a026426381bf037a0c1444982eb0f2a1e34af8940b2b86041c102862904da0a2444542278252218c0a180250b4606fc0d98679058e0b2c1828893110e1dfca6686e119260bac07a85190f2a1e3439c87c52816052ca8d93f72cca162429b9521253e00d411390628b0b00942e785c103fa1614163821e8b0b173c0798585057e065401d88f911e2249c094865f0da637a22c2c5cf004a1704398453b821a043c2a440f38286173c29d85e1055e0aec2c280f3138a1b84c3187950e7215ea2f0c2bb116114ee29d85e10566221a2f0c53b0cf2050c2c2c2af056617844ad453b8b9e1b4c1838299004a168c16c82af060a161444f88a71126131c04c812b0cba124c9eb82eb1062164c3ca878d0f161f14a05880f296a4fdcb32853b0bcd161636983070b0a121c24989b914121a2c4f845858da60c1c14c858513721c9c0958de88bcf179c43b4585804a025436985a3036661a464c98630b22020404187950f1a1ce43e2940b0c7250d4102804728961d9438182fb1cee21b2072c1a30982009404a82d910ce26d44c585ab060e0aec15989b9138a1784095848d2a121b5439380e5185103ce18382bb146d0396bd2956f100225046d98581101e184c304858506ea03cc072853b0d29198e18388a7091a0abca6388928b9f198c10c85cf2d0625aa2e7c5cf0d5300ec48d46638b9e198c47186a9058a26f2354ca3b059e173452546638b9e28ec3548a4b058e198c4de46a98932531c4de82bf055e259439a89a28b9f173c354803b05760094364809505b222dc48888f9032a16ac094890b09560e8c1b8881507611aa635486c9807621fa354c5cf12da2534352c2b3004a0b640df81bd007625ac4a888f9116e24440d086d70d5204a432f84c70b561e543c695f1101e041c31486c90d4925b615f894d929a254e01d88f08bc300942d584c7118206544b482d905a2254c14c83070dae57dc4af87950f1a1e3c32e849327ae1e2c3e2940b101e20dc343852129e24fdcb32853b0bc221da4a6c5110a0218940df877f1ee9173e16782c90b9e25324b5c03b11f9254601d8926929f00ec488494d8076242a2e7c4f7037e008c009952f12ca04047ba45a78b4e173a4a5c6ef0bad0c062d183009293129c09c937880a7014c95a4135826a057a4a3c0a7004d251609594b52d9e57da4a1d6af275e627a4a0c12b0332321a49fc3d32d7524f6b0a832892774b741ab933492733354c4f96d8926f06d4af6493381e2043cb7582e48a9b00fcae64549ad32399a214c5490a99058e214816308c9005600a89d68ce30054338492d802a394209ec015027904d600a8134922b0054c234619802a1862487c0151d2523a600a95aa91cf0054acc48c5802a513243ac01528fd196e00a94008c9b00549ba461f802a4dda013c015004d145600a8514845309846ed403b807609a411485a985da0a522c2c1bf037a092c887403b84520bb42c285a900760a5c1bb824304be187a2d4c58504520bb414b83770486097c43a403b845200ec17689c10c9a1e343c08795037a06fc4c28d5b144a131401282d90b5200d414b824305960b24159810f033a528452788e7134e1d3c09495050e3605c404a95fa8b5308a401d82ed0b0a16a414b464da9ba0b9452381a1043622ba2d4c1bd0592097c47380ed20bd00ee11482ed0b0a06f401d828f04860b2c12f8261130e21d430f88c50c16447201dc22905da161401281fd0076087c2e085a90486097c13088750c3e196c326461f837e06f47e58fe31f5e187c7f74875837e06f488d91b5211247bc30fc0c10c3e0df232dc1bd0cb6443488e85830a422156a16951f0b2d196e0df81bd0a4a52843a4874d0ee61d7c92091a1235a41ea326c585037e06f488a91dd1fd246c484091df2942030430fc5e52cad16a69c882288077086c0de81bf1ab608a41768585004a0a5c16582c90566) (q (ReplayFast.packedGroup 6 0x122452f43758d721b04243869d06e61324265832306ea12242478b8e86eb132c2648323171612545c2437386e6121cb354373859e53f41ba848f06e6132426683f308a23de21bac373090e13240bd818309960b14167815f19fa132c2648d9d0dae037426584c9099a36240ce850e86e7132c24a848906e60b3c1628d0286e70b3c244968306ea086c1b943f3899213342658d9507d236721bac4890996133c1ba83d11e810dd624a8afe86e7132c26784951b420f3c6bd4305860a355c2478d62860f12246ac4305892a12246ae42a3854638dc70082471c110a8e3bb8ed9048a39f2148c49709122da2136c04700921022113c319062e003427c83408447025ca8c41f5894253220c8c8530f1621443f4845a82c344ec12590a8829f5abca774015819a097408040138076004c47882c905960afc15988b7124e23f428388f8802700ec0098015043225ac16782b910fe249c47c81a105d21e3c41b890b0cbe1b5ca97892b123503ce7e8901d048e3ffa00ac03b002617040798015075208644b5887f116e068417287950f1a1e3c3c58781106e058447c83070576245c493814f09e253c424993d70c2659b49c6929282c31ce40d08025012a00ec45b824305b206fc0de829902520b44372819111ea356c48984c502e2041c144816128e106460d081908367092c84e41a581e256020c8c12904460a8c32b869d02c3121ca1c41318cda5aca07dc7152bbd004e009803b1245004e01281fd1c0a004a011ce3b0e924dfcb0082690521004e30880f3004a07f40df924922a2091485d821f0486008c00982c501f503ce12185110a02188a058c6df0ba9012e2498944802b00940fe801b004202ac00a804b0d9202c40798191026205840d289e9079a27220d2c9e90a1a00841ca82430a2206fc011801b0a0214240098ae92846112c08089fd0c460d1430881a51ee105860b0819b0365058626482430a2206fc00d85010a12004c1a081f5079a26d416d81af2dfe54f49c9862502c2274a0fac01b0a120d0426482430a2206fc28080210a1a004c4d689cd05b6211c0d796ff093e54f431289e507323dc430a81a5875606920d9d52f0dd6090c28880230a02004c07d81b3108e13ac27288cd02e6112c31184d528b2559c08289c4836754bc0118013048603ec28881bf00361404010850d0a1212ac24f8625073206cc0d281f507563dc41a2844b28465a8c4e041f591a628645048a1701ea1cea0d9c6150c22293a0d2c1bf21c2494c12291768323090c50989bd07a228ec4fc8847095a12ac24f88e3149628bc52396fb032a1cea098c03b12360f4448840f38d92005407983d1129d03ce35486c9016200544a783cd03420b8c12181bf037a00ec48289331226356c22580b5143d02c64a982cb059202c435286c881631b240258015057e25944ad83d1079a25844ac8955108e06bcb7f952f2e0a121c24f8969118208744ae8dbf12bd012e00a85a70096227c44d83cb112e02c445884ab1aee54cc423844b032222bc0988892816322bc07988930c1602c443c84ad284e06742258131b0fa228a058c8930b821b4c33c81432bee02c43c78307106e510c45340f3908e508c24384ad093e112c43c88a7115e36fc451404b87b20f4c4f489cd0096286436980f3136a211c256849f11a6282450b80ed0c16065444e40f38342618c3c8883f0096286450b81bf037a61f43058a05071e356c4bb404b895635dca9988470896064450b89b530fa281200ac0250b9e00540258131034a5a0c07941a58346025436f84c10b461f1c3de87710e4a20b4a1a8205017257142ea802b0b0614642cd881f104e4e7c9bf871b2bba5804aef8129195d03ce2e7804b026207d400a81a3004a168c62b8e7701e6531401281a506e60dd417e81b3044e50cc7418e4d100200ac02485190a6e1fbc2cd929f103e198409683f308d1089e01281a50346123422e845f044e568439088072dd1089e17e81a3004a025436f84c10b460b6460d96e90a322004a83802b0092502c3c0880f1a6607dc10241a586ea1b7c2d194351b921dbca058809105a35bcae285d500561464b1040f38262173c02581f518ae005401286df0b4606943b78833286a57142ea851901e507d650c82c71369069640484da8263012c4588131058e224a098c04b1162227c00a80250b9e168c3279361034a606c3ca878d0f261f14a05882f2a3659944758519059e21e424680f39d224ea43ec404b8b9e005402580f3092a193a079c893058a21e433188d70e6a223a025c0150b9e03cc0d18025009603962d194c480971b7c012804b2a12541c0728131136903960128095009612642d195091002502c10280470f02068c36f95071012050c2c984c105b21f0c17d81f50e4e204c072812903ed07d601286df2a12541c098c2af057e23c439a88f8809700942d180950dbe04c40fa94db004a02542d181a303ea1dbc10294350b22164c36f84c100961f1c39280b903de011c43282268097009404a85a303ea1dbc10294350b22164c36f84c105b206cc62b8e7705fa01e402581ef06a6089cad08e830e3e122c33e880f2a1e18d43198548844f1e1c01282d9036600ac0f78d332bbe197c38a8813025a07da0fac5910346202439187c52b4a02e40158c5700ea4efa098c8d3058a26d2079d683002b00942e785a305b2) (ReplayFast.packedGroup 6 0x26f60e68ee89377125c24a8b2085230a446ab849116d526e66138bdf1456304a4dbc5f70c3907b68db913f03da49ba4dacdb517a126ce84b9239083648ca4d8c489171526b68d5835b06ae49ba3ffc6b50ffd22c61ab88b0914707bc45149ab89f2141430e49a9873211d41d349a780fa04f41cc49a5adae0d441ad930c93475fcc14b49a1a2ce45ea4cfd475146526768e1927b250a16262c4807907564e6470b499bac3a271a4ccc3512609265e3218450932b17948c1499398425a0c5ef4991b13e0cf4a0c95a6931f356cc4f94ee931b4d548c8886f2609262e5fb968317a119162a1864493131904142443b887613da2c7c58f0a29261e00689c687fb551c1fe95be930b2f2432f8c2093071b6432945278a4e14acbf4919e9303094c12f80da89eb13d424c848b170d25fe2a2989c92f7163c49649778d7a25da4bcd271069a49ea4bbc58f0c8125d633a96b092e70e841d38389096d25c6029834492df1824a2c496d870e1d6a4b5c053068525a634581e092231a4c48849658c8213da4b0c04d03cd09268a8912f049241924afc053067d2576143828912b7094c14b4959979e5a0c5f448e3a29e238c85c49558a92079a4a9c27909ed25460d8829504ee063a4a7c94f22ba106c8b1494f883210748cc494d883219824a2c661083a51ca31fccc90c7e1452393cd9f0e4e44dc8c94941883a414a495c3d119bd248e209841d209d246e304891781a65162489cfb71f9210447df49118d3213da485c4bd1b360e82482d01d1f6a106c80b49019202106420d9272920349b420e92a491f3105c85a48f5883a106c96c48f1a51a0d4c93a46418c8218f428a48eb8ce223a609e84828b1b163427b48e5a7aa4b1a471c245248d236e6c692dc91af49c41ab928e91a7402c1a6900c919f48041ab91fc88730da421c836e919b153c4ea48c1a5564a8c20d90b89163148c6db8840879345ac1e48aba915f2b8c3058ae49157325c14a48a78a3a4262451c0470a72515a44fc5311b45227607680f114a9226e44d8fdf0a323f7244dc51f0a4a416244bd4512bf5224e7ea9127006657ea32dc65b0d39223e33887d8911704f424048879d42070243fc529007250a243cc1490a4a5b2243bd3dd038921ce9ee8e3090db1494294910a90d700d4b638869806a3702433c5810e1121968bd9337048e495a2d3d5fb0d421c5211ec5a70479218e0da81b7222921461e583c91b4d20561e58b768fb316341cc447b88f624023eac3890b1d1f0e53783d117c51edebe28ab68f0b1e146c083cd16091e161eb8af08eff19c4241477780ea09b23b6c3ab27791cee09e838b00fd1cc627b869d05ba0b42393cd9f0496091492f471fa15e091491f46cda2fa05247ea46c99fa2452c0a490648d835dfc1e683d718051ae608a80da8d5323a405d467386ae507a1e3c38d0ce638d41e346a581e21b8cbb5443f86ba10fa34ac49b09a91186305849b08c11a2e028804d031d117e018845e8cfb5b64202466b849259da331c01f02011986330866321ee105c8614663881610348654661a18e441232bc55f0ca1038e1ca83930b1a1202029c0e300a510a607184288c9f038c6dc463981c6347a31ac0e32a79018e07180628c4b038cbf0461381c63c12304c0e3312917de071988a8bcf038c79145e181c651ba2e7c0e3287d169e07185f68b0b038cac440d381c6034a105c0e3041515ee071866a8a93038ca2e450d81c64e8227bc0e30d99063e071818e89ab1b44b9044cf832e1edca4a44cb832e621c2bd40038012000c04344c9806a00cc83244bf8b964902259cd4915c60f446b0440989660b3425a437384362392136d4a1006a57920c6c50509fa15d20c1c53f0e8d038ea3080e3031a3c247ae8e6b005e060c1b984bf0996133c6f680b504da3d141cd83931f2e01bc04395db294109b60c187d51f2d063627b8e6b03060c241b38321276607acb01417b8e964e54b1140e39cd6060c071874f1bda52847cb40e39eba39ac27b802f031a05ec38887a104da07ac74b80e31f3614a405d818306e612fc26484cf11ca0c347cb8f09073637b43ea8f4484db09b47c884d51e5a0124017806d016a37b2136c1830992133c794826d03e23d4c28f870d0e9602b49ca85670b82102227bc4f71f220d6c7ae44f7868e135427b8f2c845b17ac116450189fa15ca266c3d117a51286a3b828887d72a941099476854714143114183a8c2060a0c4c1eb0389060e0c182a304860dcc25f8ecf1cd60624713815d019a040c6f6800d007e0fac2868fbb1e5a1404250418983123e6c1258e6a83130dcc25f9651030713340c68189099205ec0c184511dcd0a8e2a482a3048a391a151c54901ba08841b982a3097d15261108373097e152470582a3aca20a8a2a4c373097e090ca4e450f8ee628ca286c4cd099e14262a283448a030d3478444f786a23d72155c2ab05a1038e0e580e30a5a5202278c5470ae9135626684cf0779128678498b51d2d117e05a954e88bb160c94f445b94ca297c2458a6088132b2c7ae43f38aba158458f43758426078a1b9c37506e6132426683f3081e102422d845d06c6113222ed6611c4d116e1ba83f3081e0dccb308dc488130fcc205840f06ea0dccb308e1087e70dd4a7a837307e6598471043f386ea0dcca7a8f591bce0634264817b0996052405a80bb14c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d3485d4e6b9c8a08641a385c1059626d4c12941f1462389a722ce3f08a20d1c2e08e6b01fe0e9c712943d1c8a173c2198b889cd738fc22885db0bb20d1c2e083a7059638944b9483b9076192a4b9c56f0436004c72284bd12e618fa2c4d1412242451488885892285399e93781f1227d397610996ae92ff470c0f792a6925b084c9ff47d7a83e6094bfb860f0a4602d43eb444592fe145449684449cab1494b1593c89ca318242004e4d8bee0ffa725d23b227e091c9394e49801a0d0a439c52510e60712723c5830a250ef6c2983bc9c8b15b42b7821b0026245433884b69c7f170494e9289202a4524902852510ab160c42a4e378a4a49024dbc56f0bb2176c4db4e35b04a507c2cc85231cdd38b6055850c9c4f44840f591a29c4b074c7568a311ddd380600c8e0084c706541314e238a92281a710c1ad3039387e3758bb69bab375491f4e1d84ca188270dc6ed27c51f0e3e18be89c3340640f88fd08c6f46ec0f591468b6b18dc2da4cdf99be063a70ac3c5014e2a92709d20128564042708c52f28ed383632082869c0716f47014e0baf220d6c1ab92da9c1302d45374dab9b565a12701c0a904192b7e0328ade9c03005c0a0868a9ba300346e842838c820a0a6ffd6af06d919f633e8e029bf748240f791a29bf340640f78fe49beb5abc1b34df3807e61d26f8d79b01fa032c2424ded862201026f5d2a703e2453a6f3ca29280d378e94681f122893766955914f0496091c85c967f248d3756948824722892bee3458aa48cff124c57d4443a782189c22084430a9e5ae208dc67f03c25abc0f1811b3139372e06a823e9b93243c1df4dc5983e0f6c53d4da5a9aa0bac6828da493630c8c24a89b09a673aec6998245049647ea664d5ad199136e61f4804a9b6f122424a8d349b6b289c4c54db3883a460a6d3c6eb08a1368e2ee93e32f0536869ae91589b3f2f445f98a2b17f5253626e894d097530f661e8a829b3b46148388415232526564ca91349b2b4b3c123924a9b1b1e94b454d89a2f210448c14b258b4616845924d7b9ae217724e5c9cb05a135de8ce8681232900f601e93c89217242c7304d6186620e1428a4d5fa75e501a0adc15b02aa063a6acc13d0909355e34885e092ef1b144bb4d4995e6114206ac0d101a9253633884f68aa716bc2a94945a552091c9224661928a198420d894c9a675ad48964d1f829224fa67ed0b7229a09149224cf9aa9a142c67c4cdf88f6283a666c21d199a2ea42af8c6e999b158cc364cc9a89e0b422c6d75d0bed162e2c5858c998f33341cc4c8794d22ed41ed8bb295e3321c5784c9f97c22fe41ea8bf6993311b420148978b06225a649d7f117c1321ea078ae107a2351a63dcbf117f20f4c5384ae9a6ca2ba2638cc7518fa0f3c63d4a9bad7e629454d83cf1541318e36b945280c7018cb49820a970f31f454c83db18f500f601e8b8692cb0b7c4b24c57a8b23982614c47309ed304e22893cb1a865642602c50107fd300666c946b1a6d2e3696d90fb083a4d5a5c5c497092a2d8a5c3c03500723eda5b4d19f083a41da5b2cb8d0ac22c6a578cadf1a8a0f4c6af4ae9afb6345a573d6550cd51a3634683a68a031414280493f8a3e5b2240ad0d316ba20545c643f387e62e442b18b1c8bdf5af460296bd127e17ba565c90f07892ace5fc8a7107b62fda530c0371dc929465b68b65079e2daa344c19301da126c3444a4f96da339c6af948d1acd29368f38b6c9497127c26e8a498cee1522523c17512b929169e097b1029d13d626884f488bf0d5c22f44bf8a3212fa0c8c48f032128b60c98a2c94871494b26438f8dba0e3a520c09b017528262fd8a088b6b06649e843c78b6a0f1a0fac6e703e928fe36d947a947b0f4c62b4a3b8436004a51cc46d073613ec1cb801f09fa101a2a4c1cb0a910e0617e8380946f065474440ef832603ba1b2c19306c928ce0c99748911b0b644464a318b0639c2096c1b9025928be0ce8e3e945b043c9ec483985fa20e2473d74711cd28a69d796ae92572ae44958ce4944f55945fb4a2599d2182c6754a238156063a510d2d925be106c862468d8d1a0e8250fd1552226454c8ab85892245163e10d80130b1d26a64d483a093130a14ba3864c850326240de8280943b03ac5a2494d881e253496b4a1b87220e4c2818a19802e4ffa2b8c6d10ae11116304844481ab03540c74a179b82547c949426f977a30845d98c1f04de2f2250acc2117b25b0c58d4a13ad86358a2c7c8750b1d2516a39894529221982507c0d30c71283624a849716e1282e1a892648c7f18fc27b4595833a16522a5c5b30a952826154823a940f1a2c9ff4a058ade1452501c2a904a6184a500c6db0c225d14a3d49ff8bee54d24fed6af06d103e6b57981281ef03dc07c802692af208c4ab49fb834e02ea4fbc6dd05cd25ee35e897a93eb01cc13649f386a2454a4f8c779105127b614d81eb1c8927ae8a481f125351136321844c93d356b4202897493cb072c0f18549853615224f0d41913c125ae214896a93c35abcad3833c93a30bf44e849db8bba4f8c9fa414f829e356a499c19d126527669ff8017111d275e5f78be909322c4a475c1ad01750cd619a833711d5275609e847e939f54bc22849cd82fa01fc32649cb92ea12da4e4d2a103e2452a4e2d03b26f125c681d9409284225c24e0c50d01f9) (ReplayFast.packedGroup 6 0x10ba791c19d03362b02790c18501b6028a78cc5db0b150e4e23c83929d2b0cbc6e4494f929e419a4a3ce952d520f6c4a34f13a81608f677485e915b108e611c823c88ff038c23f44cda8d613325c7cb7d171e0f445324f11a0aa07c47ed4f0fa50e499c20990ae9377262435e8d58919f26ec4678c209e1b0b143b34f0b8a9207a252fc48f14bd1a0e36886829e13077c4734d5793563a146ab4f07852a074a776c1012b9a3bb2284c50906cd0fc61f88d8a9e0b1afc2414f0384263c061b496af03a539ae3fa851f2bf138b67318e2d01f936ee8a597dd24d90c2e185968894071acc50140a7814e54fa4fcc013043627e2490c013043624820fbc6a703ed0ff627e83fc927b0bec49e497b8d8a25ea4ecc1bd13b1280e35f8a02936326c46dd4e0d9cd613f4a2d497392e6383277ec3331d8d39ce0be81851ce53bee7e19057082a412277cc0732bbe51140fc4ef583e2410a443c035110d3bc6c0985ee9ddf003c9cd4eed81921122773d36f24e53b964b982849dc75ec420084071ab6081c0694ee18a0a18f4ba949f393e64a4276ed1512fba49ca6b8c6b51ae10fc601b83f093fb27f4c0940f981f20daa76dc20930253b6624884ce9dab359c1e98d4a86630cc42dc83be85bb5e9c55c415985ba05646374ecb9d96106c20690e287834ebcb5783c09da7243c3ad4ed1ad3e057a767c03300723f52766cecb265610548734ecba1da4cc4207933c9abb12446ae4e9fa1f24d4c20a93449cd753ac09c8e9e903b39ac40e91630a36457a736ce6d029237f266fc4350866337a4d3c17f078a269a764c275055213da763c0a3078936566ca91569d8b41048be8899244d0b7616e8aa307ae327216ec3d907aa2a8211cc2dd04713afe09e8d5692db009c051896c9d2b3a545614ebb82ee4ed24afcefb12bd1bc637394c885df0bbc3784c4f8c62313a75cce0127fd27866ad89e09d6702d4b654eb19b520f4c6c34ead82ee13aa0fdcab915c607ec56d4e959d2a2b02754cb3914aa0f6c59d4ea396ae124468a443b8c1210ea614c4dd1851357e6af83689d4309ccaff458d8b1a188a43ed16910fa46521e0c3c1077e029cc064e9fa8b653ac282877e94471a2c13b8a229d3b01945d04e9b864239da74bc1eb23d93a561e783db1575349e69f8d3b079e349a749ca6f17d60f6c5f44e8987ae0f5453c494787a633c2409c5a3102516fe2df84f68147028c4a34e87a4a24d9c68c4e838c62591a73ec217052d056654b83db18d9054e0ac8153031d198e00786628b7f15242df443ba8c611bc21d8e449ceb455c0f591c69ce701fc30f4e7183d6474a05bc0b70529193632682889cdf10c47284dbd8cda36f2735c81d0a52147c9724e4787a633da524ca4927fd3916304945a9c6b5dcc2174641ab263092250c641094117462e894d48c7f1ad431f4e25a6564cf420892c89bf704e423f4dd984aa4db210ac215052936ee5c7848f170918fe35e86c50c7d36d61ac97dc9b5f035cc024d9fa33a07bc88e45d1a99617426bcc4012eba394249bc073126d35c635e86c50d8e18fa33dc11d0c86337cac845978cf6165a6abc67109092dfe6768b7f0439318e6d78bf69227244c491c923204a40aa4f9d26708224a1a467c49b16351f5e53883d717ed1f0eafb8bd28ce728346dd8d62896b5634576851487ff1b6c32543c79aae533a089c11317a90c2e1ab89f284df05d422993b483db140cb2f41d383a626b40f681d31af108ee5e88be117f6112c5158bf283db074c2e089ad047607b41e3423b83a609bc37585dd0b5a4f8c1b78369089635c400b868c83a738fc10c855504de086c2e081d32c72114cb6c830b311e5adc46b802f07fe090ca9a87c30576530c11d80ff1baa0d5c4e943ff9caa160c467430b9c7e074c22996d92c7209bc2e0952f2f8e0ffc3eb80ff06163764add84b52d6e233c3398e46896b5c7425a47d784de074cb1c97c707fe13442e082430fae5adc46b88cf005e25023ebc5c10fae12d45f6860b17dd1f0e3108b4d0f8626de80e80b52521074e1378e3f08960d1c10c84d10b821f5c6cf85c103a638fc22583470bb21baca9797c7074e26dc4dc8487093e394425a860b252e2f746318b1e861736d446b96b7119e160cb168e550616507a6dacba91b6a12ba6fcc4330c9d36b6a2c8b88939b056c25e497f9a4e2b5c1e88d3a83a7074c77083571c49185e30b88249283160c72a490192823f0247cca6d2d0629da453ca6d14ee36b453e47c395722b8c54c97c915c91ede48090ab11f242ea137c26f08ae38fa3d8c7b719ad0f1e10d85c1135a29bc45383c68d831b043e1467b8f620c320f6c97f1bf207b46fd85230cf6362a137c21904de0d1cc0989cd1af3604c10d85c1078e229c53849cd874e121c10d85c1078e229c536946b14ed25ce0c289cc914f25cc05a900b0062229c7f24973816a4062453c5392032229c80544b1a54a42d4125914a878f5fd49469267237235e4808426f868e17041e3826f05920b3c3108b4d096909be1e382191c7e1144b6c83470b820e9c24384b10592188425a82b91b6a25cc1374db5ae1a38d24b9d46b17ba2f7c3978bba896b4aac9068a3124e50f1e10c8e3f08a20d842b785db0bb20d1c10d80130b82391473580ff1c4a27fc4b98679122a1a744888e350c7e12d421983c71b6925ce4ff89731202)) (q (ReplayFast.packedGroup 6 0x3b9239dcdf912dd0f1e34b83c68b2f148c2cb4511802e1cea1fec51107f938260068efc877b15141de4a4b8956292a245c65d091611926d5cfd12fba402a2c7c5150712163a6c2c66d2f5d00760cf801c9ad700fc9be4d279eb23b325f2cf8906b60d4c8b2485186b60d4493c46db9df61b6c0fc840f209d1b6e206841b1f7d1abe8c386af20f2103c8c546af881a106c83743ad875a349a30dc21b303d16e62dc861b043630722dcc21b07aa3db21d6c8511b0a0f546c043398b720efc2a2855112ae38242dc875b02ee0efc19c8321107a0cc49d78f931c0a0eb4357806714ee29d46d58a7a8d5f29bc5f28bed17d210bca9c8d6a875b0c841d68a6f17ca2fb45f486af04322f3a1d6cfdb1fc60d6c03383ad0db629da7f1ca7b07ae307a7edca7507ae3032704c5b9077e15142a8883d06624a24c09929b1c1240527e4cfc922fe14748ab4fc98a3e14ac9654fc19f821b8436b8d669f83339c3698cea9af71bac6bd4f9389da508c10f4e899d123a4a750c3590a3a3e4a0fcd0bb03f23a826c6c02f038a216c3a483d31b193a8688591091f9241e40f88e3b0e964e54876822586b63f020fcc225221641e47e4909b0a4a3f6c87680b5285a5b2c0fc8714844b426c88581fd1f9252c487641f9a73e0a64039802b0b0607ac136908b0486151c7508e532d5e07e411290d705f61a827edd44721d93c6678c87cc9f97090c14b45bb83e2012401781c5103216ec0bd819b0e921b64b0695b69f83147c2e593b10e113eee02495ef2bad3d5e7ab90429f7302d4b554e6b8a7239aa7d7d0b7006640627d4c17f02ee057a797d6a50439013e9ea8e03009e3cba30fc61f1e6913d627a983e8cff126433f4ee78376583a4ced28f133a482a632cc651dce4a92632cc65252a10449364c65a6de10349344283a8ee1f341414b55a026103480e475383de1d4cb004b2f96aa31941678b2e96ab0b2c16482bf16a93e9e94980752bc10a4e12c82929f4b07ac8d24fa1873646327cfc13d080d3e7601a95fa9f370d1cbee4f978b064f149204779a3ca45320e7c5e50376073c3a2877914213d9601a95e53075381e890914f1c0e4502796c0ed01e22c3276bc1932ead07e6002804303f207f49ff4e0986b638226ecc6bd0d6a15247b2463f8d6a09d411c408ba9421d3c38d8749275200d42c0807506fe539404584591dad110631f8440852703340df86a902ae1ee20ecd12503b2469c6ec8293048639f48ff4293a3fe07648d380ad10de0a4a6ecc7cf24310a4e6ec922083b307ac023921d1f2e48847cd91ff052607649114293815a3cb20ecc02f008e02b40f5806d0e164dfc10d93f90a6a0764134829304864bc27cdc21b068e0d5c1a8920f243214bc73d4f9783d600bc02380ad0a3e0d6cbf7806d04861c2c9bf960104d20a4c8ff4dd98436151c9fc922304221da4134827323ea44947fb85e5015a37647cb87490e9e1dcc38d8003045537661258dd89f2f14a401793c906fa3766123909323ea0bb46ec40e185fa00e40da807510d21c5438d86f30e9e03826c5c3571b153bb637a956282f7147c0f88e3b06a605ea47bceed11ed394e8048e5324c6090c89e94a124ba1d3c38d942d23f5394e7cb8e5324913e5e93181fd23f652c492e4e539cfa44f493185251f2e0bb410f91fb0b824904729925c9f331c6c9e74f9780e647ea7cac0b5285a58bcc564f93a82e0014aa848a3816a228a7c8d8ab2cdd36ee4e48dba99ab5b64b578cd49f0b0a5c7c24f8f84262a927c6cda103d641fa7c5d48103a53e1622885329f03019c5384e49862e0c6427c8e489eff10dc4b54ebb8a5e13c2753c50309f654ec32d4a0f95322b6c4998ab8886b10d40c7497d806a3a9cb184811abbe547cb2647f184be057a3f3d3e72b5a55ea231cf7f0fcd0a7609594be826711bc50740c5833a5eda03bc6d90c5e168c04a819b05b2043c26294dd2b0e1e443ca878d0fd205c4407959d00ee118c062829d00b2017c09947e788960cbc4be8ebb078905a6317865d07d256743f387e90fe220440b494b49eff0cbc35b86c508965b52357c6af26c13df67be86df22653df660e86d9183d1426284836e81df03bc5f34f7ba4da51e48a54f79859203f27bbc90f12d93dce0cf819d19c93dc6bc2858c9edf182cba296f49a23346456483d31a213dae0b984829e4305fc7904f6584f2078a089c11317753d8e34588cc8133348404c8c3693c35abc4f04f61a3962d6a7aec04731593d6e35397349eb30d6c1a8930e9d9b4d041a992f89d973b2c76648a38b96228a7abc35320591dde9aa877720a1245e228979708ad10d621a89169e9f04c43ec869c9e9b1404a9a4f498a4a5384c1d4f45a31e172c8c847778eee463a214c42906850d166ad95a706891dde3bb93209e7f3cfc6834b618a4a3caa34cc69905dd2bcea3e898294170cfc19e800d30c90fce1f98b1316c2157c5af434986163754bd68a0b048e0d2491e49b195e64f2a0b0c16124c6467c122910a8a4f149ca0e4323864626c27a1c1f120ed3d0629893b69e7f33d41e78d0a9e73086c2bc42a389f20a8a4a9c20912a53276630946b19393cd66b884489e670d348664f319c16573c958471f8e3e4512797d3d5041a380cbc64f2d8a522062795cf29233614848ce4f298a3e146c28c919e996315746584f278b865b7a792c7e92d2e) (q (ReplayFast.packedGroup 6 0x12ac765953302e6041437384e5089652e4b7f97b505761b6c46080b50cf500a615d84ab298603fc06d9393002236144b686af005252e4b7f8679120a087419d806b03820d043a6875f01da07e44368dfd21ea1034881496d8dce5a7431c490581b64e4c00894c329725bfcbda84ab0dce13ac0b988c10262397c31c48c181fe1abc36d81051d9602d444e81f90c22091c5318ab52ab62bf23ecc36309c909267568aca836709240d981f90d93091472941b3848e06ca1e2c5250a4245421a0c06714a9036e298834101b6380428b84ab0596376c33c88c10fb224142648811078a1b223ecd207241a106c84743c58b0654840348f4886830b2c1a096ff052d0d062558531059614bc373869d3092036c70096ff2972087c0fe86e709561a7433794710cf254cc0ba8285272e1abc76588c10db61f643578ecb11821b6c1ad8f490b06482206dc2cb1c0212ac37385310d3a19bc72f947102620c54187852f0a2e13e4a5c80132dfe134427284eb074661240b9817502ee114c1a080db07524e5c35786db1d960f1410f829703fa23043ecd4b103e226ca1e2d3630d5e1b6c7658fa303890cee10e8b3118d6314c62c86dd01da3b6206dc341078a358419d80db12d90d063ec8017003e0d0431c84489c2b3db474f81f9081a43ba700d4c3059603fa6fed64d0b3215744d9467b913a2a7454f8eab14a909de33d845081c3038413b49c181c227026fbc0e11e3104ce07081329bdf03847bf444181c21102214c0e1085137860708f708b1b03842c64d7981c235e24a9c0e112a537760708ec8940f03845034dd781c238b24afc0e112bd337e0708cde9b97038475c4dc781c239122dfc0e10b7d30a60708c288cf7038433d4d6181c239ba21dc0e10875273607089cc82a703840a9473b81c21cea222c0e108892ba60708e50878f03841e34adf81c23932555c0e11c4525be070896e93ff03846e549ed81c238024a6c0e11299035607080d482b703840ad458b81c2162a4b5c0e112d52446070891092a303844a8495581c225524b4c0e112d11a2e070868a80a70384029464f81c2193a31cc0e10c7118d607086348c4b0384312461381c2184a304c0e10c1117de07085f6938f038472b45e781c2179a2f0c0e10bc1173e07085ce8b0b03842c240d381c2034a426c0e1109915ee070857a8a1b038428644f781c213da0c7c0e1031d246e070891a91e30e0c25383a290a32144478443581c210d24cdc0e10dca19b42f047b194da2f3c1e68bd28793266c1e487b093371ec41eb916a84bb09743dc42e188320b824c4c0e12eba18224c3ce931d1229dc1ec8c1c90f7153c784481380ca2f421b9c37315d11d4e17a82968e63067c0c98b6a8d970f641e58ad88d8f050c07f80ed169a18840fc4237802208dc4c446c39ac23b4a35dc5b12b163852342cadf17ed08961129515307515d607089fe877b1a04b2642e1882e07e216fc52f0a8a0d7c2ba42db8a5e4e9a14dc5b1077a374a114c03f074d073616c8812831714e43a94187aa460da2070c6bb0d960384b0f4181a76e13f4ae9417981021bca070d40902f24024747887b01c23a3c29790090d96062c3ad81811336375a0c0c18b0d960b843ad80e11bba073414d81eb20120d4434240e1839a0384292829b03d6011c0bc89c726c60b84747852f20121b2c0c580b53076060440c8e7907360d449c9875b130e3c7a070cdf7053607340f5804702f2271c1708e8f016a06041cd8e2f01c23d2a0c0ce8f29c6061a0bcd63505c205e435d84eb20123a3c365818b030227b436081ff078906060e682e102f2271c0c0815f0d7613ac9b1829b0d861b2c16f86c705b608a437e8731048607ac0e088cf0e9e37bc7578ebc85c3073417082db1ed2087c2e089c7053607ac6f0983b0e9a1d7c017852520123a3c5558e811d1e0e6c9498f3c95573784c1d874f0e363d7c75b49c7a01237cc747487b87363a020e6ce5b03161b2c0e6875b1d1e14bc804829b02f206049db8e811b8e3ffc71e8dfd26c60e6c0238e4102be39b443d85a6839b3a3c297900905360b7c17093931b8e3ffc0068047138e393c1a88a81155607347ca8e3ca0131b2c74786bb030e0d8cb0f4a39873628e27ffc0b51cb53a3e747829b0396074cb0c4afbabd22bea7fbc1bd10ea16cc770854a9fdf10c473f4feda1aa05248184fe384320a5a7edc06b311d0b5e16b86312cf5159621885649f27085c66845659932007c2b246178a36172432486170b3119063208bee839f03040e74f898bf239827b6ce9f0836103c9a34f63832e58fa47aca2111ea10649a94f59b12e2962799c3571e653c8e213960883070bec0c14efd94ca124457f493d8756160449e4efb95d2530cbf2427784ee25a267cd6af154a0da242ec02f005a41b217cc5a30409093636c824c84a303ac128414780e6148c22f82f90b06051c0a2802b10ba165c42095510da61e6c057939f2ac6168c2ea883302e202fc02286a0947328e49d3800f002233e2773c525279112a625497b08a23036413985fd2cd10086010851087fb142c1fe4ee585fe3b9a14ec491053938263638f628c7b18f4bce401b803638226c2c6e71b09007624a801c8c7f1b1431f4cb5809a32d2771c19f1e450e4e03e839294071b0c501494d929a12f2511c2df144536969b08da49d9b0b7c7714df9ae8e) (ReplayFast.packedGroup 6 0x1dfc219847a84c719fc57f848d1609041611c8ddd0c25036ec16851281ab036c31040d1841e2e5204fd4050d6100963ec85f304b60354012953506dd009612d87fd0ff2009424e827501aa14ca012c3c704b617cc01286230fb20b3c06a85f304b65a7c34d86970d2214b42028105057617cc11f801f00321ed42149449074a32fc5648d1316ae319c1318d14804b0f1c34b85f304b61a4401282bb0d8a08fc00c80d10a920a1c176895c804b035434b869b09d2096c2f9809f004a3e140d582b113fd0f1e06a825b27820aec9cb40d58d361a5c06a94c908ae17cc12d953501aa1a5c34d94c90436203c2f9825b037e061c108869b0d2e114475386432dc2127206ac25b01aa0b1c14b40d58be6096c15d823f104a035416782c703621f6434d87fb003e370c9cb96910d2e06fc1e3844b10ea54d4753981313fa0e5c6af43c78d360f1c4d68ea31b7521d61a3844b141e36ac05a8f0e904b1a5c0bb85f304b60aec11f80d1101e5a7c34888250d8a082c14348258d2e1a6c0bb84eb101e265c24e480f84b61ff615d95e28ff71f6434d83a68ff317cc12d86228fb3096c2f995228a9315249ff47b58be606fca5393f50a62243a3d5d37b09b5073610d801310e900960fe8025118904de0078136806f00dc0e642d7806e0b5a0a3c037028d05a601b81688e8300dc793473f806e32ba39ec0372d1d1cb601b97408e0f00dcae14701806e1d02358c0370e7d05c601b8170898f00dc38344c5806e1cf2261c0370d61130601b880e893b1a5c34884f68417082c5554419a54a452c123924286a74a2c95185cb25410d2e4a98294866b288447a82e121f109765c58d3b09362d720c4c35d2a0106060178188820701ac5fb403784ba22fc4658103066a23640c0840b115222ec2f895d3115a00dc46882652a690cd608183350832232a19ac8a9117e0d4c4688037115a060419a88bb1186040c29185f1061213142608fef0862035cb0485f9117a0e847608d4f068e137426f896a806f230c081803706961f621a9c181066a22ec296869b1d090cd6209810391860604081834711aa3d04298849d09862364468939300220d4c45488ad1fde22ec20788cb07360cd2261c18111aa14c46678102893b060446a853102060d1c46184c7062e06047a0839b11b2232c45f81490af217040c0853109861304396849d081e1c02396c1810a621fec412840f0b321c0645d86791d09131e08188c3066b22fc45e8335118d0dee2f08576866b131cb3687bb0ea21c74c1d806910d108d625181390352057a081c1031186060446a88d906f609744658149066a075446188cb02920cd40c084c709861314380872d16ea2dcc22582348e5b230c4658149098a118c5b347018292131c26284c116ee2e0419788ad118e22cc07887af11521d441b18f5311a10cd60c08531098e130c26284c10e020c443968b7711be2e145c08383066a39a2396c8cb030214c40148e85081e22ea380c4c7098613045ac8b5d1d1a2d6a1bdc2c90286236412e88cb06f61fe43fe87a50ea222cc45688c71c7607fc468437b8302130c260849d0cf2103c44f425d8302594446441039186060408188d51e820d744544103915a060426184c111aa527c46088d11a521eac3d487010ff61ed41bd88bd0736232c13281030286127433c8620820700fc0c084c3098a35ac12e810311761cb405e98b691835194454489f913e22ea459c4c7098a62f20c0c8c3116622fc46088cb118e060420d88d8830322a420b88d511c622ec48288ad06ba0602482c41711aa22a426394651f222342460c8b3117e238c45d88a9118e230446a841d11b2033c48288bd1a8632643968431048e22b41a69478920b131c43b48c191c622ec51c88bd098e59b43dd87510e3a238c45d803506fa528471c88c111b1238e20888d5120a22f420688cb11520e6c4714905898e21dc46348e3a9c6234404288c7068e0d7471d8e8b1159230612181431ad521deb3687bb0ea214847a847d98fb250c2436c4710869217e3048dc728c610cc23784f68fb34f34694407fa07601fa38fc2c5043d0766039807503b11b6eb46916286770cec31046afb0921bf233dcf1d010a4bf2334c62f30b50ab615697691ced196e1b083630d76074a30cc55f049a1ab44c14575804e0fec44544e38d1625521a0c44b2b450cee7a680db8dca15d2014c6e7095600a406d87d90dce0926a6786910bc1036e16580da83833fb498441738a4a53840e240db8052036c32a84ab0dce139427593e502ea188c2fb81732a02114c1d1800d08924f1c9e94173895600a437380db09ca13ac0ba81732986195408294b92dfe5ed40e082bb09a219e422593e5052e188c2f98601050a092410e8c4f2c8e2cbc6288c5d1d6a217c62f424986ba0d1c31185f30bee03fc471871f19fa172c2cc882710421f449ca83dd0752378476d85cb09c6589c85641c18052180406d94b90026530c25596ff0dce19e42e084ff0382139416596ad10ea112c1ae80ff26c617cc7fb98130392238c38f8cfd0a32166443b8e06839308745d380c5175d070601486e70956540400783a309d605cc06d94b9002613fc4ed86190caa0722014c2cb095600a437387d901b64e4c00794b900261a7432d86690a8a09247a783a2805312ac373802909ca112c0e08dbd0d390706a6180ff0052)))) (q (q (ReplayFast.packedGroup 6 0x61242a4805100321ffc10d8e5f09525bdc23881b10415028e0aa847b29c6086c2ee84ff0d9e1bb47b980a3144e12cc49587b530260b9cb2381cb04261e343568f131879028e23d94e30bba1bb427f88d302aa115c3ff85c113f22bbc6e993fd078605fc0bb81851472028c0af89b50ce62722051c03f019e028a0aac47b29c6086c22786eb1c3e17742d7815506322f8400693ff3025055623d844b29c61bac2ee85af0b3e387c46a94c32a8a06a4575848702aa281cc098bfb17fa2fcc5fa816f02d1235623d94e30dd617742d78e1f0436113c10c88d491b300fc4e048d5835608ecc0993ff1ba2232a469c22508f523460d588cb81da117a464c5290a4a4d0a463c2eb29aa05e21a0ca25196e33ac1a0865f06c9231667383d91571230e0cb81a114a922ce2b68a048eb7513c6e8888a899300c4017802b1fa5028e051802711661d6a01cc45f099200e47e848c18a6217cc0e648bf8b6616bc2d88a192f0522f6552980d0bb90fde0d083f6917756c4459c07d031d22be22a847a880f262420346cb9a221b2c6a383cd15c117c6287874687ef1b5c1fb89de830f0db41b48187271218842f88029305d22b64bb8df8851f086414748a9870a3722451c02b0de61c544f7489f88620d84ae880192c72516243bc9b112865b6243ac0ff0d36117a436c45708f520d607f8eb508bd203e07f845e8a671884b8681f888f714cc23d929a8a674a7494491490f5240521adc02b0a320d6c451450f8c56196430186d1098259c223dd2891c7e405494e914908f614cc358947723790b6e1f5800d05b511ee23d901530424a241a880b524ee0b7c94e82132d5e45248de85252d96481223dc34724d60d34287847b24ed143e299834d06b249dc73d929a867719c4574411580a2624408a811d101e143c19d859d1c2214046d6480f80a23e3a347c52f0d1d143e296805107d50cee2a38051154a084c9fc854700a22a9410981e704fa047413481fd0676167441a880f28ca149c436850128b6143c9c297ad11a625e4a1591fd0822480a41ac051154a084c28080510a8e2a94109859d03ce09f408e8269067620d4293886d10ea516c28748758b3a0d1c29984f090db00c4017913e906b0144419caa5104b084c708450f8a1e44fc8a3912f133e0c32287d3c928f21d2491d850f24d1203e1b096a08677151c02881e704fa045408e8aa5048616740c2817504120cec0d9949d0c6a00fc632896f0bb6090c7a68c650a02516a0a8c15102ae063a33bd88f1fb63e021abc3572f55178633b85e082f31b7436b8da881cf01acc5140338066039c0bc47fd819a095469c47b5915e182c6a583d11ac5113ea718225068e075418c867b062e349c00884fb09fa101c22787b5318a115a3dad2511b0a1ed430588af07b235923dac8af07b2359a227c011080e003c1a38373072a361421b8ad50c161ed221bc011080e612470f9781086e137c43644379ed6540a1dbcd7d1dd231221a1cc6114563242154c4f70552184a113ca2b18ed0896a71835d06860894042822726960edc82694ad0ffa4cba1dbc35d08ad0d0e1ae84311c9108961ae8225010a0c5c27c8319001a0d0c2189179089e0d741128085044e0ea418b84f9063200341a18431266210dcb50800f309e40f443b9311271e0edc7658c29122227323fec35b016a2b22112c35d089e0c5c18c8085309e538c27c8517001a0d0c21887fd101e2094112480f9fae462405a85cb1a32086c5644225901e172c112904f1f7e3c6c125874b272a159c279962c901f1ac482547fd86ba0c64006831709f20d0c218984f29c6021422787fd101e20960f8904b21e64d3405a824b04da01cc917480f86ba0214a718319001a0c5c27c834308621ff428b835b20963acc91747fd86b646223fdcefd0936297a3ecd1bf25465fb48a547b59daa2b923d9c3a103551aae355924088bf42bc7da90b920ca14943d990b7016a117c855908f285a5b2c38e81eb105241f492085c11c211ece3d990b888bf3ed4847906500e614ac22f47b3a0ca1ea60f882248e77173c28047318a4a060234fd62507561a7c3d444e38486188467680ff03f10e9630a81f8854f282415384e286af0d5c1d246b1816a1494b1888190e9e00147cc469d8a5e074a212c10f2de10d06095812919c632dc117897483572c540d5821b068106ae58a81ab0683019452d41ab96da2dbc0d58b670c5e2c545268983108a1e5ca6e8217168d06ae0d587b316ad06ae0d58a5b00ca2c520d5c21b16da1ac40d586b71a4a109452841ab962a1ac410d834114a2349435f8b6f16d61cc45b686d90356135c2438217168e1ed4c0086010d3906ae406879726c22d1c0d594208d632dbc10d8b6d0fb21cec5b59685100a20fc58a86b104991cee10d8b6d084b112c1a084250dde2dc439d8b468fb3086c5b68b6f106620d440487972d0a2dac1a086ef29ba2d1a3dac19d29aa1e544048b6b141a528a39dc19d16de53543c8883f0c16195c58a46b18d5a1704526898316dd1a6e07680f1166105ce2c082fd038a05ccb6687488d232f4c6038a2b17fd19fea0380550ae9188e5f4946b179d169e02485a689d302b40ec808681c75044071447b9cba074a22dc2ed04a6241a214d071083a464a1e3cfa122b5012e5318b0900962bf21d2d2cf06a24ae2131c26308b50ac639d896f0c72) (q (ReplayFast.packedGroup 6 0xf6c6a74231a686411c8c18867263103de07b823117b503de15a80f7177e04342838bb501e21b5c51740f7856a141c5da861501e203dc53c819b04622f6c36b95370f221dec127822103160a5cb9893cb181d08c611882c51639141e15a82bf05920acc5ed8b1d0a0e2f2a15acc250596309416780ff163a03b415a84e3852e117a15ac2c7184908c615f82c7176a03ac0a184e281ef03dc10b8bda81ef067417186bf183a062c36e823112f22efc07b8bb5052e5cc423d8c0f089650dc15c893881ef08c407b82b5179503de4bc8bbf0d7e30740c582312986309430581ad033a248432f96470ae218bc2478c0f17f2305c08e89490272213407b49798d7e30740c58231298630943058971833a3a0a118c6bf183a0b8c11894b917f11afe35f819d059e3094be896f492db067471a963e92d760ec71d933e92ab168436f9578864b10c419295d092a75abc35d467d893e1392069c18f01a63e7a27ec52530290c665a48b7b14562dca0ead84f03aa089410894e3062e0c6427c84fd001a00449ff98130cfa5c5c22f467d84ce5be4159867d2b22114a49fcc9f295a324a497c31107fa5c1a48dcaa52be637d219fc15121650cf619e833f0a0a0c92487c0cd1a71241e87390eb109e42522f6ce971b3d15264f685488777157c1dd82eb0d5a17b2482ca2b16211f0eafb96cf29e1044e10d821702262f6c35fd4971639044e24386df07aa0f3c08982172f16528c4068797059639f417588348c472f5c4828bd48227085c24384b70226188c35f8383188d1afe604949917a5044e36f82172f16528c402880d0fd21e5c35f838302251afe60487c3162d044e10b832d2f261ca419086c50d7e40ecbe68485080a0a24a6a8112840717a4aa58202920b0a7435384248d870d7418785530a290cce14a847a8463086c5ed8b1d2d8630920dfc36d2f9a085c10881bf029e0a24ad386b512e2568c0d389572ff60db410881bf029e5f34ad3897102ee085c64b836f061e1b0c48241bfaf9a085c64b847b052e0dbc188830f06da06fc118890506663dda482c47b06ee5f3410b8c9706de084481d8311061e0db4482814f05120d1400c85e701fa516470a831f12ed241610b895b08f523d63e7836c91c70b44c128e270532225a250c7cd094103de2f380f691bf25dc32648d59c1a37ea031ce0900c518ee1ed8e2a81c305f40704183836e060a099c6b30265124635e84908043003c01043fd8c760ff20bcc6e102f108de00f823691a714c432a401b8032006a2c7ca3b0b1d1f5e0dc8f968e830d446c646fd9ba2375a35bc2fb1f750a0e3c1828282d3123c0b4466d9f1615e22e4c5c90e810d561aa8d568b9b0b8c6d2406380c62aaa099c6bf0265124635a8dee889f0d1c798443599be246a11cc23904fe0aa2196c38307810c1e3eb8be085b7134416d8307286e0dca183c49703550b6e16d84d106e6121c0098e870b620c1c33686e52abe0e3437e85f7065a14544cd84fe860f0c1c1eb84951a390c1e24a8ae485b710d410d82db07aa0c1a21ac2db07ae122456e42db891234520c5c2db11c6234c07884e317f6062c60f894b05b7062c60f8bfb0ed60b6c2e6844e85b70b6c2bc8bed09222f7461186e10316307c4698c27089e050c0d4819d05d6019c3ca8a7b0f8a2fec25694c9284e1acc35b845311aa123c60c81390e525eeca278aed180e0dc421a808f191523568209339127e45f2469cbfb03161dac60f449185b6308c0c58c1f09222fb41ec83cb14f62fec60394b9286e113a248c4910b9b0b240c58c1f17ba087414b80f11266117c608949d1b05124658f844f17f6062c60f80ed17ba0b6c61186e1297229ec1e98c071d1a30640958491146d0b6e0c58c1f05b62c7ca978bfa85b7050c5fd82db031717340c58c27163e234c5e688d511be308c47a821714f523d66c788e3857e087246fc21911ab062c2e6844e91a717340c582af089d062e15d85cd163e125c4698c2311aa29eca19880d0f2e062c9b08bdc8317173458f8199092e2f344698c2311aa29eca198807105e2004a05880d09a237140948f7d041e2e8c04a8c1b05f25714033873f0a32062a46acbcd0b9a2c7c10b91c917b9234e2e68b1f04322f748e482bb1799173616288d3059e309c2e68bdc91a70b3c61384d111aa37146118bfb0432234c5ee48d58436308c1e79437180d0b6e16d8c1e91a7234ca9782da91a7526460f42db963e03b416d812902562f3460c867b09c60acc10e467b893e1ed216dcb1f0cf6306424f884717ba0b6c61387b580520e9a33dc67b184e1dae01497c68cf72c7c254821917b9113e6138bdd163e57dc3ca8739184e2f7458f819701da126c2719493089e0872254c12b05b5113e1598bcc81cf039cc508ba8886f06ac24d8d5c85b724bcafb423d844225d20b5c1ab01fe232a051c47b05b608f40518bfb08962fcc515816a81470b6c11e86eb0146234c10d8be106323a0418b867b001e631427e92891b4610da16dc0a305b508f6051823d05b7378cbfb852f05b508f60518219131505be6f1868f2fed0556a1592008147234c10d830908f6538c3ff984902aa028c35b85af0b6216cc51398130a92152c006975327124e9c27e821b0b3e16c42d98c3d039608f43b587df117e152c259984908a23524ac883e702de1ed420f8487167a19ca0b7c5b30d6e) (ReplayFast.packedGroup 6 0x130c7c18771286906ee0dd840d23b106ee2f182ff081a4ce4820853930761d2477f922680e30604038816f84b2243a038c181001601c491f8601011637542a681bb0bca46e48a29011251a4a1c29c8529006a0bfc0e387490e8e4a3c2c1920080e30604005914500e200d48084071a47e090c04581cf02de01c20e7c5e5048614a40e3874d0ebe022cc2791b9251a4a3c29c89d124fe0e6c945884f240101c629481c70e9e1c444cb834708f60d748e8806d0336179429481c70e921dcc9bf87a5237249d48089287251a545c0c1968b206614ec75280710c8e1924332888c82df00fc0b7408ba8ca022c12f847a81174e742a6949d01aa4a1c948840d2515002e0c0800b273a022c6f1416f819e3de2045d7f70a8e32d406a803f011607f48a2811502de054412187b91ba9022ebfb928f0a5e0354552876900a2022c6ea8281050615f42e086932289022e55280510a8e32d40a889ec8017002c0fe808b1bc60354add914502df384c947408b80160604045939102de41b442e8253226a03044cb8fd5230207f40ff916505f601244fe912682df476c89381b9230241b442e81fd1faa558c0398765039e45e4154816f0182144489a42a9a3b60bec8b2843f1271073e17f80c302df0174381408b8016060404581cf03fa05ba0e7c1f121d105be18d823f039e08fc0f893410a6205bc12287f924b108fe0f8933e839f092c0b7d42b1de9022e00581fd0302035441281d727f621240f591df049650ac7f44021a4b638dc8fb400b8302217401096af001641b484a90cd03e2012422f90e9020a03542978aa50ed21a3c8758fbd2146053c7ba81f9001a0064a5080730e921d34772875f21c6241c9d3831f0806127c04590d8801721740b791270016378c2978aa5001a0c748bd400bad5e459402482fb0372072c08291811faa44d403980c10dee002c37d89fd0f4e1c640e7917f0d1e45ea0e7c8290f76160c17d81b92cde146429b8ee930861d143b78e911c7217ac3c5970f2c9905be0b7823f020a073a11fcde301aa4a420e7c16f2d5e21740e780d5047e09140f89258847f035418d8ef52d5e17843a7874d0e361d7c11f80c105511786a509695267d0aa603980d505510c6e0f89228855306d40f8882b25e9073e0da885d268648b497c90471ca63dd403982fb00925b74a50416f90ba073c0b782ed06fa1d243a7874d0ee61c6c3af823f0cd609a414a423fa4b647dc8018e372bf6170411f416f82de4a220e7c1051bc614bc552800d063a4a220c6c5d90bb60aa2082c2ed04a64db2010c1810042004418d93fb23b6217408281eb23525fe46e685c1128104160eb97f727f6476c29780d510ba449c8c18fd5222a160c039852103fe06348b285d90bb60bec29f81cf226a094c082431b8302008400897f723b603541218f750c7e280c2e78dcd2ff108fe0568e0480430604bfb91db0a5e06348ed85db2fee0bb4297803b0b520a5c1598253059600842bb83632ff1075e83681eb2101008629785430ada569c2f0864d06360614010418d85da38142b997cd052a150c4ae4181a4224b348119157031a1494aee939f0e9238ec0c094a12596471c12180d524ce56546ca418da046499c0c68377259d063614c91570a4a27fc8608a052496033493382550c7e08fcaba85fb04d209cc8e38e75008e1cc40eb874903fa4dfcb0092cb0b9e38140c680ad068e2062502c9ff2182455c01a8525048e4f243a6875f109e4b2479d926693ff03b48ab837d006a61824fec0732a92558a4fcca6d00ce2f3a4f8d2a922a205ec93e49ef9eb61a524f6c2591f550cf61ae833c874b03c41d249df80d603da312c6251c2925ee07f897a93b70d9c2bc49a181da03c459c48e391c6183a4ccc5d92e7922861098df48f673c849fe4693805e3952337c19b2a5519b628583851d29151679a84508a5b05fc0bb88a1090111362d0844c893b025c2d0940319151106016906681ab14b422085d90bb62b7c16580d4889b1b642ea4441a7f25cf42a1849d18090dee1b1847a8693216c8e1424985960d1c1248547299e176410c86e504265abca40852f256262643b48aa50232006400b895305760b3c2aa86130692087414b82850c5251c41bd83950f66316c0c996a486930a5c1a4437b89561132124c9db0d3a0d1cc4c824913b6086c37285c10cf20dec2bb866f0d261514336876b074e277c16592891342004c1a389990a4a1664414875113da110445749ed8a9a4e5c9b181b32791277e1a3866d0ed6115a336c34713b619b41a38e8093b70b2c9c849d784be0a5a124c6e5049127369ee93c8889b113448849c18cd627c492042f792da012417b480b81fe5bec22f422984525732301c44b07f1169619783831cd110be0cf97e685ef1b5c1699883085e0314317851b2c4614dc3018817272a1e943a382f710161694261407f813601fa4cfc21f154a603427f499ba0a23f647358fea867b10c419e4997836a06ec89a4989a0da3ef487497df2129260e1a38453258d25ee5bf8f2d03f125e622d82969293294c53b849914f924e6bff933285eb0bd40d843d593ae0f54c1e4307860e086c64f45338cf214ca490c0ff113a117a433c38d09750b6eb4182db28d5213615c8cd48d7f2f8c53783d317d5095e12b86208c8b11bc2e745718bfa0c92283c97b12ee191215acd5115b6))) (q (ReplayFast.packedGroup 6 0x173c3d6846f2f6244c42f287430b06448a046c08503de36840e582e1006202342f6919f2332227c36d916d2c72460ca18853f0f361e9470b95d51e4645da046c085006207bc02385271b4206dc20e989320ea41dc44f857920d20234b1c830b20da14fc06c943120c61e6c2f287a5127a5754791906a811b0b84061808d2331030ec49808d8bb2176c4b7863908661912042c42922b501b622f941f083a12ba003c21b000e15e40368181015a02141ac808d2fba06047508fd4811b01b40c0808506b23f2405681f1081902160368fc9030202b404291db0f9e3c74183408580da45fc8218fc9015a5b2c914406d800e02b4046806d061200548bf904310ba002c201874f0e36370498a8a3907360214996406d811a02b403691811c761d3c38d80c3073641144349316818701b48c080ad19a64bdc112933480db14640468309002a002c056806d20da3ef4669886b219a43641cd822521c901b628c821b0612002c07b80ad00da3f54669902d0f9e3fa40aa885a80db023424380070612005442e800b042e01b472c80c317c2047cc1588eb095a127c04780ef1625030e28c808d04360c2400580f7002a2174056855917ca45ec3e7822510c644541cd804722de0bf49de858100ea37041d48715067a4ea43a386f322f20fd4c57406d8612002c00380ad1c763d943a780050e221c6c03682df06010236184800b002a085c056833f01860234820917d12d6334c3a492f326fe1f3c8ec960104d20a341218ec4811b0c2400a800b018602b404690452302347c875408d800e085c184800b067e005406189c5043602b42248959086e03dc588808d16c911260058007042e086c05686f10c820a5c340824304c2411c8c188992459030e061933e867f4a341848007042e00544e2800b015a0cfc21b8b10867f002c00a89c5043603dc056819d29aa5a0c3c8878f107e20dc19f895916ca10de0768988867f086c378818b07e627bc3204307a086298491442df873613a2061c0ad208645fc99c887921d1001e1a380ad04220c1c19f83090016030c00390eb0a4a216c40c908100925abc866400781860cfc184800b060e21741088347043602b400382df06ba5abc201874f0e2201b402391d6800f030c19f830900160c1c42e8211042e0d1c05684371192071440c8749000e010c02491d10ee649d497c81e104e6092c1348a11249d10de1a380ad01aa100c3a7871100da0124b569274880707144b5889a81870cfc183885d015a3f5483684030e161c3c38c8dc110ae45bc8be839b147245e417f80c3086e459402486a1224d10de112917a88070c240058347015a01b4024916506ba45ea19fc30710ba0d1c056818101fa0c343d1871d067e224c836433f83020d1ca3c8243067e5f72183c3070486100c07e8181068e02b4a3c840d9faa29848934307880603f40c08211042e5f3481d840d19f20c1c1a380ad2fba5aac88a440d8bce42ca201c30900290ef6184941b0a46147406a933e867f002c184821704225f3418396af06d203542a38aa5196a0cfc14b95ba860f0a5cbfb43018602085c035830713150d3eb6c82531ab50c0610d8e21295a085c0358c9301ee2f445cd819d02aa0c021a4c60b28850c76a56989f035a40ecbe6897912bd0aa61a4914e8507287462c426b81fe268422f426581da06aa126c6ad049908b62648e670e0a38620f4c0f709ea27220e7cfdf03e241620e1cf43220d05562ae8561031503f629380d51b21031e1b0844b1af502f60ae884680a305548a24029818e08b200ac181002a00a405e8051251102f69db84f900a200fc65a80fd2fae374405e40fd807e055c1648634817b28d40f3405184be03fc9db8d3909f232d42c24029a73a060400a800b08f6014401481cf04b2090c1ae803f05920afc15982cb2f3603f405e81e904ca4a2c13581c3081a45e20e1c8c903861d343af88c924020ef4947426ba5f2460c823922d05f60124017893684cb00fc7318dd106ba0374243839b063e12f423984fb09ba0e546d1958b1e1606ac7e09453068107a601f80fd0192398c6e8979b06ba06f4132826b061e22b414184b709be292c0f4850c8507127c75f85030c3e1142135c1bd274e12f425d84f909be271c4dd81e9840e07a2132c3a32516275421b41cf80a200a41ae854d01fe34e4b0280c90b0a073c22894c316fe4a420e7d59108921ad435e82071e1500a6132853127ca527c1ae803f1c3a00a447b41bb80aa0db2028c0511065061e2979480820309649d2408b8a5e15da028c051009a01c60a88dd0804714648c04015830201c401191b9004600547a09290802b040401f835d0116460c29882650caa00548bc9135018e459417d8047036e3f544518073224d022e011808b251a0404011835d068e147c06e85bb24e9040623d80238116040499991d722f6097c17680228203022c3fe825f0a9a061c8ef9343020248b20c3c2ed04be00fc7a082950312061a080c583132e4d049989183069e2d8429c8e3b05fe566a038c181001601c412f854d0c02022c3fe89971e7604044ca917f222a45e48c08f2b22fa14e417f868108ba449a080c0ff0a9a0404997840d26750406294803f020202f40a1854d037647549968f5524aa40f499585e5048e00d4c1d8681110e59643a496c910e63d244088617000a09ac9bf85c30afe) (q (ReplayFast.packedGroup 6 0xb6014906d002a0c2401180d5230217048938a310bb2176c185843b1b1100a62438023001a0354016802900663d9c8c09343036a0084464837d0302002c3a4874f07364e7c9d4871b262e21a417e897d00ea02cc0578145008a131491587f728823a4420a9724806700a401180d5001a121c2e080330302002c1cd8231008e1c242c085832439011e290802d001a170472c916f05fa160450b92931f4e01d405980af103e05149cf93a9315e449c0dc944b0cce011426287f7082a11a2022c045017e1bca019c02301aa011a014c02301aa121c01480330016011e0108db28067008c06a8033230610740c094e322f500ce011800d0b82008438481810b06538c91240298432008c06a800d23024d0c91580210496002c44c8bab17a202cc16582b317fa0a7c5e340238046170499f917f2452160c010800b0a25008e0198021002a00cc00680210016008cb18874b272a1d343af874f0e36060401485c10e120244920804709e6159c0bd921b244a08941cd922700ce215a023d2931c6e4872019c029019a45bc00682fd008e048400a906d0056008c2e091272526285c7d381b9103e016c01940cd8aaa011c5f28121030245ec112801520da00340158029004617041cd86cd0d56449a023c1210016084c01480230b820334023881a824300a42e083591462449a066d6230dfe4594b579114805346049478021001615540178029134a084cb578e3323ba1d2429c937f2b0609a42d44029805e0084005851f0b8238cc3a593950dfe47748c085c11cba05ec97b4021801a00d410985c10612008401491db047e5abc78e80cc8053008418485c1001a00a438497dd0b065c0a014c0211b6a4cfa010c121005200842e0800d025e00d42cb841d0b064252090c0290042084c090841d1e665abc0eb4121805200842e0800d03160484097c41d21d5048629596310e9a1d7c305859880530354010830903f200a41a383572c724cdc20983252661008618482130436008409080d500520d1c1ab96af03a619dc79d83a682430c24109812080430c24109802102434e746f181d32d5e3c74bee40cd8b2e160c18d402180420924090821b019a097cb86985516fd033618486010242008409783472c72003401a85c1048e0d34066925b2362493c43281eb2ba63cec4398e24819b090cb3f80cd04ea0632097c3473132084c10d89532d5e2a94958801708ae1a3433b4021824214ac00680350426170418697dd28f21e7c123875f025e1da41398020825f4fec920884882430c2410981d3154a006409086010612074ca3c82431baa17642ed82388243084c18481d32d5e5b42048c5c121d6490484a40478ebe490489340238a3e008a014c5c1268628c4916400da0220ddc9ce9047001a10747de400da07e00548118fbd001a14c406a90431faa011c81680492022517c80182450051011e7ea90231f7a003406a90430a6206241ae822500223fbc81e901128be400c1228029008e103c7f490410736250a006cfd5208e408c006903d0122519420a8fbc8123410c0489046801b411c0068091208500368119047001651941b198751f7a004443f874926fe003420297b10bfa10cc0c3808b1fd214d42a0958304d2090420d93e921be4102006c36330ea0034ae8902d0ee651947de8529200617943359045083609a48208a39206a16040c198911fd1024600580151f7a21fc3a490230a52105481e81b50836410451c9035208a0bf42c08091087e10c47f484050a72544c8014091802a3ef4811841b208241140058ecf0a52105481e8a39206a06d4816853702e500a600590231d9e1fd43a6875f0e92147c298901128be400c22e870d0242047c22487731bbe00a4772812f01221c0222ec53128be400c822851f0aaa3b3c1a38f572a020c5c0088fef207a103c2f59041073640d4949855913a1112681e901104c2234a21bc449086e34fcb7f8d18886f34c421b82c516bd10de69e821715a610dc22e82bf18dd11760ca865d0da237a2224c3ed1a3110de09482af198510a6057815f024a05c2206c65f0d29100e35d857887eb02d448943bf88a211ea19fcb452f46295a19ec78512fd0cee51483be860f2ca462287c318950b8652c8ab715ae1f0c56742dfa7920a3629484fc82170424085870283df186c00341b7a1a24c1c20a92fa8267107420890e281df176c2e7856f067501560468085210607c45c6805501de1da410989da81df0cd413c94ef1f12173c4ed40559cba1544b4986272d5e02140f88b8d1cc20cd465a80550a021a64270818f08e23b3202ac551196a079402a88cd010a07c45c68e61066a13dc23781330ea613dc4889477056650ea061c371074102360f581cb1b4202140f7808d068e030c0db80ef1b66075a0dbc9310bd903be0188b6928621e6c3d2889f01de06dc20e980720d106de8b68e1722ed03be17081b7233203bc8b641b7883a624c83480ef88da14fcaea8427080217e42fa873a818702341a3808503de011c2938da1036e457c8b1894f22c2227c01d9153030214fc061850101de109caea87af0e3a3f4ca1691228187454c29f818122c20d1c0db81cb0bb2176c30488b3018610cc077c4052c1244c48aa85e51279030e6fb8a1e811b02140f785271b4206dc046915f22c6253c8b0889f0af2454c18582fb0a7e114c21384332baa) (ReplayFast.packedGroup 6 0x117c0d380bb0136608c2f382b9045e0924182847f0a9a02ba124c9c901aa1062117c293272e5a4401f8c6483d30844036822d03aa013410d80ad049207a4bc582d101fe20d440594d505324d8c22f878d2e2a3cb4a0585a311c6072c100837b015a386444b8dea83d307540368249061e0c44108903b2f9a013410d8143034e179c4fd82b9045e1f3c9ff8aa512d2140c28282811e8e3b4422f839f090e07a40788c9c845f02b412780010e2e1c7438d86f910521d3c1358e273026609411f858306be14842cd8615045d09ae056826b30763d748e1426b815a3d74888424f815a406c7e896e31fc90926108903b2f9a075412485e7015f33e4057860f1b5509261d3848700da0134120c83528d609aa050d13f049649ca036c0a100da08b4164804d000e086c5289787046f525c509406d84860754036824106d21f3c11b424183aa01b41d083a70422090c02682370ed21f3c6098df480db07541bd806c845f02b4713860f047e6094039868104da1f6418f858880db075423d8243015a0d74036822f203248244fa914c845f001c10d85cb01ee386411781f1224108be0038eeb097d07a600381e9045e4a9c905869f24f508be00380ad0b96406493c8faf0ed907a694185cb2509028611681d5009a086c0509437045e5f341208cb3065e349462393c72f9e366ca5583231b9a0d4c0f44241809a0efa11bc0ad015e0332117c47b03aa08b41219437045e0134228422faf9a0284026821b1a4a311c35193c7097219cc527835306c63dea116c2cf03aa08b41658835009a0efc167821101fe117cb8a821b1016013413597cd08f651ac24383a707460c3c1ae82bb19aa08bc69293c711a6397a117c007079e086c11782370d2e163211bd4712f3e06ca117c21d175a14f4626422d859e0b2c0b541d5809a21b2057c0ad01fa09240578e2714c2507a05fc523108101b605692a7229e21bc93d404d83aa084403681ad20762bec3e7804d10a202fc273896908a6213443a41d5809a086c108806d035a40ec57d87cf10a202f405f86f111d632d428184f92f9a25a414082c90ff2096422f835303aa38640a483f308364aa20eacbef09362c4a026c0bf00da23ac65a850309f25f340d68211207625a4140809b009a52b43e78cf92dde10142968399074652949bc88d0817f01b44758cb50a0613e4be681ad042240ec4b48281009a603457d87cf017e33e41b684dd045a52940ea82c911a108b62a781bd035a0c4452582370d5107569d3801102d60ae430940bf80da23ac65a84f9042206b481d8afb0f9e07541518851045e02fc056831710ea20740a1822c845f12b443a41d580da23ac65a850309f25f340d68211207625a4140854f0136013411788e704b2010423d8a4b03a902be0038dab0d6202ba036c06d0482086c07b82170316093ca5c847b04e209d45dd8bdf2ee22c4213ad4dd0f221cac41f8275021a18c46529735164109d65e096c3161d09c6a5c88eb0436001c2568fa905920e9c70e8b7f1b9a4aa495591c506b64072127c0bf068e08ec23d4241842e5b6412086b52b46114c1a3823b043603dc120818b0d6a5324b6c8629042e52e4b99849f1372182c9c18843108a1fac3c5879729ba188c5884249815a235c1544245847e507c208863680db086cc0991bd01aa08fc2688007015a15e43e685011b9a0d1c22583610a4e507ca5688eb0c1e210404d87a30f3a1a3438e87cb1afe0f7c138806d082257aca2d8e7084835f34143423fb0260354257423d84c21fe41554231a93e1df40d581d11195075e88181c5a2023f0c3d49072831b14c4742963d0a890626b3381e083074aac123924682e72b5c0328bee828f182cbdb41399b6e34bc2478d3a817b34f409c8cd90dba02f45af814501da28ac4058a2f08be34b40868cad04b24f2a09cc437028a21b205ec14508f6115c22982cf1a7e34f409c8cd9058231bc31080bd074904e60d4860b028a27dc0ce964712e21e343c786a7195a502c41b84d5023a5b6424781cb1a3234c409c8e8d031e348c7748207187105160a38b5f028a34dc1768cd926c21e54404801d059e34fa0a3c1451a6e0bb424b8c00828b34f40a38d3f0da20514637861113ba05cc16282b919b2330c078819d13ee197c4408a2f2f8616543c6862d0c56059428c87810fae0a920b9c145028e34f4637861116be03d421b8cd905a227dc26587911a621dec11e824e828f051463794c316be03d416382bb19b2330cbc484cf090e1ed468c4145859634f415f8cd913ee1e3c41b8d3f05920acc5af840d198504ce0ce963f0f2220fc3f4879700ca0bda097c3831e0a1ca2090c0dd023e10a2066cfd11fca5fb480d40bf800e086c49f40afa2223ee489f40918b2217c202dc0730a46051c1f8404783421742022cd631a965d84572403599ee2b1c1e88d0880671b94098402d86e60082014c1331b61008e1098df52901008601185c10052003406a8021230245f48c193871c62209c38d8417005a0524aef91268043008c06a800d004200d4464800b2c621d3c38d8033005a0524aef841b245900ce00680210016008c06a88c92c621d343af80290b824cec9209226805b005442e800b00521704873906d21d621cc0fc4029805a00a401185c1001a03540108035119206040058015038a43ac3a6875f252643641cd94e321c9))))) (q (q (q (ReplayFast.packedGroup 6 0x184672821b11ba04be1a081aa813b013408982ed052a097c057808f00c201741a382b304221144213835d305e0f9c0e5809904360bbc9b18243015a0c8c52480430032027431c8407290e167c1d48371025e052c978887c8297013412f936300c20bb4bc58007015a3c440a582e528d61e341ef940b0fa63b7c100414b80c20134176978b0132086c0a58d07197234245a78d050cbe04a430583648297086c46e94a31002502c3f7820502ce119c67f8d031a02157c7b7412f813201840978c33185e55c4618412fa8d60c1a02ec04d05da0a5422b805c811f1f3c047405d80ba1f3ca77405d91ca0172057c04d02260bb414a825301325f3403080070436116c14486c5025e01740ae8455015e03dc64f8e0b107a1ca40aa839b07aa4d3a097c04d02260bb41298061025e08541b6412f809a0bb414a809900c204bc1ae81bf12ae26d2097c04d02260bb41298061042a0dba089d3910099026e0898a1480c3018404cc04d059639f2047cf1d06d20172030c21700c10176026821b00b901860d6903b1c420184a6486b52f9a01342d4895d15f623ac73e825306ee0acc04794ad03aa1b3c04c86030136086c097814517225b0c6d441459456365cb618b82825f001c10d8d0d16a232ec24d80ed038a1a2204dd03b15f6013473e81cb04860ddc1598007017604bc07681f90386172c04d89b3109e4402097cb25025e2cbc5a98b4b0c0a2d02097d4dd0f1a502c1028b2d126a2c9a05dc18b1372182c0fc80ed120a2c6204dc8290ea2209c38d9363000e02b42e58ee7136657ec7ee40999c4252b4026821b13c2026402ec05d0289026679c8d27295a001c10d806b01ee062c1e5860b181101860a6809900c201341298295025e137415988eb0136027481d97cd1c4252b412f81ad0436127c6f6814b14921ae405d8783068a0da41cd830f11be00ec45b89272d8623f20a6c061009a0a541598487043606ac7e09827068104be475809d2f9a3884a56821b2b46053c35a8509029a0a2204cc09900ba52b4710812f009a3ce414b829504a627840a78982825f23ac04e903b1c4252b404c800700ba0f2c0d6804d09ba3cecb288301093e04bc0b681a512d209cc5249765056601ac5d641a5809a25e4229416d835a0134505989f0922268a097cf39009a0c7478e40998132121c097821b1f82609c673414d9c2237fa097c8eb013a40ecbe68e21295a06b4026821b093e3cec097806103a20a5407b803b017626040a595a3148a1ad40a680551c2225720a6c36f06da06fc1cd8de6829713742258d78825f127c71094ad035a013410d81451e720a5c14a8253056627844c1845b029e292c6e5409984363884595804d17262d440ce82e90f1a502ca568b791dd2072c2d597cd0dae0184129829505120acc31487071685018614b804c80bb085c04c812f034a07040d38cdd16c6535c3ca873900ba121c24f8d3501da053202ec04d042e5ab40268217013206940e081d529921ad40d3812f1a822d8c66e94d70f1a502c3ca87390f221cac0ce89e713c60a5c14a8f3917de094cbe6855f11060a2435681cb0b0e017403080ed194a05b40b2810905f2052c4fe89b283ab3c5402641c1809a085c25689fb13ae3ea20d3c099034a52b41088c3511d6013410b821b052a0a5c2bc82c91e2a0acc12989e1034e0d3c0a78cb5149607540f481c10b0e41649ad910702922d120e0c21b015a0fcc66981c083d3086c2bc919b232e126c1f941d5813201340d28217052e0a5415982530422069c0a7834f11d632d45258261043615e400385cb1aee164c0d2804d0132085c14b82950566094c10881a7029e0d3c4758cb514960e8c1b8853503960b2478a93630486023ca568c3509a2001c05681b51dce1d243a787d107be07544d78cdb185a0b6404841d58b260b4ca6e87950f1a1f14a0583b5040a0bec0488c3a834f01340d28217052a026410894ad052e094c4f08243043615e400380ad08a60fe47a2898d28f2172c96d839b0eed06967c981d5034a069a0eac12f1a39069eb6181aa834b01341648e7c825f04bca568098825f02640fa94c329723a8c10b800704363bec6688d150dc203b426584cf18ce0adc65f4099842e001c10d812f19e6067437094d50f2a202404c83cf000e086c00e83ad059e51ec5ac40998436001c10b812f19e60674a6a878d0f02502c3ca87910ef634842d081ef0422026461b89bd040a32ac0e581a7075a0694695815d000e086c10b8cf3126631b20d2c34f1ab631b411081a4834f001c1b98211186e40ec690821b059e0aec40a8cc11dae043c695834f1ab608849cb93ed1b3234ba097c1a7286e2d7410b978b19ae53543ca87390dc240ec0978b5d01da085c66b82b30596330412e9494825f085c66b8c6d099634bcbad8487025e345a0d3d437042e1b7c0d381d5168a0a0cbb541d5a07650dc9b08795101207540d5949916c6539c7b041d5834e5d0c8e486a518e60aec62941a7a86e0acc16581a7293233148e48b62834f0b2ca1b8217168a5d0c66e415d843601342bc845b08aa255a078d5f5201d02ee5208ded004d02be003821b015e607a036d15103e24aa2026c04d042e01b41a3886c815f16e4003406d80da07a40268007043605aca1b8c7101e2117c0ae81d5045a01b4be6903b042207a410d804d000e05aca1b8c7101e2) (q (ReplayFast.packedGroup 6 0x84c67c418d82e61bb44eb4173a73a16c42ee81531c7d02ee2b7851109fa0e140ff83a0808b02ec02240ef86a6173a05dc0bb08960bb40b986eb07ce15b42aa85d901de2ba431494d3069a06ac5168ce12d4a354a022c17305da3f8c12980bb06c215540108451042a132421986bb075a103c36e82eb0f221e5441f88090ca2182c2e7834f008905ce1098fe30566094c16485d905da02ec1b1856f0ada05cc375844b0c1203bc20085110712141a0b9c2150362281c6e58daf064d02ee7f185d90fda054c1b1804106c20354c1786eb04a6153cac8828b0ade15b40c683a70ed654bc26f80bb1f1a167413c8172831b0d1c11d86611f1a0b2416582131bb20fe20a9c21913ae176c038856d0ade51940e9818d0432054c0f38361041607ea0c6c18d0399082e067885f056107eeac8837483cf0d1c06e855508a254bc11d806503f5054e038946503a615b46e8892c80e30864038829704aa0a542298457016e04742a38cb503ce054caa241e780e20a5c12a80b70bb6374410988bc831b152c2d98ff704fa5ca4b0293fe80e351940e985473132114c22b80710dd6198c07f960529a654bc0f3839710ed01c62a3825927966244b5c896100e105ce1d0858b11760e7c4d4820a806300c401784408027004c0c64007800e05ca022c007008900d60038034867f001c19f42e1800e0b82077c01301dd159e0038c88867b001c19e4561800e3bc22acc00713f11546009866c8a9f004c3d940e7800e039a2a2c00711890ad600382b48a0f004c2834541800e381229fc0070d7d0bd600382f48a7b001c4a44531800e2482296c007133d14ae009892e81a7004c06945238026235228fc0130d85147600388c28a2b004c3ad4513800e2c0a288c013116513f600988a88097001c0254263800e098a158c013056113ee003868489ef004c33f44f5800e1c7a279c0130ae913a600387b08793001c1e444e7800e1b2a270c0071eb11356009861e899f004c32644cb800e283a264c0071dc5130e0038b8e897f001c37e44bb800e251a25cc0131ce512d600989728967004c47444af80263562250c01311150b7600382dc8923001c7544159800e05620fdc00703f511fe00989a688ef001c743447380263b1a237c0131d7d11a60038b8688bb004c6b84455800e261a224c0071445111600388a6887f004c25a443b8026111221bc00711f110a600387fa8823001c360440f800e12ca206c007144d101e0038676880b001ca3643f9802625321f9c00718f50f7e0038af087ab001c54d43cf800e321a1dbc01312c90ed60038ab2875b001c49543a5802625da1cfc013111d0e06009877e826b004c09a437f800e25421b9c0070bdd0d96003889c86a7004c338413d802604f21a7c01312290d3600397b4868b001cbc04341800e44e2192c00715a90c7e00394668157001c055421f800e087a18ec00711110c6e00388848363001c0d84317800e2a4a185c007154d0c1e0038a94860b001c54b4301800e2a4217ec00715390bee0038aa0804f004c01342f7800e29d2174c00714cd0b060038a70856f001c53442ab800e294a154c00714d90a960038aae8547001c535429f80261452149c007150d0a0e0038a7e8503001c5474275800e2a0a139c007151109c60038a7284db001c55d426b800e2ada127c00715ad09260038a6e845f001c567422d800e2a0210dc00715a1085e0038af68423001c5664201800e2bd20fac007160107be0038ac283d3001c56c41d9800e2ab20eac00715c507160038aa28387001c53b41c1800e2b6a0dfc007150906f60038a8c836b001c54c41ad800e29520d3c00714f906960038b0882db001c5544167800e295a0aec00714c505360038a588297001c5834113800e2a2a07ec007157903060038ac0815f001c56240ad800e297204ec00714c9026e0038ab08133001c55c408f800e2be203fc007158d01860038ae480bb001c54f404d800e2bf201dc007157d004e0098007809a39f41648006801327345214007800e085c02e8099043600243c1808f0a5e026c1d3400980c2001c10b80991369001e01d804d043601746e6857906c20d1c1bb82171cfa0a541348243009a097c12980fd000e0024a3c8fe1083a3eb2004cfd320563edc8008ae70079001e121804d04be094c07e84c9015a001c004803d0e921d3c3b9871b2bf647cc848866b242d00260569381224644c48a980c105f6169a003c007015a362caa88a6128f21e6c004911f1aea44b201dc03b042e01fc02e852f011f0134be6821b052e0a5412984a080ff01341bb81d500a9017602e809903a2013202ec061015e017447a8061009a044c057808f00ba0bb414a8279039606f404c821b05de097c9b1978b04a6090c003835d305e1144108809d090e28e425e84b700fe5e4c6f6845908de0fec01385bf008615f40a5809b039e05340ae82e50f1a502c1db85cb1fba3f1481790391ff640140da83ab00f203041c0415daf26001c10d8f3f19e234243059454829b001c10d946b1e7e2244ab88b2e8137018404d80068297090c05681d909d21c5438e93a910520dfc0a592eb22ea21bc994414b8486001c056826d1d3245ca04ec09900c2086c02682ef015e044c176829504f2023c02e835d305e1144108809d029a0acc0a582370355053610d85a507460e2423b85be8297) (ReplayFast.packedGroup 6 0x1e541618065031624345fe813317e503be1d480ef03aa03c4a068f6281df01940c58b9b1ec6503411140e1880e006c0f4806517e1028e2e081d721f246341259352805b08640518407005a03ec45080e10ada03540a980ef0dd62e243db85d9196a137c21a40ef805a101c05180fb01c2155445081cb0132006c010840d09f6103c03293610dc658443c881d9107e03bcc4181c081c30da40f38de680fb01ac154402d805a006c203402d83c207b410c82c9069a00b4137807d0aaa15bc2b685db0f32008402285cf09ca18a41d696a5081d01f603e80e1047209bc10c81e1059207b416580210ffe0e4c20691190356352c24c8d448727540c52385a880fb0384109807d072a005c552844080fb084c0f68dd901c237dc220407b80f601f41bf40e1805a07b40f082130592086422d85a901c23974ac896ef072606c42194239805a0d1c10c81e10592084c15983710471110601688bf1cba17746d3836c886710cc2244239813206ac08887950f1a502c11c8065058709d404d81c1021e3b5a137c21903c20b241a68d1b04de15542e786290586062cb528098858709bc68d85cf0c5207842aa821905920d3404c80652d4a0752137c487005a0d1c0f681e10432098410982cb05660b241b885c1013206ac08887950f1a1e3c39c87c528161e0441b8239058609bc03281e8858730ac620865f2a0a23b472186d7058509be1b885c11dd25994a8d81cb1c1e47ac5b0885484731f145e38b9b17e23b5c774853b214d00b601686eb03da07841298219047211043ff85dd117e356c137895c8883084c0f681e104a608e401686eb04be098474098992c720e5400b801f117a356c2298c56847316a40f6c0a3047207b2168c2190592084c0d88a06847303ec0f084070ade08e41b180228473101c2b78213123507867f181e1088a3a040e980d50bb2084c0f0802d04321bac2208a1b154a361400c82d1047225d20bdc5c1201a40640bd8fd083c30784222c4411fc6111445f978330263bbc796845e83c311047f180a30356074c2b7856d0f321554109821901aa173c71f81e10132064c314827f02a606cc79744419fc6504422084070ade15b43cc80a303a6155401082190426173c04c8afb0c5206a4981840e88833f8c22084458bba1bac016821301463c02220cfe3117e60d4c09802115d61032219c07b031d07b60e988bf1cba0da4ae0802c83c3078c0f681e08047035410981d30a8e1da44ec85cf004609fc0a98266806b00d4a4b84c2884b54bc3759503093e1522204c98f132107360e6934e87f35b0c5f743e186ba189c0e940db8b82162406d899c877f21b409783be87af0c2c1dcc06517710736980817b231903662fb83b881a703642fe972b004e07346c980d2872f182cbe140f184ea59940f440cd87ae11ec06a901d1fa200bc80d85250a5e0e5ca32836308be092c1f081c70e921d349d4875f1fe638dcb2685c10d0213c480b80cd001a0e6c1e980f087c33f4406a901d28ca117c1258363005e183c75d85c112823fca1ebc0d5203a3f44805841728f2107480b8243293a117a1cbd01b1fa200340ff900d06a2028c29794771fca14941cb80bd06c640521bac24b08bd0c1eab1942b273e207c30a8a4284070ddc730412d8da218bc2128169032252dc3f285c3107503ee05181d281cb168c04a82d903465ba40728c1b06ea2004406805900be502ca1a85e90b0601cc085812d024e03ea085c73f098e58040858758824f02540948127040508ee1838065174d024e60596e90d5a2bca040c4992866200c41b940510021e0440683db0daa0b54ade95a90252543432f878901021a1c2f287750476024c26343d182ce2d3c1eb83d107b62d145a4801b16a1024e04989fc834b3ac40d242739d3a09ca14dc01b05350f0e010821e81c305d4070439f86a6163a1cbc1eb0e810266409809882d31b440b4438d8ac66172055c21301550e16225986686eb0f6c3d58e28869f5bec1ec8364866b1edca2d8c64864f087418582fd060e5c3406243039456320a158c2f102ae06c2078c0f11fe507760ee821e8523328c4b18967167616d462a427981fe0d9429942558052060211dc2d9012a1312105c021003604bc10c981303f7233c22284cd1429079e0978e5d06d104d6781812f8ada11ec1b181d306ea03be1b0856f0ada26c432180ee819f255c4cd80b50889006e097847b025e006c70d836d0606033c0108347052e090c9b183210b82397405dc9570316266c05a82a912da0bda00dc13504320a5c165856f025e16c400d81e73192111c276817502ee15ac05d83eb115502ee28880bb10cd079e09a8219052e0b2c09781e706ee033c78694ab097a0cd20f3c12f026a086414a8297019e17040ff93fd0d76374c9b1817f02ee061464b84ed0a2202ec2be838d0812090c3f8829103af463472a9350826b11ec097c12f008a196a097c5b10bba1b3c70d98c50ffe13fc067801b075200842e0834703ce0d749fe8dd3078605dc51c812f07060c4409a832303ae07ec50a80ed306107ee788806507c203b47c387d2825f28e47d480a3052e0a5415981ab046e04ba0f3d8c50ffe16c448b83c2831b07540e080991e4a55020b9ce5d050d033e0fd818d02e61bac35a85b103ce11ec1ae8473019e0f0a0f3c5b10036079a0fdc18d0b62006c01f81e783a6))) (q (ReplayFast.packedGroup 6 0x13629a85050a060044016831100321ffc01083470b820d74228851f02f627c4213818910f602d403780870e2a1c6c3d2874f2baa0df48a04045804e008c24382970481008e1098023005a004418789ab1cca3a1430e81d11dc2078c0228023002200b44d58213061e399430e81d11dc2078c00c802700420c8c8df92a1202e0d6c9514045805a0044188801930921204250817d02fe015c021c35d08f5008e008802d06220064c2480270046010cbcd85150646006401085c12542405c95192a5240e146c42a40438046009c0d88011005a0c4400c87ff004e006c14a8e63097e5f5c46c8207099d008e011845100224d8c01180190042006c1a385c106da11ec1909407052e090c05d40238046047400880190ffe010c1b6817300460044021801906da004419b811d23c24f0401683a3061e0c4400c9849004e006c0d880d31ab6053c03d84f707fa3b32021c023005a0044187831100321ffc013835d0362011402182150aa65cbc1cf8d4880870044016831100460d7401381b1008a0a5cac883a30032612400d807b00860e64663850301ae0b42022d591023a00b41d1801930921ffc14389b12ad6010e23c868b09e5008e0088019004e008400d829508be07ec4e4841b00d9006610c8011005a022c1d0835f00460ddc02280193192127c3758295042629142ec8ae90ade0a5c276817509a2090c0138021074a3c544ae936307d6010c6ce81b701460eac02640a3802200841a385c107ba1f243e987a50ea20ca427793c8811700440168023008a0064c64849f0dd60a541098a450bb22ba4013839b1e2a080a00cc0110ada008c1bb8297059600b40228027003606c4109808b00320d1465a84bf11564d8c288857d016e0e2425b8323014502de008856d0ade0b2c013802d07460e7c25b401980460a5c165808b004e06c40c7825f004600442b6856f052e0b2c04582130bb2176c14a8027005a4d8c6f682b3016e005c00c814106a61f541db40b780220a5c1218045004e1704552813d115612dc19185110afa075a045c027036200441bb8045052a15b42b7801b030a09ec08c811d0b9e14241a988d9096e1892011c08b005a00441d0856f004e008400d8347004614c405a80cc81170dec0084027805a54bc05b83bf0426009c10c8333005a54bc0088451084e022c1ae80b700420b3c077802702860d1c2e0817b13e202d400087150f4a03ecc0981e30a6a575493c81f1228103ee0c5860b034d03be167877c804f612405b847b016e00b4008808b061e0c44a97835d08a25b64ac889b1094e10fcab583fb03be009a05bc2190ecd022e10c87670022006c0e9808b06d204d4a03408b802200b40e988a1025e273a008c01101dd00ce019802c809b1704b539323243e25048b840118fda0ddc0168011074e02dc026845704be0b24165890a8023013422b802101f6045c08d801112ae04cc2084011805a045c1cd804d08ae0ddc0458df330ea176c2ec8e150a860044327413381f6045c08d8d5b005a0e6c0268457070604ccb1c83771be6100470a4133822e00b41c1838701f602dc08d8d5b0736013422b828b0ffe61241658289099e05f40ba8185007e0c540af823d0c49046e016839b009a115c05b8187059604cc72e832d258e04e408d4133816e0b2c0268409258e046c164825c823717040e64117816e013422b8021051600b41d18487022e250c0c383c1258e10441e4946b00ca086a08bc0fb016e013422b8021051613246ad81170822144c1e4882305965f0c305833c822f16c419c985881f7094c05b40f180d61564b418067038502de9c88213009a115c05b804d023622ba05bc0b701df013443640b7851e013410c82972db222ba038cd9f03e217b2026c2190dd603c49f1989901aa008407d80b7009a01c4229813307e9013605b86eb005a03c49f180d52a5e63249da80ef02ee0a6c9fe839b009a573a05bc0fb0dd600b407893e32c72035474685b100421704a3197b10c7202dc008987511b64d8c3938085016a25044808ff481f71bac01680f127c658e4c4c80d51d1a16c41d480212a5e1dac26885c108520f8c3e9875101f6054ca3197b10c72004408b987507420dc417080b7087624ec28b88b12d4e0f1c4e993c8816f1bac01680f127c63a342d88639002261d4bd8889f080602dc0e9415381f613442e0802101e20ea41f187cb0f3a1f4c3a8871d0dd64f8cc4c80d501de01c4099891317120a5c2938da1048652846c58f9d242904ce2d8868f03fe04cc21e40ef9bca07fc07740fb8dd600b407893e32c720354746952f0ed60a6c229840101f663241cd844f009b3744730404b842e02bc02683e90095053667b8d730cd2361a099c64308ba0a5434e40fb84d60534127822f1b720842078c02d004254bc3b58219069a03c407d833f02a6057415581330139054e1e68b1716fa054c5bd40fb81e200b410c876b00ce03ea0a9c60b071904ce2b1839681f703ec03581a681f75b0c03e40f1843200b4a97876b01e209ac0a696c3049d03c6016952f09c2086401680210ed601941fc84e881df4f042218f0681c30b6c68b402d843203840d587670059038610c80e1032600b414b8099080e0b2c08887910e5603b411b948f2d86112c6aa40e1805a038410c829701320a5420383470b82084c07781b904a60acc1658111029e) (q (ReplayFast.packedGroup 6 0xe4b8e985c835f087401c830b2e1a5f0a0b5c0ff0a660d9433c806512f504fe07f853306ca5c344d0867930f2157c4bd4135830a32d4143412583621a6a05cce030025027e2b181c080731dac1658039298603fc0d580ed035e138a01cc2cb29861b9c2758135090e05ac17694c30356026443894530dc200e203cc053014628ac03d4057817232f424f809f00ae0494094848116a608d4164822880af02bc0cd80b9197a19ec02b8e8d19ea168404b83d305aa01e451e83b10f7e043ca028cfb03c60e1409f41e383c6343a03cc09f015e19ec6878e8d19ea02e465e8459138626fc02b83712f762d4c04b83d30b42066c32f86d3093603b43449711112a55f42c885930c0e1ccc39b80790f7a20bca8785d483c722545a9409f8d6619ec6878e8d19ea02e465e809f19f604fc225867c827f04fc057409f8d6602bc04b810f015e066c16a85d716a6126c0768129013e524a09fccdb00d2062a05cc2bb19d204fc33a849f09060dc414c8d0f01720ae45a989750566078c13487e681730dc4687849f05660ae45a980b90c425c3424d9234817302bc02b8e8d19ea0f4c6878a3d0f7a20b415c8b53032a0acc11d87c70e4a1f043bd809703fa1b4c24e98850172558c9cf87491c765c3412841e5893e27a20f1c0af032a015c3698c31012a02647468cf507a628f424e9843308a1f1c3de96010e4a20b43ab80b9310a1d8caee41e18b46247a0efd563057e042a0eed58b0785076623696091932142c6e741d781ee05f41ec83cb04e1074e9d78020826b12ac132410b83fa0082016c3db0dbe35bc40387211002502c406812b091a068c16c85a3012a0be4a1a863b2c0e01cc041810a804f052c013802d1c8e01fa013c19d2c7e28ac0478027199635ca011cd6901320184011819d03ae352c09a82ad075e0c842aa836b0896074a0ebc46303a728ac6aa41cd81ee2c6c1ed82aa838b03dcc348c7f055507060aa80f68007000c14841bb8006277a0dbc00303b906c6001834e828b000c0a240bd800602f20d2c0030acd064e00185608313000c1774187800615120bfc003056905f6001853e81ef000c07b417b8006231a0bcc00302f105de001834282eb000c9fc4173800613d20afc00309cd05660018fc082a7000c25d414f80060b720a5c0030349050600184908273000c0ac413580063b52099c00308ed04be00184688237000c22a41198006173208bc00307e5044e0018ccc8203000c1ef40fb80060f52077c003079d036e001850081af000c1da40d380060dca067c0030f9903360018324818f000ca3b40bb800615ca05bc0030af102ce0018b3a8157000c62a40a380060802045c00303e901ee00181ee80df000c0e240638006324202bc0031a15014e001814a809b000c08940458006328a021c003172100e60018d64806b000c63e403380063542016c0031a19009e0018d968047000c6b340218006087a00dc7db0f3e1d7c3d1871d0f364e7c290841714c25774aef964d003302ccb9c401380061502008c419121e12c2002c00301ee0bdc1ed8c0c80070014001821905960a5a002c02d0032004400184ff0dca2edc780830f0596009c00288c101fe3fdc22f98131e59001600c802d0022000c10c86e5176e3c0427f830f0ed6612401980050a5a3fdc4f281e51a9206ea002c019005a004400186e5176e3c04357839b061e0c443ff857b068e604c25a80db07c211ea001c219005a004400c9849004e00841a385c10026134470f80031e02006c0118005005602d40ba853107ca0acca8184250fa61f2c1cd871d10422674c1695fb1d324822011c01902f5001601680110032004c37585dd0b5e16b40018e1f1e020c3c14f84d13092009c01083470b8200ac05a853107ca5ca43e989e50e261c740438005302662b200dc003003200440098e1f00863c02001c02d0022006400986eb0bba16b400d800306de1a341b48017018d000e0088013052a09a414b82430dd600b400c85dd0b5a16bc2689849004e00841a385c106220c3c14f85df04660ddc31e979b26c600d405a83e50f921f4c3b9871d0ea2000cafd80230456447a01ac0190b82226c01a8fe11f5a3f347ef89c11f9d00d62e080230e921d343b9875f006a00e4920905d0cd6401a01ccff10cd63ff201ac5c11f8e25047d8402380320b7a009c027036200b40088013074e0e8425b847500320da4029836f0716006c22884390156063a009c02d00220c3c0138023096e0e6c01a835502fa399400c87ff03a20a14199835d002500d6013802d0022008c01c89cb008a097c12184b70736121c1878311052a4d8c026847100ae072c1bf8207006a01bca35806280df009c01080ed07a1018e0088027003604443c6940b00c63ba45bb96c31b01018e62596c3165100d600c8045005a004414a8039004e008c4e5824304be4d8c02b84b703620c44187839b009a11c4c2480630d9e0f9c243830903f200d421080272f161f8c3ef8797100a0b9ca518065018100d600880270042006c0c58a150c1600d202bc0110032009c01083470b820854067404d805a0064c2487ff090a12bc2ff817d0512077c1cf4045804e00b40088019004600e44e584b707360c44c248df104cd00e6016801106220404013804504a6008c25b839b061e117c01c8213056611ec228804d041612e41cf972903c5) (ReplayFast.packedGroup 6 0x4a4b62402d82521b4c1ed84991b1e00b2066c32f03b9031600080ff01ea14ca047c0ed2d860af4087808e816702640d596c300c102ae05581d08163075c5f1866f049102ae01c8456814f562c0664093a29e0dd4955408383be47e2037c73500c70afc0004045894a55a40774003846a128c291400180060004162823a8007000c01c862102d6000c01c83d6806b00e4310897a8003000c01c862100de087407380630f221cac0228001006a28ac6528b3f0c1610b459a406f806a03fc0228001023e043c07380030072439422585331929018e02286e130c601ba022c003006a02cc01c96c3008901263179734806b000c0738035009200e40bc821d08c601bc0d082e302ee0bac3c8883f2e1a195c0e440498006039c01a821d08c600e45158c94806b000c0378039006a011464686e130c632042568cca806b00d463a803500060874073986708960c0a01ac21d0dae050c073834700de0b4c04b8035000216dc65498630f2a1e343c987c5105e322c73b844d0056012471c85370e2a1e94195862f0b92031201ac21d0006039c03781a1006a619c225814700c5020604b85a10dc20b4c3ca878d0f261f1441783b3310a016429b85930b22554c2b48659102e13043d28633065501be001806f0dde00e418581b50bae09e2037c23b043a000c01c830b01021474b86823b00de000c01c830b0da600041dd82b68103000c11d821d00de000401c94dd19620c14193844b30ce06d2016c02d01be229202ec2d909b6306c40288010b9220fc9c1402da866200ca0281a3010203a4a494003805a08ec04180030002531c053402d80ba00b4162820f1645020e01680a7092a024c16380828127029c24a802d000608ec04984d30359024e053800304760b3c269830a80bb042c163810b014e017424a802d01070b1459f405d83fa0084016805d058a06b202ec003014e1b7c00094332a0e0b14586402d8126029c24b800300ba00b40cc86df0002629ca8385a3100e20bc0588801281617a429c8d4d092e0664c5388070e4218ec041882f0dbe5714400940b286a160c03981b90b4620143ef80ed01a1017605580a7092e06640018001314e200ca02814300ba0c5a055c0a7092e0abc05540d1892e229421082ff024d02ae05380030002531c11d4093812602ac107823b014e06640018001092e629c4068797194208ecafb830a81570b1c07d4093850601945ca402d814e06640018001092e629c403882f100a20fc0168619056d00b600180a703320004049855b0aae157c07d81250cf2125cc538807105e201441f86df11de23cc089802d0c024e0cb3e86ad0c562ebc2e9929f0b0203944aa8b9530f62eb2016c8f311de1ba405580a7000604c45d8802d01a1049605380030332000409280930abe2ee40018621028604fa092c6210006050c09f830a81f703ec11d40ab814e06640018001036a02ac04940fba92e029a055c55f1755000e0538003047603ec16782bb0166472405540fb808a029c00194990475000e05382af058e0b1400140ef8706539c09884a507de04ec2d28e7e814f2ecc03282fa8003000410e405d86ca524a000c0fb01de029c17e800100720c2cb86812d00ba127c423832681f703bc0da40a781de06d4077800100720c2c053844b060a157407d894b047606740d740fb824a03fc29940a781de000401c830b30ce508c0d696c30475000607782fb027204bc053805d091200041848311061e0504185865d2e1a03ec17e862f07d2064420f86830fc2172c42183fe81f703ec09c812f065e1544aa184d507ce107c3ee801c82830bec16781410256522a000c12f01de06940008d6d0615000600080ef05f6029c02e848901f604e4b86812d003a1cbc17e880506020cbc3ef96c12b2100060e08371034a050c07780a700ba0bec097831d06361b646b6862106161974b8681e30b9617142c9859103ce3c5c815873d29f200020f3c41309161fbc400801c83c7197424492e70d06104c429878b091507061d0812e834b03bc17d80a700ba04bc36c8141147e20043f780c302560bec24480fb0272216423382fd07ce0cbcac8974d0601029e07780fb025e0e0c1d0813901f604bc1c180a706620bec1848311061e04f4478838108de23840a0848707ce0c2c51f970d100a1f7c20f40ef834a019407741b183221fcca5b883f036106960f18039034a32040e08c770476211c5a686c7025a06ac2518c78834b07a40d281e71d1a078c01c8a2b166a32542548c8e83d3079c74681e30476252c07f803903d2326c59b80ed0a6507a601c83b90a665c34076812d1669079e0f1803907a6323463a8c8303ce121c256849f166636fc64241e783c60f4c6418847145608ea0f1c03907a6078c6348c8d18ea3b0c225823b30ce5b0c59941e380720f642318c67000e3a3463581e30476252c07f869b0a65078e1ec8039000e069459884932e3a0fda0e0c21d034a1b841e983d9007232046338c750356118cafb8c770f221e3c41f88370c5e1184b8681b18b96192a0d2c3d3007208740d281c130ce06c422585cb2fa6087464a970d30b9070663a8463044d06c6c33844b043a1b84a6e878f106e28ac01c8c9519063a34b8694b7191d069610e86e105a60f6401c8c67034a001ca6e8e8d0f1a1e3c63588370cba06c42e385cb0982191ca5b41b1843a)))) (q (q (ReplayFast.packedGroup 6 0x2a4080402b81fe00ac18493b728ca34e427c80cb0192115c0d482c5031e00840548cb5052e604c0eb801480575274013c3a7080d008ebd68edc8023004401c8023037601ac0aa818b057e00b401381a7033a0e5a013c023068e02dc0dd8155057e00840fe802d04860f640239229001a50ac8bf40238002004401c81bb00d605540c58023005a019cbe481a6804701ac1a380110072211c2038621095a25ea00fc20f1749004600f8011013e0d1c10781bb00d6046c03381c305d2168c217401f868e03c4035811a802301ac0c5400f8006003c1b48321041e00b422580390022007c011896d004d008e01c844b003e0da4190834d005a05e417587910f1e20fc41b8065137225b44f78b18803f0da41908039005a05e400f802b004625b40194023805a00e40bc81a105d61e4441f802312da182c32b8bf2805700b40ce818c8023003c01c820f005a112c008804903aa007e25683a6802301940c5400f841e00b4225803903fa0c241ae958b0022003c0e8939d052e4d8c121801f002e052c024802b07a65b0c021402bad862dea00bc017069a00b40a28883005618bc013402b802e00b42af83d306325b0c0a64017805a062c07b869107a6005a00fc34d005a05ec3c9882f0f2a1f14169800b031603dc4dc8691089a16847948557038a143c00b8a3d10722744893401794560bda007c0390896000c107835d2b16004418481fd001e00ac00b801e80570d34016817b0f2220fc0bc804b031626e4305802a8097386405a8027145601260ae808f00a5009e051808f0159003e1078011069a00e4016844b00060d74ac5800f02f61e4441f830902f207f430086211c3a090c00f845f00563864c0980b50412036426e802713920524056804902b900ae0c580f70d22563c1e982f6803f00b4006800b01ee1a442d0805103890046225820f06ba562c0078039035212b407383a3041e050c18481fd1e1a0b240008621026e00441cc857d0a1610045aa802b1df2005c906920b0d02009a00bc0152b75003e01c823100ae3c341648b4d136e132a001c20f06c2562c06780db06c603542aa844b0072012c00780570006100400b801f040e04540ad401fab163c344f98245022d005e7868334801f00e41c88395001e005c00f945900d2128402b86b329a501a601c84a300ad012e016844b00720e841d3868d093e12b40ec834d1cc609541fa80790096023cbe1860b0139015e01681ab01665b0c03289b8808b03dc0169683086e39dc601403ba75e0f0a016c05700fa01ec01d802d0dbe067cb748805100e20fc41780c30abe0934329403b80f600b405283db015e157c01d8a0102ce0b3c03f819f1edd00ee01680a507b602bc2af814f00ae054c034800109923dbc03f804500761224b4384d70d4e18bc3188801059a03f40b687ef02ce0cbcac883e706f1029602b807d814a030202bc05700d300b4034806504d501a6016806900f90346a159212812f16849c5405780ae01ee052807a80af026402b8e8d08c603440168097018702bc052c0650059025e03280fd01be00ea02bc02d00ca015c22580d10da6026413680fd015e1684317860b021e05a4519803b01ce059a02bc02d00ae01941364057814a025c04c986701a200b42d083d302ce03f424d80c300ae00ec32e812b053a0d343fb80ed2909030e24d80fd0da6157c317860b0c961cb442182a50f1653040f2803a814b00b40058309012e0d9c04c802d00160c241e194070a12005c052847d0d19025e04c986701a200b407480571a0202bc67a8b530cba0f4c04b84930016030c41840e9813200b406886d301de03a424f80fb29de047419b811307160e2429583a681d300ec0748cee8227127c33e839d0d660c4425940fb8132619c06886d3005a03ec074816d02ce5dc406840fb82262d22077c09930ce03440778b4901f6044ebb88ca681f703bc068809930ce2d24249812b27820f9c07d94b481df1684068802d01321b4c07480ef01f71fbc425834881df0264c33816701a21974016855f0da65c3c1f393c105ae05b2074c55f07a6002c24e80c38612030a068c02d0072034206fc60b02590346032807e805b00b45ec80d101be2f5c5e880e7894600e42eb83a7046a1acc164854d1991037e0168bd901a200e45ef8559031603dc04c98670896182c0968bd481a32c445e8802d17b215640778bd50896037c5eb80e701d22f4c07b80d100722f7c32e82a9012e20c41e181fd0316182c99a93370b2626ac0ba93330aae03ec3158839244903ee0168bd901ee062c01c8bdf0c16039c06f8bd701d22f4c2d082a9032a1b64095865d1bd20004068872d05662f0a077c0f701be2f5c0168bd901ce03a45e985a100722f7c0b4818a81d315640168bd9078600e45ef865d01a2062c0ee8463275e0c845ea837107d2058a073c18b005a2f6401c8bdf0c16037c5eb855901ee1b6415483d317a6118c5ea862f0362530206fc02d17b2127ca7b802d17b2127c07b82a91d1a2f4c1e980d1002a03b487340d1805a2f6401c8bdf01a2126c58840d1855200b45ec85590132066c07b818b0db2619c2258bd52e620b24000402d805a0ae415982bb16220004ba88bde805b03dc15488fb11fe2f0c06882cb05922f7c0168b1081a32f0c07b82a90316000406882cf17be197c30694a881a300045e1818b1622) (q (ReplayFast.packedGroup 6 0x6c71340098012009412b800901aa096c2f9969f000200943008023047e00a417882f3054e09f413f818f188604d2014ce19006200840fe845f03e24a9c904858301ea3be2011c02900465f72014c00901aa399c0024023801203544d6400980120bb44ad4009804600241a38f9b28f2024c0f8845f0496407477980288047008c0008527007a00ce3a4939f0055008e1ba92728013002422f80930496028480e802308f500a602d920c80473bcc22f802303e24834035805a80475f740118359171215c4954400988f6002400080310a4e00f43a4874f273e1e84015845f083a0c34014806c8057402c93881df23f9002600496030012149c0c0802b0d62402a015d0291d664852004c0090062149c0e3874f0f4200ac0148f330ae200d2014c527083a0d5c2b880291b16248a004c009006600c429381c70e9e1c6c0008221030204cc01c884705660b240c381590356065c175878d0f0200dc8054009844200ec00490c88077000401980310a4e071c3a7871b0e924e7c110818106a204cc01c848705660afc164818702b206ac0cb82eb0f1a1e0401b8ff5203e5f8c49185652882408201bc0b5285a0184150809a806700cc1d3400980620022019c0310a4e071c3a787a100660e846a180358052362c4894033806208840c0811b093e5ec40199809001307e47db8009212100ce97390c9082a4b52015c9ad2c0649bc4d680bd0302172c938401f84961b2200ed2e301a2409a002c01f000a00d400e8053058a014200fc005006a00741628b1a800b00d402380051842069c07b83db124a24a400e80e5003d001601a8005008e050c29e81c301ee1b4c1a0801d28f603b44019405292600ca002c035003a03dc01583db041e009c0258095028600d407b802b07b60d0400e82d90b462254399940b098e0814086810f03962ef40028c3f018900ae01a802b003a011c01d8043004e011402b891d068203dc1578bc9130a02542d182d90da6016402e876f0f0e214c01b820510c207da02ec73902e2047ca494057806a0074025c129055e2f22022c143119d010e107801c80770d1c07b806f00a65424403882f0e422004a0586d30b46078431d8095286a571410285190a7257743b08755272a58042b4863100b900d600e803b058a00d201dc2bf003900ae00e802b00222c4c15f82ed009500ce15782a280570b1400ec033005600cc023801d00760114160403b805a069cb6182aa806700ec00e80570066128c07b802d0316010c02294dd0f1e20dc1a48bf480af015c00e94270075015e07b801d005a062c01d8043008a050c007844b004e2434484807717e50116c33800f0041010e01d801d0352062c01680f729ba1e4c417878f106e1e543e287230f221cac3c68067033a1b84169804712062fbc02184ad05722f14022817d01622f8c2d08a3d1cee025c383807500be048431786b70212048a022cbef031603dc746834917cd010e0338be08077062c01680f729ba1e543e28791107e019c00e804700762c84589860b14560e3c58c8b0f08c65bbc74d8b16807700b4b618033805a03dca6e87950f8a019c00e8047000e26e422584630666302474d96ee803b011c0198a15005a067407b803b0846007201dc02d01ee233c650401d803a069a019c02d008e03dc019803b07b652640d3403b8066034c0238c2101ee00b40ce94d50f1e20dc3ca878b0f221cac02b81d301ee0dc41c18c150cba510c247846b08ca0594a93403381ee00b40ce94d50f221fa40a18057008e5a0c21b899300ce2564019803b019a07741c18c0d064210ac60a4033886e03dc016805f00ce5a0c48c891d033a53543c9882f0f2a1f1416980451806010c2db8ca9012e168471c8593010214dc019404381ee010c0e14057805a011c06b8bf718c6531a023c2cb058e0a5c0008039059e015c0238b1a80af0004163802d059e03dc02b80eb09a60aaa02bc2cf101d014e107802680a303dc15588b9116a0734072403381221c52013c033004d012e000804781d600fe23d800d08bd00ce03281bd004201ac0238033009609cc01c803f00ca08b41f682931d86037c0df404b80a2067c025804680a30b1c010404d857e0082025c55f00ca3dbc1404049a0ea07ac843404780ca013201fc065050100ce013806504e9009e0108b9b004e2e840c58039174a03dc01983ed1d862e7c06f8b9c806700445cc402780420ba407b83db03461b7c1628b0b092e13644019405057e000404482af172d006605b837b05da0064010852f018e26641064019852e008410381850a5e094c05d95a70b51002629493c90e9a1d7c3a7871b0e924e7c00488992bba577c4278018802b157c202400da93a03fc0138033074e003409982c501320384b418102801b0d1c0198027074e050c00a8663007e0cbc218810101c6060400683bd07e201d4989840b262100fe01380dd059e0b1404c8159145e043c27d817f2d05009e013800f108e0082013c02700670054112835d276e13e4a4e803301fe34e41d181a9271e1432019d49d002a0d749db84f9044a00fc1d1938f056218d2015c0110491005607f801502e6083c14b4015805603fca4e815702e6003c019830906c600fc00a86352b16081c0c9403382e6003c162802d074e00ca021ca3d180500ce0ce82e50f221cac0b980dd1dee13ec083968302a2) (ReplayFast.packedGroup 5 0x240148000801759740104009802e001400982ed0042002400e80b706c2000c1a3958b020251e4005401d802e000412f80090032001413080548013005c002800905da00840fe801d00370044a3c400985da008400281fd002e000412f936304c20a349e48749273e00ac16482cb00260024112830905da008410482070b52010c005958b02bd002600280170002097c13085a904d20c24005800126c60a349e48749273e1d3c38d8773003607c4004803d008d006e02281ce802f4e741bb82ed004207f400f400d8002003401b4013804600bc0098017068e001400d824328f2399c06a852700664f2200dc013000a07c40118017068e0024000803701ba003400d802503fa0dbc06a818301e6392c01d8eed017d00960f88001006e00340b980f921662a9200dc23f048e006a011c019002600140f8802304860afc0858024804700640008037004600c2009c017068e4e44121947905da097c13082c900264d8c6f681fd0072149c9e48749273e00142d4801d03d601240ed80550412081c067800f06c20e8423f837e80933e948e695631fcd00e600b939104be4d8c00982cb059209841a3824328f2006414693c90e9e1c6c01c8207041200142d482690086002c02481cf03e202d4afd923680934d8c12193c90e921dcc9cf8019001201140ef81f1008f47e491c866b212d01169b182431ff225042e5804520b619ac7e240458012172c041900480870d74007818905ea09da01cd39104be4d8c121826100320a349e48749273e004c0fe8005005744ac8f595631c1d007e004801f1a6605840fc8247060e3eca00bc0390486005c15f802103fa0014012801901aa00bc29393c90e921d3c9cf87a1005600441864039802e00e4002403d80ca3e7201dc009241a091c8f84039800207c401b800d016e27aa00bc0b7002607f49c88243002e00440214017a7220b2c164803d272200e41648013000a562c165830905da002c05385a929de005a01cc03905920b2c01d4043a8f20074002403d800a0044009804f05da00f4c4f845a807b02e42de833b065a0dc403282e080770bb4016800500d6001cb6184e080730034055800100123cdc0f88004806f00240d980d519f900d68fe956324e100c60048944804759d43104009804617cc01895230011008e0048035006200043fe81050032008c12580710009008e00c8023000900d60188001001205bc00c809308be56ec125901d0f524aa2018c00904a6090c00c8029857e00840fe8005004b38640f892a72856482200ec1f10039008e0f880488013008c176800904b20a5a011c00904b2003423d401b805e0014a0f860f304a))) (q (ReplayFast.packedGroup 3 0x4482006c00903e5001e00080068017002401081fd229e44847e8913f2ac61bd44204007801245348a791211fa21de48a2851910a900061768fcb05da001400082cb0592002c03584e1000e5b0c016400b80020b2c0068021001e0624164825f04a608540048295005a04443c8875d0042072c103800b06fe0d2c0db81f3002604f41a983130081004e032826328d60c7c2af808a801b0014000825f009a07f49b1800d0026005c03995630eca1c6c0328086802f0024894401380124642006cfd900130014004801303e2090c006847a8027004c00c80d5005e149c9e48749273e000402681fd0036002401a900a8027) (q (ReplayFast.packedGroup 2 0x4c06a83c5001500260038003003215541a3845f00260074007805b002d000e1768f0d1e2a3c34016800706ee00642aa810b0012000cbc581190f221d74002808d00190026003837700320022001c003004d007e121803e80130024042401d801244fa00dc0092299005e0048fd0802700248a7400f8012) (ReplayFast.packedGroup 1 0x10006004405e80b7000a005400d4003800e002c00180dd003d001e003805305b20022005c063000f001c0018019068e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37983 : (runProg 6 (evenMask 217) (s37983,get4 s37983 0) p37983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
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
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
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
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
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
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h28 h38 h42 h44 h76 h84 h86 h88 h94 h104 h106 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37983 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R Z6961 u70 70),(R u1 Z4 1)⟩,⟨(R Z1151 u24 24),(R Z4618 u38 38),(R (R (R Z7427 u28 28) u85 85) u104 104),(R Z1151 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5287 u84 84),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2965,(R Z6104 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z249,Z3990,(R Z7061 u104 104),Z249⟩,⟨Z1388,Z4803,(R (R Z7662 u28 28) u44 44),Z1388⟩,⟨Z2344,(R Z5558 u38 38),Z2344,Z2344⟩,⟨Z3194,Z6242,Z3194,Z3194⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4212 u84 84),Z7167,(R (R Z509 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4898,(R Z7787 u44 44),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2529 113),(R Z5745 u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,Z6546,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z749 79),Z4458,(R (R (R Z7276 u82 82) u104 104) u118 118),(R u79 Z749 79)⟩,⟨Z1897,Z5179,Z1897,Z1897⟩,⟨(R u49 Z2706 49),Z5834,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R Z6667 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3811,(R Z6993 u70 70),(R u65 Z29 65)⟩,⟨Z1235,Z4680,(R Z7465 u85 85),Z1235⟩,⟨(R (R u42 Z2158 42) u44 44),(R Z5309 u84 84),(R (R u42 Z2158 42) u44 44),(R (R u42 Z2158 42) u44 44)⟩,⟨(R (R Z3014 u106 106) u124 124),Z6148,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4020,Z7098,(R u79 Z335 79)⟩,⟨(R Z1469 u30 30),Z4822,(R Z7682 u28 28),(R Z1469 u30 30)⟩,⟨Z2377,(R Z5584 u124 124),Z2377,Z2377⟩,⟨(R u63 Z3233 63),(R Z6286 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u12 (R u4 Z576 4) 12),(R Z4242 u84 84),(R (R (R Z7190 u28 28) u82 82) u85 85),(R u12 (R u4 Z576 4) 12)⟩,⟨Z1765,(R Z5072 u84 84),(R Z7809 u44 44),Z1765⟩,⟨(R u49 Z2546 49),Z5764,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,Z6571,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z766 15),Z4500,(R Z7294 u85 85),(R u15 Z766 15)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5218 u84 84),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z2814 63),Z5867,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3639,(R Z6696 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u82 82),Z3861,(R (R Z7018 u70 70) u104 104),(R (R (R Z87 u68 68) u70 70) u82 82)⟩,⟨Z1287,(R Z4716 u124 124),(R (R Z7573 u28 28) u44 44),Z1287⟩,⟨Z2236,(R Z5480 u38 38),Z2236,Z2236⟩,⟨(R u127 Z3062 127),(R Z6182 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4134,(R Z7130 u104 104),(R u1 Z414 1)⟩,⟨(R u94 Z1538 94),Z4855,Z7744,(R u94 Z1538 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5668,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),(R Z6339 u85 85),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z669,Z4354,(R (R Z7229 u28 28) u82 82),Z669⟩,⟨Z1814,Z5127,(R Z7831 u104 104),Z1814⟩,⟨(R u113 Z2621 113),(R Z5788 u124 124),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3463,Z6608,Z3463,Z3463⟩⟩,⟨⟨(R Z885 u22 22),(R Z4546 u124 124),(R Z7340 u28 28),(R Z885 u22 22)⟩,⟨(R Z2025 u104 104),(R Z5246 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2859,(R Z6030 u70 70),Z2859,Z2859⟩,⟨Z3683,(R (R Z6896 u44 44) u70 70),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),Z3886,(R (R Z7038 u82 82) u85 85),(R u12 (R u4 Z155 4) 12)⟩,⟨(R u94 Z1327 94),Z4764,Z7631,(R u94 Z1327 94)⟩,⟨Z2312,Z5539,Z2312,Z2312⟩,⟨(R u63 Z3136 63),(R Z6210 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u12 Z462 12),Z4176,Z7151,(R u12 Z462 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4873 u38 38),Z7765,(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2496,(R Z5719 u38 38),Z2496,Z2496⟩,⟨(R u63 Z3273 63),(R (R Z6466 u28 28) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4406,(R (R Z7255 u82 82) u118 118),(R u15 Z727 15)⟩,⟨Z1852,(R Z5155 u124 124),Z1852,Z1852⟩,⟨Z2666,(R (R Z5812 u38 38) u124 124),Z2666,Z2666⟩,⟨Z3519,(R Z6639 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R Z964 u84 84),(R Z4584 u124 124),Z7387,(R Z964 u84 84)⟩,⟨(R Z2053 u38 38),(R (R Z5268 u38 38) u84 84),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u49 Z2914 49),(R (R Z6074 u70 70) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3713,(R (R Z6916 u70 70) u82 82),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R Z6970 u70 70),(R u1 Z12 1)⟩,⟨(R u88 Z1162 88),Z4630,(R (R Z7431 u28 28) u85 85),(R u88 Z1162 88)⟩,⟨Z2135,(R Z5291 u84 84),Z2135,Z2135⟩,⟨Z2972,Z6120,Z2972,Z2972⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3995,(R Z7066 u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨Z1393,Z4809,(R (R (R Z7668 u28 28) u44 44) u104 104),Z1393⟩,⟨(R u42 Z2349 42),Z5563,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R Z3201 u30 30),Z6255,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z4217 u38 38) u84 84),Z7171,(R u15 (R u12 Z513 12) 15)⟩,⟨Z1712,(R Z4903 u124 124),(R Z7792 u118 118),Z1712⟩,⟨(R u113 Z2533 113),Z5749,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3328,(R Z6552 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z753 79),Z4468,(R Z7280 u82 82),(R u79 Z753 79)⟩,⟨Z1905,(R Z5185 u124 124),Z1905,Z1905⟩,⟨(R u49 Z2719 49),Z5853,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3596,Z6672,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3817,(R (R Z6999 u70 70) u118 118),Z35⟩,⟨Z1248,Z4692,(R (R Z7471 u85 85) u104 104),Z1248⟩,⟨(R Z2210 u44 44),(R Z5429 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3018,Z6155,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z346 79),Z4032,(R Z7105 u118 118),(R u79 Z346 79)⟩,⟨(R u94 Z1480 94),Z4827,(R Z7686 u28 28),(R u94 Z1480 94)⟩,⟨Z2384,(R Z5608 u38 38),Z2384,Z2384⟩,⟨(R u63 Z3238 63),Z6291,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4251 u84 84),(R (R (R Z7197 u44 44) u82 82) u85 85),(R u15 Z621 15)⟩,⟨Z1788,Z5098,(R Z7815 u118 118),Z1788⟩,⟨(R u49 Z2550 49),Z5774,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3433,Z6580,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z788 79),Z4510,(R (R Z7300 u85 85) u104 104),(R u79 Z788 79)⟩,⟨Z1977,(R Z5225 u84 84),Z1977,Z1977⟩,⟨(R u63 Z2824 63),(R Z5872 u124 124),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3645,Z6707,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3868,(R Z7023 u70 70),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1298,(R Z4724 u124 124),(R Z7577 u28 28),Z1298⟩,⟨Z2241,Z5503,Z2241,Z2241⟩,⟨Z3082,(R Z6194 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z434 65),Z4142,(R Z7135 u118 118),(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z4859 u38 38),(R Z7750 u104 104),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5678 u38 38) u124 124),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),Z6416,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z689,(R Z4362 u124 124),(R (R (R Z7233 u28 28) u44 44) u82 82),Z689⟩,⟨Z1819,Z5140,Z7839,Z1819⟩,⟨(R u113 Z2632 113),(R (R Z5794 u38 38) u124 124),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3488,Z6619,Z3488,Z3488⟩⟩,⟨⟨(R Z889 u22 22),(R Z4554 u38 38),Z7356,(R Z889 u22 22)⟩,⟨Z2035,(R Z5254 u84 84),Z2035,Z2035⟩,⟨Z2870,(R (R Z6035 u70 70) u82 82),Z2870,Z2870⟩,⟨Z3689,(R Z6900 u70 70),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3935,(R Z7044 u82 82),(R u4 Z160 4)⟩,⟨Z1341,(R Z4770 u84 84),(R Z7646 u28 28),Z1341⟩,⟨Z2318,Z5543,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R (R Z6215 u44 44) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u12 Z470 12),Z4186,(R Z7155 u104 104),(R u12 Z470 12)⟩,⟨(R (R Z1629 u28 28) u30 30),Z4878,Z7770,(R (R Z1629 u28 28) u30 30)⟩,⟨Z2503,(R (R Z5723 u38 38) u124 124),Z2503,Z2503⟩,⟨(R u127 Z3294 127),(R (R Z6476 u28 28) u44 44),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4418,(R Z7261 u82 82),(R u15 Z733 15)⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5160 u38 38),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2671,(R (R Z5816 u38 38) u124 124),Z2671,Z2671⟩,⟨Z3536,(R (R Z6646 u104 104) u118 118),Z3536,Z3536⟩⟩,⟨⟨Z969,(R Z4590 u38 38),Z7394,Z969⟩,⟨(R u42 Z2084 42),(R Z5273 u84 84),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u49 Z2927 49),(R (R Z6082 u44 44) u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3719,(R (R Z6925 u70 70) u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R (R (R Z6975 u28 28) u70 70) u104 104),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4637,(R (R Z7446 u85 85) u104 104),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u42 Z2144 42),(R (R Z5301 u84 84) u124 124),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u42 Z2981 42),Z6132,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u15 Z302 15),Z4004,(R Z7072 u85 85),(R u15 Z302 15)⟩,⟨(R (R Z1443 u76 76) u124 124),Z4813,(R (R Z7672 u28 28) u104 104),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u42 Z2355 42),Z5574,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u94 Z3210 94),(R Z6266 u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4222 u84 84),(R (R Z7176 u28 28) u82 82),(R u15 Z525 15)⟩,⟨Z1751,(R Z5062 u84 84),(R Z7797 u104 104),Z1751⟩,⟨(R u113 Z2538 113),(R Z5753 u38 38),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,(R Z6562 u118 118),Z3357,Z3357⟩⟩,⟨⟨Z758,(R Z4478 u38 38),(R (R (R Z7285 u44 44) u82 82) u118 118),Z758⟩,⟨Z1918,(R Z5190 u124 124),Z1918,Z1918⟩,⟨Z2755,Z5857,Z2755,Z2755⟩,⟨Z3616,(R Z6680 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R (R Z7007 u70 70) u118 118),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1264,Z4700,(R (R Z7480 u44 44) u85 85),Z1264⟩,⟨Z2217,(R Z5462 u124 124),Z2217,Z2217⟩,⟨(R u63 Z3025 63),(R Z6163 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z357,Z4046,(R Z7112 u28 28),Z357⟩,⟨(R u94 Z1530 94),(R Z4840 u38 38),(R Z7736 u44 44),(R u94 Z1530 94)⟩,⟨Z2394,Z5628,Z2394,Z2394⟩,⟨(R u63 Z3247 63),(R Z6310 u85 85),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4322,(R Z7217 u82 82),(R u15 Z634 15)⟩,⟨Z1797,Z5105,(R Z7822 u104 104),Z1797⟩,⟨(R u113 Z2575 113),Z5780,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3445,Z6588,Z3445,Z3445⟩⟩,⟨⟨(R Z810 u76 76),(R Z4518 u38 38),(R Z7325 u104 104),(R Z810 u76 76)⟩,⟨Z2001,(R Z5230 u84 84),Z2001,Z2001⟩,⟨(R u127 Z2840 127),(R Z5907 u28 28),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3661,(R (R Z6886 u70 70) u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R (R Z7028 u44 44) u70 70),(R u65 Z128 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4732 u124 124),Z7604,(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5521,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6199 u82 82),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4156 u38 38),(R Z7140 u44 44),(R u65 Z446 65)⟩,⟨(R u94 Z1549 94),Z4864,(R Z7754 u44 44),(R u94 Z1549 94)⟩,⟨Z2454,(R Z5708 u38 38),Z2454,Z2454⟩,⟨(R u63 Z3265 63),Z6436,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4376,(R (R Z7237 u28 28) u82 82),(R u94 Z703 94)⟩,⟨(R u4 Z1825 4),Z5145,(R (R Z7844 u44 44) u118 118),(R u4 Z1825 4)⟩,⟨(R u113 Z2636 113),(R Z5804 u38 38),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,Z6627,Z3496,Z3496⟩⟩,⟨⟨Z926,Z4568,(R Z7363 u104 104),Z926⟩,⟨Z2039,(R (R Z5259 u38 38) u84 84),Z2039,Z2039⟩,⟨(R Z2882 u24 24),(R Z6051 u70 70),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3694,(R (R (R Z6905 u28 28) u70 70) u82 82),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3954,(R (R Z7048 u44 44) u82 82),(R u1 Z199 1)⟩,⟨(R Z1366 u28 28),(R (R Z4775 u38 38) u84 84),(R (R Z7650 u28 28) u118 118),(R Z1366 u28 28)⟩,⟨Z2328,(R Z5549 u124 124),Z2328,Z2328⟩,⟨(R u127 Z3162 127),(R Z6220 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R Z4198 u84 84),Z7159,(R u42 (R u12 Z475 12) 42)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z4882,(R (R Z7777 u44 44) u104 104),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2510 49),Z5728,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3316 u124 124),(R (R Z6488 u28 28) u118 118),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u15 Z741 15),Z4426,(R (R Z7267 u44 44) u82 82),(R u15 Z741 15)⟩,⟨Z1871,(R Z5164 u38 38),Z1871,Z1871⟩,⟨(R Z2694 u124 124),(R Z5826 u124 124),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3543,(R Z6650 u104 104),Z3543,Z3543⟩⟩,⟨⟨(R u4 Z986 4),(R Z4602 u38 38),(R (R Z7411 u28 28) u85 85),(R u4 Z986 4)⟩,⟨Z2095,(R (R Z5277 u38 38) u84 84),Z2095,Z2095⟩,⟨(R u113 Z2946 113),(R Z6087 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3735,(R (R Z6933 u70 70) u85 85),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R (R Z6979 u28 28) u70 70),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4646,(R Z7453 u85 85),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u42 Z2154 42),(R (R Z5305 u84 84) u124 124),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z2998,(R Z6142 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z320 15),Z4012,(R (R Z7080 u85 85) u118 118),(R u15 Z320 15)⟩,⟨Z1447,(R Z4817 u38 38),(R (R Z7678 u28 28) u44 44),Z1447⟩,⟨Z2364,(R Z5579 u124 124),Z2364,Z2364⟩,⟨(R u94 Z3219 94),Z6278,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4237 u84 84),(R Z7184 u82 82),(R u79 Z555 79)⟩,⟨(R Z1760 u106 106),(R Z5067 u84 84),(R Z7802 u104 104),(R Z1760 u106 106)⟩,⟨(R u49 Z2542 49),(R Z5758 u38 38),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,Z6566,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z762 15),Z4492,(R Z7289 u82 82),(R u15 Z762 15)⟩,⟨Z1923,(R Z5212 u84 84),Z1923,Z1923⟩,⟨(R (R Z2777 u22 22) u38 38),Z5863,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3620,(R Z6687 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R Z7013 u70 70),(R u1 Z43 1)⟩,⟨Z1282,Z4708,(R Z7487 u85 85),Z1282⟩,⟨Z2224,Z5470,Z2224,Z2224⟩,⟨(R u63 Z3037 63),(R Z6170 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4123 u84 84),(R (R Z7116 u28 28) u118 118),(R Z377 u24 24)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z4850 u38 38),Z7740,(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2398,Z5659,Z2398,Z2398⟩,⟨(R u127 Z3251 127),(R (R Z6330 u44 44) u85 85),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4346,(R Z7224 u82 82),(R u79 Z648 79)⟩,⟨Z1808,Z5111,(R Z7827 u104 104),Z1808⟩,⟨(R u49 Z2598 49),(R Z5784 u124 124),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,Z6599,Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4534,(R (R Z7336 u28 28) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,(R Z5234 u84 84),Z2016,Z2016⟩,⟨(R u127 Z2849 127),Z5938,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3668,(R Z6892 u70 70),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z146 4) 12),Z3881,(R (R Z7034 u70 70) u118 118),(R u12 (R u4 Z146 4) 12)⟩,⟨(R u94 Z1320 94),Z4758,(R Z7615 u104 104),(R u94 Z1320 94)⟩,⟨Z2295,Z5532,Z2295,Z2295⟩,⟨(R u63 Z3125 63),(R (R Z6205 u82 82) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4168,(R Z7145 u104 104),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4868 u38 38),(R Z7759 u44 44),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2478,Z5714,Z2478,Z2478⟩,⟨(R u63 Z3269 63),Z6448,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z710,(R Z4386 u38 38),(R Z7251 u82 82),Z710⟩,⟨(R u4 Z1834 4),Z5149,(R (R Z7848 u44 44) u118 118),(R u4 Z1834 4)⟩,⟨Z2653,(R Z5808 u38 38),Z2653,Z2653⟩,⟨Z3505,(R Z6632 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z941,Z4576,(R Z7379 u104 104),Z941⟩,⟨Z2049,(R Z5264 u84 84),Z2049,Z2049⟩,⟨(R u88 Z2892 88),(R Z6067 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3703,(R (R (R Z6912 u44 44) u70 70) u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3978,(R Z7052 u82 82),(R u1 Z213 1)⟩,⟨Z1376,(R Z4781 u84 84),(R Z7657 u28 28),Z1376⟩,⟨Z2339,(R Z5554 u38 38),Z2339,Z2339⟩,⟨Z3177,(R Z6230 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z502,(R Z4206 u84 84),(R Z7163 u44 44),Z502⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4893,(R Z7781 u104 104),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),Z5738,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3320,Z6539,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),Z4440,(R (R Z7272 u82 82) u104 104),(R u79 Z745 79)⟩,⟨(R Z1892 u38 38),Z5169,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z5830 u124 124),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3561,(R Z6656 u44 44),Z3561,Z3561⟩⟩,⟨⟨(R Z1046 u22 22),(R Z4610 u38 38),(R Z7420 u85 85),(R Z1046 u22 22)⟩,⟨Z2121,(R (R Z5282 u38 38) u84 84),Z2121,Z2121⟩,⟨(R u113 Z2955 113),(R (R Z6095 u70 70) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3742,(R (R (R Z6941 u44 44) u70 70) u85 85),Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R (R Z6964 u70 70) u104 104),(R u1 Z5 1)⟩,⟨(R Z1153 u24 24),(R Z4620 u38 38),(R (R Z7428 u28 28) u85 85),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),(R Z5288 u84 84),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2966,Z6106,Z2966,Z2966⟩⟩,⟨⟨Z258,Z3992,Z7062,Z258⟩,⟨Z1389,(R Z4804 u38 38),(R Z7664 u28 28),Z1389⟩,⟨Z2345,Z5560,Z2345,Z2345⟩,⟨Z3198,Z6244,Z3198,Z3198⟩⟩,⟨⟨(R Z510 u106 106),(R Z4213 u84 84),(R Z7168 u118 118),(R Z510 u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4899 u124 124),(R Z7788 u44 44),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2530 113),Z5746,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,Z6547,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),Z4460,(R (R Z7277 u82 82) u104 104),(R u79 Z750 79)⟩,⟨Z1899,Z5180,Z1899,Z1899⟩,⟨(R u49 Z2707 49),(R Z5835 u124 124),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,(R Z6668 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3813,(R (R Z6994 u70 70) u104 104),(R u65 Z31 65)⟩,⟨Z1236,Z4684,(R Z7467 u85 85),Z1236⟩,⟨(R (R u42 Z2159 42) u44 44),(R (R Z5310 u84 84) u124 124),(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6150 u44 44),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4026,(R Z7100 u104 104),(R u79 Z341 79)⟩,⟨(R Z1470 u30 30),Z4823,(R (R Z7683 u28 28) u118 118),(R Z1470 u30 30)⟩,⟨Z2378,Z5585,Z2378,Z2378⟩,⟨(R u63 Z3234 63),(R Z6287 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R (R Z4246 u84 84) u124 124),(R (R Z7192 u82 82) u85 85),(R (R (R u12 Z588 12) u28 28) u44 44)⟩,⟨Z1782,Z5088,(R (R Z7810 u44 44) u118 118),Z1782⟩,⟨(R u49 Z2547 49),Z5765,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,Z6572,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z767 15),Z4502,(R (R Z7295 u28 28) u85 85),(R u15 Z767 15)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R Z5220 u84 84) u124 124),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z2815 63),(R Z5868 u124 124),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3641,Z6699,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3863,(R (R Z7019 u70 70) u104 104),Z88⟩,⟨Z1288,Z4718,(R Z7574 u28 28),Z1288⟩,⟨Z2237,Z5484,Z2237,Z2237⟩,⟨(R u127 Z3063 127),(R Z6184 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4136,Z7131,(R u1 Z415 1)⟩,⟨(R u94 Z1539 94),Z4856,Z7747,(R u94 Z1539 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5669,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),(R Z6347 u85 85),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,Z4356,(R (R Z7230 u28 28) u82 82),Z671⟩,⟨Z1815,Z5135,(R (R Z7832 u104 104) u118 118),Z1815⟩,⟨(R u113 Z2622 113),(R Z5791 u38 38),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3464,(R Z6611 u44 44),Z3464,Z3464⟩⟩,⟨⟨(R Z886 u22 22),(R Z4547 u124 124),(R (R Z7341 u28 28) u118 118),(R Z886 u22 22)⟩,⟨(R Z2027 u104 104),(R Z5247 u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2860,(R Z6031 u70 70),Z2860,Z2860⟩,⟨Z3684,(R Z6897 u70 70),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),Z3895,(R Z7040 u82 82),(R u12 (R u4 Z156 4) 12)⟩,⟨Z1330,(R Z4766 u124 124),(R Z7632 u118 118),Z1330⟩,⟨Z2314,(R Z5540 u124 124),Z2314,Z2314⟩,⟨(R u63 Z3137 63),(R Z6211 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z4178,(R Z7152 u104 104),(R u42 (R u12 Z463 12) 42)⟩,⟨Z1606,(R (R Z4874 u38 38) u124 124),(R Z7766 u118 118),Z1606⟩,⟨Z2499,(R Z5720 u38 38),Z2499,Z2499⟩,⟨(R u63 Z3274 63),(R (R Z6467 u28 28) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4409,(R Z7256 u82 82),(R u15 Z730 15)⟩,⟨Z1858,Z5156,Z1858,Z1858⟩,⟨Z2667,(R Z5813 u38 38),Z2667,Z2667⟩,⟨Z3521,(R Z6640 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R Z965 u84 84),Z4585,(R Z7389 u44 44),(R Z965 u84 84)⟩,⟨(R Z2054 u38 38),(R Z5269 u84 84),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2920 49),(R (R Z6075 u70 70) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3715,(R Z6919 u70 70),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R (R Z6972 u28 28) u70 70),(R u1 Z18 1)⟩,⟨Z1174,Z4632,(R (R (R Z7432 u28 28) u85 85) u118 118),Z1174⟩,⟨(R u42 Z2141 42),(R Z5298 u84 84),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u42 Z2977 42),(R Z6124 u28 28),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3998,Z7067,(R (R Z272 u22 22) u38 38)⟩,⟨Z1421,Z4810,(R (R Z7669 u28 28) u104 104),Z1421⟩,⟨Z2351,(R Z5564 u124 124),Z2351,Z2351⟩,⟨(R Z3202 u30 30),Z6256,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z4218 u38 38) u84 84),(R Z7172 u118 118),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u42 Z1727 42),(R Z5058 u84 84),Z7793,(R u42 Z1727 42)⟩,⟨(R u113 Z2534 113),(R Z5750 u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,Z6555,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z754 79),Z4470,(R Z7282 u82 82),(R u79 Z754 79)⟩,⟨Z1906,Z5186,Z1906,Z1906⟩,⟨(R u113 Z2738 113),Z5854,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,(R Z6675 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3823,(R Z7000 u70 70),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1259,Z4694,(R (R (R Z7472 u85 85) u104 104) u118 118),Z1259⟩,⟨(R Z2211 u44 44),(R Z5445 u38 38),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3019 63),Z6156,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z349,Z4034,(R Z7108 u28 28),Z349⟩,⟨(R Z1499 u85 85),Z4828,(R (R Z7687 u28 28) u118 118),(R Z1499 u85 85)⟩,⟨Z2388,Z5613,Z2388,Z2388⟩,⟨(R u63 Z3239 63),Z6292,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4314,(R (R Z7199 u82 82) u85 85),(R u15 Z622 15)⟩,⟨Z1789,Z5099,(R Z7819 u104 104),Z1789⟩,⟨(R u49 Z2551 49),Z5775,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3434,(R Z6583 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z792 79),Z4512,(R Z7304 u85 85),(R u79 Z792 79)⟩,⟨Z1978,(R (R Z5226 u38 38) u84 84),Z1978,Z1978⟩,⟨(R u63 Z2826 63),Z5883,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3647,(R Z6711 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R Z7024 u70 70),(R u1 Z104 1)⟩,⟨Z1308,Z4726,(R Z7590 u104 104),Z1308⟩,⟨Z2273,Z5505,Z2273,Z2273⟩,⟨(R Z3092 u44 44),(R Z6195 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4144,Z7136,(R u65 Z437 65)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z4860,(R Z7751 u104 104),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5694,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R Z6423 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4366,(R (R Z7234 u28 28) u82 82),(R Z692 u30 30)⟩,⟨Z1821,Z5142,(R Z7840 u118 118),Z1821⟩,⟨(R u113 Z2633 113),(R Z5795 u38 38),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,(R Z6622 u118 118),Z3489,Z3489⟩⟩,⟨⟨Z917,(R Z4556 u38 38),(R Z7357 u44 44),Z917⟩,⟨Z2036,(R Z5255 u84 84),Z2036,Z2036⟩,⟨Z2871,(R (R Z6036 u70 70) u82 82),Z2871,Z2871⟩,⟨Z3690,(R (R Z6901 u70 70) u82 82),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),(R Z3939 u38 38),(R Z7045 u82 82),(R u12 (R u4 Z161 4) 12)⟩,⟨Z1356,(R Z4772 u84 84),(R (R Z7647 u28 28) u44 44),Z1356⟩,⟨Z2319,Z5546,Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R (R Z6216 u44 44) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u12 Z471 12),Z4188,(R (R Z7156 u104 104) u118 118),(R u12 Z471 12)⟩,⟨(R (R Z1630 u24 24) u30 30),Z4879,(R Z7774 u118 118),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2504 u104 104),(R Z5724 u38 38),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3298 127),(R Z6480 u28 28),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4420,(R Z7262 u82 82),(R u15 Z734 15)⟩,⟨(R Z1868 u68 68),(R Z5161 u38 38),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2673,Z5823,Z2673,Z2673⟩,⟨Z3539,(R (R Z6647 u104 104) u118 118),Z3539,Z3539⟩⟩,⟨⟨(R u4 Z973 4),(R Z4592 u38 38),(R Z7395 u118 118),(R u4 Z973 4)⟩,⟨(R u42 Z2086 42),(R Z5274 u84 84),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u49 Z2932 49),(R (R Z6083 u44 44) u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3722,(R (R Z6927 u44 44) u70 70),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R (R Z6976 u28 28) u70 70),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4638,(R Z7450 u85 85),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u42 Z2145 42),(R Z5302 u84 84),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2983,Z6135,Z2983,Z2983⟩⟩,⟨⟨(R u15 Z305 15),Z4006,(R Z7074 u85 85),(R u15 Z305 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z4814,(R (R Z7673 u28 28) u44 44),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2358,(R Z5575 u124 124),Z2358,Z2358⟩,⟨(R u94 Z3213 94),Z6272,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4230 u84 84),(R Z7178 u82 82),(R u15 Z531 15)⟩,⟨Z1754,(R Z5063 u84 84),(R Z7799 u104 104),Z1754⟩,⟨(R u113 Z2539 113),(R Z5755 u38 38),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3359,(R Z6563 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z4480 u38 38),(R (R Z7286 u44 44) u82 82),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1919,Z5191,Z1919,Z1919⟩,⟨Z2764,(R Z5858 u124 124),Z2764,Z2764⟩,⟨Z3617,(R (R Z6682 u44 44) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3831,(R Z7008 u70 70),(R u1 Z40 1)⟩,⟨Z1265,(R Z4701 u124 124),(R Z7483 u85 85),Z1265⟩,⟨Z2218,Z5463,Z2218,Z2218⟩,⟨(R u63 Z3030 63),(R Z6164 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u4 Z364 4),Z4048,(R (R Z7113 u28 28) u44 44),(R u4 Z364 4)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z4845,Z7737,(R u94 (R u86 Z1531 86) 94)⟩,⟨(R Z2395 u106 106),Z5643,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3248 127),(R Z6311 u85 85),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z643,Z4326,(R Z7218 u82 82),Z643⟩,⟨Z1798,Z5107,(R (R Z7824 u44 44) u104 104),Z1798⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z5781 u124 124),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3451,Z6591,Z3451,Z3451⟩⟩,⟨⟨Z811,(R Z4520 u38 38),Z7329,Z811⟩,⟨Z2002,(R Z5231 u84 84),Z2002,Z2002⟩,⟨(R u127 Z2841 127),Z5915,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3663,(R Z6888 u70 70),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R (R Z7030 u44 44) u70 70),(R u65 Z129 65)⟩,⟨(R u94 Z1315 94),(R Z4751 u84 84),Z7611,(R u94 Z1315 94)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5522,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6200 u82 82),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4158,Z7142,(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4865,Z7755,(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2475 u44 44),Z5709,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3266 63),Z6439,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z704,Z4378,(R Z7248 u82 82),Z704⟩,⟨(R u4 Z1828 4),(R Z5146 u124 124),(R Z7845 u44 44),(R u4 Z1828 4)⟩,⟨Z2645,(R (R Z5805 u38 38) u124 124),Z2645,Z2645⟩,⟨Z3498,Z6628,Z3498,Z3498⟩⟩,⟨⟨Z934,Z4570,Z7371,Z934⟩,⟨Z2040,(R Z5260 u84 84),Z2040,Z2040⟩,⟨(R Z2883 u24 24),(R Z6062 u70 70),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3696,(R (R Z6907 u70 70) u82 82),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3959,(R Z7049 u82 82),(R u1 Z200 1)⟩,⟨Z1369,(R Z4776 u84 84),(R Z7651 u28 28),Z1369⟩,⟨Z2329,Z5550,Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R Z6223 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z476,(R Z4199 u84 84),Z7160,Z476⟩,⟨(R u94 (R u88 Z1647 88) 94),Z4890,(R Z7778 u104 104),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2514 49),Z5729,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z6489 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),Z4432,(R Z7269 u82 82),(R u79 Z742 79)⟩,⟨Z1885,Z5166,Z1885,Z1885⟩,⟨(R (R Z2695 u84 84) u124 124),Z5827,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3553,(R Z6651 u104 104),Z3553,Z3553⟩⟩,⟨⟨(R (R Z992 u24 24) u28 28),(R Z4604 u38 38),(R Z7413 u85 85),(R (R Z992 u24 24) u28 28)⟩,⟨Z2099,(R (R Z5279 u38 38) u84 84),Z2099,Z2099⟩,⟨(R u113 Z2947 113),(R Z6088 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3737,(R (R (R Z6934 u28 28) u70 70) u85 85),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R (R (R Z6980 u28 28) u70 70) u118 118),(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4648,(R (R Z7454 u85 85) u104 104),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u42 Z2155 42),(R Z5306 u84 84),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3009,(R Z6143 u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z328 79),(R Z4014 u38 38),(R Z7081 u85 85),(R u79 Z328 79)⟩,⟨Z1464,Z4818,(R (R Z7679 u28 28) u44 44),Z1464⟩,⟨(R u42 Z2367 42),Z5580,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u94 Z3222 94),Z6280,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4238 u84 84),(R (R Z7186 u82 82) u118 118),(R u79 Z556 79)⟩,⟨Z1761,(R Z5069 u84 84),(R Z7803 u44 44),Z1761⟩,⟨(R u49 Z2543 49),(R (R Z5759 u38 38) u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,Z6567,Z3378,Z3378⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4494,(R (R Z7290 u82 82) u118 118),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1955,(R (R Z5213 u38 38) u84 84),Z1955,Z1955⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z5864 u124 124),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3632,(R Z6688 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R Z7015 u70 70),(R u1 Z44 1)⟩,⟨Z1283,Z4710,(R Z7568 u28 28),Z1283⟩,⟨Z2229,(R Z5471 u124 124),Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R Z6172 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R Z4124 u84 84),(R Z7117 u28 28),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z4851,(R Z7741 u104 104),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R Z2399 u106 106),Z5660,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3252 127),(R (R Z6331 u44 44) u85 85),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4348,(R (R Z7225 u82 82) u118 118),(R u79 Z657 79)⟩,⟨Z1809,Z5112,(R (R Z7828 u104 104) u118 118),Z1809⟩,⟨(R u49 Z2608 49),Z5785,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3458,Z6600,Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4538,(R Z7337 u28 28),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2019,(R Z5236 u84 84),Z2019,Z2019⟩,⟨(R u127 Z2850 127),Z5939,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3670,(R Z6893 u70 70),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3882,(R Z7035 u70 70),(R u4 Z148 4)⟩,⟨(R u94 Z1321 94),(R Z4759 u38 38),(R (R Z7616 u104 104) u118 118),(R u94 Z1321 94)⟩,⟨Z2300,(R Z5533 u38 38),Z2300,Z2300⟩,⟨(R u63 Z3126 63),(R (R Z6206 u82 82) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z455,Z4170,Z7146,Z455⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4870 u38 38),(R Z7760 u44 44),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2479 u44 44),(R Z5715 u124 124),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3270 63),(R Z6454 u28 28),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u94 Z713 94),Z4390,(R (R Z7252 u44 44) u82 82),(R u94 Z713 94)⟩,⟨(R u4 Z1837 4),Z5152,(R Z7849 u118 118),(R u4 Z1837 4)⟩,⟨Z2658,(R (R Z5809 u38 38) u124 124),Z2658,Z2658⟩,⟨Z3506,(R (R Z6635 u44 44) u104 104),Z3506,Z3506⟩⟩,⟨⟨Z960,Z4578,(R Z7380 u104 104),Z960⟩,⟨Z2050,(R Z5265 u84 84),Z2050,Z2050⟩,⟨(R u88 Z2903 88),(R Z6068 u70 70),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3707,(R (R Z6913 u70 70) u82 82),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3979,(R Z7053 u85 85),(R u65 Z233 65)⟩,⟨Z1377,(R (R Z4782 u84 84) u124 124),(R (R Z7658 u28 28) u118 118),Z1377⟩,⟨Z2340,(R Z5555 u38 38),Z2340,Z2340⟩,⟨Z3182,(R Z6231 u82 82),Z3182,Z3182⟩⟩,⟨⟨(R Z506 u76 76),(R Z4209 u84 84),(R Z7164 u44 44),(R Z506 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4894,(R Z7782 u44 44),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),(R Z5741 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3321,Z6540,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z746 79),Z4452,(R (R (R Z7273 u44 44) u82 82) u104 104),(R u79 Z746 79)⟩,⟨(R Z1893 u38 38),(R Z5170 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2699 u84 84) u124 124),Z5831,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3566,Z6659,Z3566,Z3566⟩⟩,⟨⟨(R Z1048 u22 22),(R Z4612 u38 38),(R Z7422 u85 85),(R Z1048 u22 22)⟩,⟨Z2122,(R (R (R Z5283 u38 38) u84 84) u124 124),Z2122,Z2122⟩,⟨(R u113 Z2956 113),(R Z6099 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3746,(R (R Z6943 u70 70) u85 85),Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R Z6968 u70 70),(R u1 Z8 1)⟩,⟨(R Z1154 u24 24),Z4626,(R (R (R Z7429 u28 28) u44 44) u85 85),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),(R Z5289 u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u42 Z2968 42),Z6108,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R Z268 u22 22),Z3993,(R Z7063 u44 44),(R Z268 u22 22)⟩,⟨Z1390,Z4807,(R (R Z7665 u28 28) u118 118),Z1390⟩,⟨Z2347,Z5561,Z2347,Z2347⟩,⟨(R Z3199 u30 30),(R Z6246 u28 28),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4214 u84 84),Z7169,(R (R Z511 u76 76) u106 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4900,(R (R Z7789 u44 44) u118 118),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2531 113),Z5747,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,Z6548,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z751 79),(R Z4462 u124 124),(R (R Z7278 u44 44) u82 82),(R u79 Z751 79)⟩,⟨Z1900,Z5183,Z1900,Z1900⟩,⟨(R u49 Z2712 49),Z5836,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3594,Z6669,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3814,(R Z6995 u70 70),(R u65 Z32 65)⟩,⟨Z1241,(R Z4686 u124 124),(R (R (R Z7469 u44 44) u85 85) u104 104),Z1241⟩,⟨(R (R u42 Z2160 42) u44 44),(R Z5311 u84 84),(R (R u42 Z2160 42) u44 44),(R (R u42 Z2160 42) u44 44)⟩,⟨(R Z3016 u106 106),(R Z6151 u44 44),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z343 79),Z4028,(R Z7102 u44 44),(R u79 Z343 79)⟩,⟨(R Z1471 u30 30),(R Z4824 u124 124),(R Z7684 u28 28),(R Z1471 u30 30)⟩,⟨Z2382,(R Z5586 u124 124),Z2382,Z2382⟩,⟨(R u63 Z3235 63),(R Z6288 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z618,(R Z4249 u84 84),(R (R Z7194 u82 82) u85 85),Z618⟩,⟨Z1786,Z5094,(R Z7811 u44 44),Z1786⟩,⟨(R u49 Z2548 49),(R Z5766 u124 124),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3399,(R Z6575 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z768 15),Z4504,(R Z7297 u85 85),(R u15 Z768 15)⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5221 u84 84),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u63 Z2820 63),(R Z5869 u124 124),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3642,Z6700,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3864,(R (R (R Z7020 u70 70) u104 104) u118 118),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1296,Z4720,(R Z7575 u28 28),Z1296⟩,⟨Z2238,Z5499,Z2238,Z2238⟩,⟨(R Z3068 u124 124),(R (R Z6186 u28 28) u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u1 Z424 1),Z4138,(R Z7132 u44 44),(R u1 Z424 1)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z4857 u124 124),(R Z7748 u104 104),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5671,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z6410,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z676,Z4358,(R (R (R Z7231 u28 28) u82 82) u104 104),Z676⟩,⟨Z1817,Z5138,(R Z7833 u44 44),Z1817⟩,⟨(R u113 Z2623 113),(R Z5792 u38 38),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3465,(R Z6612 u44 44),Z3465,Z3465⟩⟩,⟨⟨(R Z887 u22 22),Z4550,(R Z7342 u28 28),(R Z887 u22 22)⟩,⟨(R Z2028 u104 104),(R Z5248 u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2862,(R Z6032 u70 70),Z2862,Z2862⟩,⟨Z3686,(R Z6898 u70 70),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),(R Z3907 u84 84),(R (R Z7041 u28 28) u82 82),(R u12 (R u4 Z158 4) 12)⟩,⟨(R u94 Z1333 94),Z4767,(R Z7643 u28 28),(R u94 Z1333 94)⟩,⟨Z2316,Z5541,Z2316,Z2316⟩,⟨(R u63 Z3139 63),(R Z6212 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z465,Z4180,(R (R Z7153 u44 44) u104 104),Z465⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z4875 u38 38),Z7767,(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R Z2501 u104 104),(R Z5721 u38 38),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3292 127),(R (R Z6468 u28 28) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4410,(R (R Z7258 u82 82) u104 104),(R u15 Z731 15)⟩,⟨(R Z1865 u104 104),(R Z5157 u38 38),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2668,(R (R Z5814 u38 38) u124 124),Z2668,Z2668⟩,⟨Z3524,(R Z6643 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R Z966 u84 84),Z4586,(R Z7391 u44 44),(R Z966 u84 84)⟩,⟨(R Z2056 u38 38),(R Z5271 u84 84),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u49 Z2921 49),(R Z6079 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3716,(R (R Z6920 u28 28) u70 70),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R (R Z6973 u28 28) u70 70),(R u65 Z19 65)⟩,⟨(R Z1181 u85 85),Z4634,(R (R Z7433 u28 28) u85 85),(R Z1181 u85 85)⟩,⟨(R u42 Z2142 42),(R Z5299 u84 84),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z2978,Z6130,Z2978,Z2978⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4000,(R Z7069 u85 85),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z4811 u124 124),(R (R Z7670 u28 28) u104 104),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2352,Z5565,Z2352,Z2352⟩,⟨(R Z3203 u30 30),Z6260,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4219 u38 38) u84 84),(R (R Z7173 u82 82) u85 85),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1735 u38 38),(R Z5059 u84 84),(R Z7794 u118 118),(R Z1735 u38 38)⟩,⟨(R u113 Z2536 113),Z5751,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3352,Z6556,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z755 79),Z4474,(R (R Z7283 u44 44) u82 82),(R u79 Z755 79)⟩,⟨Z1911,Z5187,Z1911,Z1911⟩,⟨(R u113 Z2743 113),(R Z5855 u124 124),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3614,(R Z6676 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3826,(R (R Z7002 u70 70) u104 104),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1260,Z4696,(R (R Z7473 u85 85) u104 104),Z1260⟩,⟨(R Z2212 u44 44),Z5454,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3023 63),Z6159,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z353,Z4038,(R Z7109 u28 28),Z353⟩,⟨(R u94 Z1527 94),(R Z4829 u38 38),(R Z7734 u104 104),(R u94 Z1527 94)⟩,⟨Z2389,Z5614,Z2389,Z2389⟩,⟨(R u63 Z3241 63),(R (R Z6302 u28 28) u85 85),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4318,(R (R Z7201 u82 82) u85 85),(R u15 Z630 15)⟩,⟨Z1791,(R Z5100 u124 124),(R Z7820 u104 104),Z1791⟩,⟨(R u113 Z2569 113),Z5776,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3437,(R Z6584 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z793 79),Z4514,(R Z7306 u85 85),(R u79 Z793 79)⟩,⟨Z1980,(R Z5227 u84 84),Z1980,Z1980⟩,⟨(R u127 Z2834 127),(R Z5895 u85 85),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3649,(R (R Z6884 u70 70) u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R (R Z7025 u70 70) u118 118),(R u65 Z126 65)⟩,⟨(R (R Z1309 u28 28) u30 30),Z4728,Z7596,(R (R Z1309 u28 28) u30 30)⟩,⟨(R (R Z2289 u106 106) u124 124),Z5513,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3093 u28 28),(R Z6196 u82 82),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u65 Z440 65),Z4146,(R Z7138 u104 104),(R u65 Z440 65)⟩,⟨(R u94 Z1545 94),Z4862,(R (R Z7752 u104 104) u118 118),(R u94 Z1545 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5700 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R Z6431 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4368,(R (R Z7235 u28 28) u82 82),(R Z694 u30 30)⟩,⟨(R u4 Z1822 4),Z5143,Z7841,(R u4 Z1822 4)⟩,⟨(R u113 Z2634 113),(R Z5802 u38 38),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3491,(R Z6623 u118 118),Z3491,Z3491⟩⟩,⟨⟨Z922,Z4558,(R Z7360 u118 118),Z922⟩,⟨Z2037,(R (R Z5256 u84 84) u124 124),Z2037,Z2037⟩,⟨Z2873,(R Z6038 u70 70),Z2873,Z2873⟩,⟨Z3691,(R (R (R Z6902 u70 70) u82 82) u85 85),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 Z164 4),Z3943,(R (R Z7046 u82 82) u104 104),(R u4 Z164 4)⟩,⟨Z1361,(R Z4773 u84 84),(R Z7648 u28 28),Z1361⟩,⟨Z2326,Z5547,Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R Z6218 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R Z4194 u84 84),(R Z7157 u104 104),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z4880,Z7775,(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2505 u104 104),Z5726,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3299 127),(R Z6483 u28 28),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4422,(R Z7264 u82 82),(R u15 Z735 15)⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5162 u38 38),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2679,Z5824,Z2679,Z2679⟩,⟨Z3540,(R (R Z6648 u104 104) u118 118),Z3540,Z3540⟩⟩,⟨⟨Z974,(R Z4600 u38 38),Z7396,Z974⟩,⟨(R u42 Z2089 42),(R (R Z5275 u84 84) u124 124),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2940 113),(R (R Z6084 u44 44) u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3724,(R Z6929 u70 70),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R (R (R Z6977 u28 28) u44 44) u70 70),(R u65 Z23 65)⟩,⟨(R u88 Z1218 88),Z4640,(R (R Z7451 u85 85) u118 118),(R u88 Z1218 88)⟩,⟨(R u42 Z2146 42),(R Z5303 u84 84),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u42 Z2984 42),Z6136,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u15 Z308 15),Z4008,(R (R Z7075 u85 85) u104 104),(R u15 Z308 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z4815,(R Z7674 u28 28),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u42 Z2360 42),Z5576,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3215,(R Z6274 u44 44),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z550 79),(R Z4232 u84 84),(R (R Z7181 u82 82) u104 104),(R u79 Z550 79)⟩,⟨Z1757,(R (R Z5064 u38 38) u84 84),(R Z7800 u104 104),Z1757⟩,⟨(R u113 Z2540 113),(R Z5756 u38 38),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3372,(R Z6564 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z760 15),Z4484,(R Z7287 u82 82),(R u15 Z760 15)⟩,⟨Z1920,(R Z5208 u84 84),Z1920,Z1920⟩,⟨(R Z2774 u38 38),Z5859,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3618,(R (R Z6683 u44 44) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,(R (R Z7009 u70 70) u104 104),(R u1 Z41 1)⟩,⟨Z1268,(R Z4703 u124 124),(R Z7485 u85 85),Z1268⟩,⟨Z2219,Z5465,Z2219,Z2219⟩,⟨(R u63 Z3031 63),Z6167,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u4 Z366 4),(R Z4121 u84 84),(R Z7114 u28 28),(R u4 Z366 4)⟩,⟨(R u94 Z1532 94),(R Z4847 u124 124),Z7738,(R u94 Z1532 94)⟩,⟨(R Z2396 u106 106),(R Z5645 u124 124),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3249 127),(R Z6316 u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4336 u38 38),(R (R Z7220 u82 82) u104 104),(R u79 Z645 79)⟩,⟨Z1799,Z5109,(R (R (R Z7825 u44 44) u104 104) u118 118),Z1799⟩,⟨Z2594,Z5782,Z2594,Z2594⟩,⟨Z3452,(R Z6595 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4522,(R Z7330 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2003,(R Z5232 u84 84),Z2003,Z2003⟩,⟨(R u127 Z2846 127),Z5931,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3665,(R (R Z6889 u28 28) u70 70),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R Z7031 u70 70),(R u65 Z130 65)⟩,⟨Z1317,Z4754,(R Z7612 u104 104),Z1317⟩,⟨(R (R Z2293 u76 76) u124 124),Z5529,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6203 u82 82),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4160,(R Z7143 u118 118),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4866 u124 124),(R Z7757 u118 118),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2476 u44 44),Z5712,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3267 63),(R Z6443 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4382,(R Z7249 u82 82),(R u94 Z707 94)⟩,⟨Z1830,Z5147,(R (R Z7846 u44 44) u118 118),Z1830⟩,⟨Z2647,(R Z5806 u38 38),Z2647,Z2647⟩,⟨Z3500,(R Z6629 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z935,Z4572,(R Z7377 u104 104),Z935⟩,⟨Z2047,(R Z5262 u84 84),Z2047,Z2047⟩,⟨(R Z2884 u24 24),(R Z6063 u70 70),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3697,(R (R (R Z6910 u70 70) u82 82) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3967 u124 124),(R Z7050 u82 82),(R u1 Z201 1)⟩,⟨Z1371,(R Z4778 u84 84),(R (R Z7653 u28 28) u104 104),Z1371⟩,⟨Z2330,(R Z5551 u38 38),Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R (R Z6227 u82 82) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4202 u84 84),(R Z7161 u118 118),(R u42 Z478 42)⟩,⟨(R u88 Z1649 88),Z4891,(R Z7779 u104 104),(R u88 Z1649 88)⟩,⟨(R u49 Z2515 49),(R Z5730 u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,Z6535,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),(R Z4436 u38 38),(R (R Z7270 u82 82) u118 118),(R u79 Z743 79)⟩,⟨Z1886,Z5167,Z1886,Z1886⟩,⟨(R Z2696 u84 84),Z5828,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3559,(R Z6652 u104 104),Z3559,Z3559⟩⟩,⟨⟨Z1037,(R Z4606 u38 38),(R Z7415 u85 85),Z1037⟩,⟨Z2102,(R (R Z5280 u38 38) u84 84),Z2102,Z2102⟩,⟨(R u113 Z2952 113),(R Z6091 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3739,(R (R Z6936 u70 70) u85 85),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R (R Z6981 u28 28) u70 70),(R u65 Z27 65)⟩,⟨(R u88 Z1228 88),Z4676,(R (R Z7461 u85 85) u104 104),(R u88 Z1228 88)⟩,⟨(R u42 Z2156 42),(R Z5307 u84 84),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6144 u104 104),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4016 u38 38),(R Z7095 u28 28),(R u79 Z331 79)⟩,⟨Z1467,Z4820,(R (R (R Z7680 u28 28) u44 44) u118 118),Z1467⟩,⟨(R Z2372 u38 38),Z5581,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3224 u118 118),Z6282,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4239 u84 84),(R Z7187 u82 82),(R u79 Z557 79)⟩,⟨(R Z1762 u106 106),(R Z5070 u84 84),Z7804,(R Z1762 u106 106)⟩,⟨(R u49 Z2544 49),(R Z5760 u38 38),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,Z6568,Z3380,Z3380⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4496,(R Z7291 u82 82),(R u15 (R u12 Z764 12) 15)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5216 u84 84),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R Z2779 u22 22) u38 38),Z5865,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3633,Z6691,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R (R Z7016 u70 70) u104 104),(R u1 Z45 1)⟩,⟨Z1285,Z4712,(R Z7569 u28 28),Z1285⟩,⟨Z2230,(R Z5473 u38 38),Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R (R Z6174 u82 82) u85 85),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,Z4130,Z7128,Z406⟩,⟨(R u94 Z1536 94),Z4853,Z7742,(R u94 Z1536 94)⟩,⟨(R Z2400 u106 106),(R Z5661 u124 124),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3253 127),(R Z6334 u85 85),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4350,(R Z7226 u82 82),(R u79 Z659 79)⟩,⟨Z1812,(R Z5113 u124 124),(R Z7829 u104 104),Z1812⟩,⟨(R u49 Z2609 49),(R Z5786 u124 124),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,(R Z6602 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4542,(R (R Z7338 u28 28) u44 44),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2022,(R Z5243 u84 84),Z2022,Z2022⟩,⟨(R u127 Z2852 127),Z5943,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3680,(R (R Z6894 u70 70) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z149 4) 12),Z3883,(R (R Z7036 u70 70) u118 118),(R u12 (R u4 Z149 4) 12)⟩,⟨Z1324,Z4762,(R Z7617 u104 104),Z1324⟩,⟨Z2303,Z5536,Z2303,Z2303⟩,⟨(R u63 Z3127 63),(R (R Z6207 u82 82) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,Z4172,Z7149,Z459⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4871 u38 38),(R (R Z7761 u44 44) u118 118),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2492,Z5716,Z2492,Z2492⟩,⟨(R u63 Z3271 63),(R Z6455 u28 28),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4398,(R Z7253 u82 82),(R u94 Z716 94)⟩,⟨Z1846,Z5153,Z7850,Z1846⟩,⟨Z2664,(R Z5810 u38 38),Z2664,Z2664⟩,⟨Z3510,(R (R Z6636 u44 44) u104 104),Z3510,Z3510⟩⟩,⟨⟨Z961,Z4579,(R (R Z7381 u104 104) u118 118),Z961⟩,⟨(R Z2051 u38 38),(R (R Z5266 u84 84) u124 124),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6070 u70 70),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3708,(R (R Z6914 u70 70) u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3980,(R Z7056 u28 28),(R u65 Z238 65)⟩,⟨Z1381,(R Z4783 u84 84),(R Z7659 u28 28),Z1381⟩,⟨Z2342,(R Z5556 u38 38),Z2342,Z2342⟩,⟨Z3185,(R Z6232 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4210 u84 84),(R (R Z7165 u44 44) u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4896 u124 124),Z7784,(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),Z5743,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3322,(R Z6543 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z747 79),Z4454,(R (R Z7274 u82 82) u104 104),(R u79 Z747 79)⟩,⟨(R Z1894 u38 38),Z5171,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2700,Z5832,Z2700,Z2700⟩,⟨Z3572,Z6660,Z3572,Z3572⟩⟩,⟨⟨Z1129,(R (R Z4614 u38 38) u124 124),(R (R Z7424 u28 28) u85 85),Z1129⟩,⟨Z2125,(R (R Z5284 u38 38) u84 84),Z2125,Z2125⟩,⟨(R u113 Z2958 113),(R Z6102 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3749,(R (R Z6945 u70 70) u85 85),Z3749,Z3749⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3761,(R (R Z6969 u70 70) u118 118),(R u1 Z9 1)⟩,⟨(R u88 Z1161 88),Z4628,(R (R Z7430 u28 28) u85 85),(R u88 Z1161 88)⟩,⟨(R Z2134 u106 106),(R (R Z5290 u84 84) u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u42 Z2971 42),(R Z6112 u85 85),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3994,Z7065,(R (R Z270 u22 22) u38 38)⟩,⟨Z1392,Z4808,(R (R Z7667 u28 28) u104 104),Z1392⟩,⟨Z2348,Z5562,Z2348,Z2348⟩,⟨(R Z3200 u30 30),Z6254,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z512,(R Z4216 u84 84),(R Z7170 u118 118),Z512⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4901 u124 124),(R Z7790 u44 44),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2532 113),(R Z5748 u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,(R Z6551 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z752 79),Z4466,(R Z7279 u82 82),(R u79 Z752 79)⟩,⟨Z1901,Z5184,Z1901,Z1901⟩,⟨(R u49 Z2718 49),(R Z5837 u124 124),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3595,Z6671,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,(R Z6998 u70 70),(R u65 Z34 65)⟩,⟨Z1242,Z4690,(R (R Z7470 u85 85) u104 104),Z1242⟩,⟨Z2189,(R (R Z5312 u84 84) u124 124),Z2189,Z2189⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6152 u44 44),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),Z4030,Z7104,(R u79 Z344 79)⟩,⟨(R u94 Z1479 94),Z4825,(R (R Z7685 u28 28) u118 118),(R u94 Z1479 94)⟩,⟨Z2383,Z5600,Z2383,Z2383⟩,⟨(R u63 Z3237 63),Z6290,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4250 u84 84),(R (R (R Z7195 u82 82) u85 85) u104 104),(R u15 Z619 15)⟩,⟨Z1787,Z5096,Z7814,Z1787⟩,⟨(R u49 Z2549 49),Z5767,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,Z6579,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z786 79),(R Z4506 u124 124),(R Z7299 u85 85),(R u79 Z786 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5224 u84 84),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z2823 63),Z5870,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3644,(R Z6703 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3866,(R (R Z7021 u70 70) u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1297,(R Z4722 u124 124),(R (R Z7576 u28 28) u118 118),Z1297⟩,⟨Z2240,(R Z5501 u124 124),Z2240,Z2240⟩,⟨Z3073,(R (R Z6188 u28 28) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z426 1),Z4140,Z7133,(R u1 Z426 1)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z4858,(R (R Z7749 u44 44) u104 104),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5676 u38 38),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z6411,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z682,Z4360,(R (R Z7232 u28 28) u82 82),Z682⟩,⟨Z1818,(R Z5139 u38 38),(R Z7836 u44 44),Z1818⟩,⟨(R u113 Z2624 113),(R Z5793 u38 38),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3467,Z6616,Z3467,Z3467⟩⟩,⟨⟨Z888,(R Z4553 u38 38),(R Z7355 u104 104),Z888⟩,⟨Z2029,(R (R Z5249 u38 38) u84 84),Z2029,Z2029⟩,⟨Z2865,(R (R Z6034 u70 70) u82 82),Z2865,Z2865⟩,⟨Z3688,(R (R Z6899 u70 70) u118 118),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z3931,(R Z7043 u82 82),(R u12 (R u4 Z159 4) 12)⟩,⟨(R Z1338 u82 82),(R Z4769 u84 84),(R (R Z7645 u28 28) u104 104),(R Z1338 u82 82)⟩,⟨Z2317,(R Z5542 u38 38),Z2317,Z2317⟩,⟨(R u63 Z3140 63),(R (R Z6214 u44 44) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4182 u124 124),(R Z7154 u104 104),(R u42 Z466 42)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z4877,(R Z7768 u118 118),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R Z2502 u104 104),(R Z5722 u38 38),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3293 127),(R (R Z6474 u28 28) u44 44),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4411,(R (R Z7260 u44 44) u82 82),(R u15 Z732 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5159 u38 38),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2670,(R Z5815 u38 38),Z2670,Z2670⟩,⟨Z3525,(R (R Z6645 u104 104) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R Z967 u84 84),Z4587,Z7392,(R Z967 u84 84)⟩,⟨Z2083,(R Z5272 u84 84),Z2083,Z2083⟩,⟨(R u49 Z2926 49),(R Z6080 u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3718,(R Z6922 u70 70),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R (R Z6974 u28 28) u70 70),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4636,(R Z7445 u85 85),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u42 Z2143 42),(R Z5300 u84 84),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u42 Z2979 42),Z6131,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z300,Z4002,(R (R Z7070 u28 28) u85 85),Z300⟩,⟨(R (R Z1442 u84 84) u124 124),Z4812,(R (R (R Z7671 u28 28) u104 104) u118 118),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u42 Z2354 42),Z5572,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3209,Z6262,Z3209,Z3209⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4220 u38 38) u84 84),(R Z7175 u82 82),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1750,(R Z5060 u84 84),Z7795,Z1750⟩,⟨(R u113 Z2537 113),(R Z5752 u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3353,Z6559,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z757 79),Z4476,(R (R Z7284 u44 44) u82 82),(R u79 Z757 79)⟩,⟨Z1912,Z5189,Z1912,Z1912⟩,⟨(R (R Z2750 u85 85) u118 118),Z5856,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3615,(R Z6679 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,(R Z7006 u70 70),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1262,Z4698,(R Z7476 u85 85),Z1262⟩,⟨(R Z2214 u44 44),Z5460,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3024 63),(R Z6162 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u4 Z354 4),(R Z4042 u124 124),(R (R Z7111 u28 28) u104 104),(R u4 Z354 4)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z4838,Z7735,(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2390,(R Z5621 u38 38),Z2390,Z2390⟩,⟨(R u63 Z3242 63),(R (R Z6304 u28 28) u85 85),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4320,(R (R Z7215 u28 28) u82 82),(R u15 Z632 15)⟩,⟨Z1796,Z5104,(R (R Z7821 u104 104) u118 118),Z1796⟩,⟨(R u113 Z2570 113),Z5779,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3439,Z6587,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z794 79),Z4515,(R Z7320 u28 28),(R u79 Z794 79)⟩,⟨Z1989,(R Z5229 u84 84),Z1989,Z1989⟩,⟨(R u127 Z2837 127),Z5903,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3651,(R Z6885 u70 70),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R Z7026 u70 70),(R u65 Z127 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4730 u124 124),(R Z7598 u104 104),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5515,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6198 u82 82),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4154 u38 38),Z7139,(R u65 Z441 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z4863,(R Z7753 u104 104),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5702,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R Z6432 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R Z695 u30 30),Z4370,(R (R (R Z7236 u28 28) u82 82) u118 118),(R Z695 u30 30)⟩,⟨Z1824,Z5144,(R Z7843 u44 44),Z1824⟩,⟨(R u113 Z2635 113),(R Z5803 u38 38),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R Z6624 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z925,Z4560,Z7361,Z925⟩,⟨Z2038,(R Z5258 u84 84),Z2038,Z2038⟩,⟨(R Z2881 u24 24),(R Z6040 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3692,(R (R Z6904 u70 70) u82 82),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z194,Z3950,(R Z7047 u82 82),Z194⟩,⟨(R Z1364 u28 28),(R Z4774 u84 84),(R Z7649 u28 28),(R Z1364 u28 28)⟩,⟨Z2327,Z5548,Z2327,Z2327⟩,⟨(R u127 Z3154 127),(R Z6219 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u42 (R u12 Z474 12) 42),(R Z4197 u84 84),(R Z7158 u44 44),(R u42 (R u12 Z474 12) 42)⟩,⟨(R u94 Z1645 94),(R Z4881 u124 124),(R Z7776 u104 104),(R u94 Z1645 94)⟩,⟨(R u49 Z2509 49),Z5727,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3300 127),(R (R Z6486 u28 28) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4424,(R (R Z7265 u82 82) u104 104),(R u15 Z737 15)⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z5163 u38 38) u124 124),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2685,Z5825,Z2685,Z2685⟩,⟨Z3542,(R Z6649 u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u4 Z980 4),(R Z4601 u38 38),(R Z7397 u118 118),(R u4 Z980 4)⟩,⟨(R u42 Z2090 42),(R Z5276 u84 84),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u113 Z2943 113),(R Z6086 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3733,(R Z6931 u70 70),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R (R Z6978 u28 28) u70 70),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4642 u124 124),(R Z7452 u85 85),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u42 Z2153 42),(R Z5304 u84 84),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z2987,Z6140,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z309 15),Z4010,(R Z7079 u85 85),(R u15 Z309 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z4816,(R Z7677 u28 28),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u42 Z2361 42),Z5577,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u94 Z3216 94),(R Z6276 u44 44),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4234 u84 84),(R (R Z7183 u44 44) u82 82),(R u79 Z551 79)⟩,⟨(R Z1759 u106 106),(R Z5065 u84 84),(R (R Z7801 u104 104) u118 118),(R Z1759 u106 106)⟩,⟨Z2541,(R Z5757 u38 38),Z2541,Z2541⟩,⟨Z3373,Z6565,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z761 15),Z4490,(R (R Z7288 u82 82) u118 118),(R u15 Z761 15)⟩,⟨Z1922,(R Z5210 u84 84),Z1922,Z1922⟩,⟨(R (R Z2776 u22 22) u38 38),Z5861,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3619,(R (R Z6684 u44 44) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R Z7010 u70 70),(R u1 Z42 1)⟩,⟨Z1273,Z4706,(R (R Z7486 u85 85) u118 118),Z1273⟩,⟨Z2223,Z5469,Z2223,Z2223⟩,⟨(R u63 Z3036 63),Z6168,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z368,(R Z4122 u84 84),(R Z7115 u28 28),Z368⟩,⟨(R u94 Z1533 94),Z4849,(R Z7739 u118 118),(R u94 Z1533 94)⟩,⟨(R Z2397 u106 106),(R Z5654 u38 38),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3250 127),(R (R Z6322 u85 85) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4340,(R (R Z7222 u44 44) u82 82),(R u79 Z646 79)⟩,⟨Z1800,Z5110,(R (R Z7826 u44 44) u104 104),Z1800⟩,⟨(R u49 Z2597 49),Z5783,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3455,(R Z6596 u118 118),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4530,(R Z7333 u28 28),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,(R (R Z5233 u84 84) u124 124),Z2015,Z2015⟩,⟨(R u127 Z2847 127),(R Z5935 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3666,(R Z6891 u70 70),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3880,(R Z7033 u70 70),(R Z139 u68 68)⟩,⟨Z1318,Z4757,(R (R Z7613 u44 44) u104 104),Z1318⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5530 u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3124,(R Z6204 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),Z4166,Z7144,(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4867,Z7758,(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2477 u44 44),Z5713,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3268 63),(R Z6444 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4384,(R (R Z7250 u82 82) u104 104),(R u94 Z709 94)⟩,⟨(R u4 Z1831 4),(R Z5148 u38 38),(R Z7847 u44 44),(R u4 Z1831 4)⟩,⟨Z2652,(R Z5807 u38 38),Z2652,Z2652⟩,⟨Z3501,(R Z6631 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z940,Z4574,(R (R Z7378 u44 44) u104 104),Z940⟩,⟨Z2048,(R Z5263 u84 84),Z2048,Z2048⟩,⟨(R Z2885 u24 24),(R Z6066 u70 70),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3701,(R (R Z6911 u70 70) u82 82),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3970,(R (R Z7051 u82 82) u118 118),(R u1 Z211 1)⟩,⟨Z1375,(R Z4780 u84 84),(R (R Z7655 u28 28) u44 44),Z1375⟩,⟨Z2338,(R Z5553 u38 38),Z2338,Z2338⟩,⟨Z3175,(R (R Z6228 u82 82) u118 118),Z3175,Z3175⟩⟩,⟨⟨Z491,(R Z4204 u84 84),Z7162,Z491⟩,⟨Z1659,(R Z4892 u124 124),(R (R Z7780 u104 104) u118 118),Z1659⟩,⟨(R u49 Z2524 49),Z5731,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,Z6536,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z744 79),Z4438,(R Z7271 u82 82),(R u79 Z744 79)⟩,⟨Z1887,Z5168,Z1887,Z1887⟩,⟨(R (R Z2697 u84 84) u124 124),Z5829,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3560,(R Z6655 u44 44),Z3560,Z3560⟩⟩,⟨⟨Z1038,(R Z4608 u38 38),(R (R Z7416 u85 85) u104 104),Z1038⟩,⟨Z2109,(R (R Z5281 u38 38) u84 84),Z2109,Z2109⟩,⟨(R u113 Z2953 113),(R (R Z6094 u70 70) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3741,(R (R Z6938 u70 70) u85 85),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R Z6992 u70 70),(R u65 Z28 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4678,(R (R Z7463 u44 44) u85 85),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R u42 Z2157 42) u44 44),(R (R Z5308 u84 84) u124 124),(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨(R Z3013 u124 124),Z6147,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u79 Z334 79),Z4018,Z7097,(R u79 Z334 79)⟩,⟨(R Z1468 u30 30),Z4821,(R (R Z7681 u28 28) u44 44),(R Z1468 u30 30)⟩,⟨Z2376,(R Z5582 u124 124),Z2376,Z2376⟩,⟨(R u63 Z3232 63),Z6283,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u12 (R u4 Z567 4) 12),(R Z4240 u84 84),(R (R Z7189 u82 82) u85 85),(R u12 (R u4 Z567 4) 12)⟩,⟨(R Z1763 u106 106),(R (R Z5071 u84 84) u124 124),Z7807,(R Z1763 u106 106)⟩,⟨(R u49 Z2545 49),Z5763,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3392,Z6570,Z3392,Z3392⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4498,(R (R Z7292 u82 82) u118 118),(R u15 (R u12 Z765 12) 15)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5217 u84 84),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2806,(R Z5866 u124 124),Z2806,Z2806⟩,⟨Z3635,(R Z6695 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R (R (R Z7017 u44 44) u70 70) u104 104),(R u65 Z70 65)⟩,⟨Z1286,(R Z4714 u124 124),(R (R Z7571 u28 28) u104 104),Z1286⟩,⟨Z2235,(R Z5477 u38 38),Z2235,Z2235⟩,⟨(R u127 Z3061 127),(R (R Z6176 u82 82) u85 85),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4132,Z7129,(R u1 Z408 1)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z4854,(R Z7743 u44 44),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2401,(R Z5663 u38 38),Z2401,Z2401⟩,⟨(R u127 Z3254 127),(R Z6336 u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4352,(R (R Z7228 u28 28) u82 82),(R u79 Z660 79)⟩,⟨Z1813,Z5114,(R (R Z7830 u104 104) u118 118),Z1813⟩,⟨(R u49 Z2610 49),Z5787,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R Z6603 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4545 u124 124),(R Z7339 u28 28),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2024 u104 104),(R Z5244 u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2855,Z5951,Z2855,Z2855⟩,⟨Z3682,(R Z6895 u70 70),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z152 4) 12),Z3885,(R Z7037 u82 82),(R u12 (R u4 Z152 4) 12)⟩,⟨(R u94 Z1326 94),Z4763,(R Z7626 u44 44),(R u94 Z1326 94)⟩,⟨Z2304,Z5537,Z2304,Z2304⟩,⟨(R u63 Z3128 63),(R (R Z6208 u82 82) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u12 Z460 12),Z4174,(R Z7150 u118 118),(R u12 Z460 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4872 u38 38),(R Z7762 u44 44),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2493,(R Z5717 u38 38),Z2493,Z2493⟩,⟨(R u63 Z3272 63),(R Z6464 u28 28),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4402,(R Z7254 u82 82),(R Z719 u70 70)⟩,⟨Z1847,Z5154,(R Z7852 u118 118),Z1847⟩,⟨Z2665,(R Z5811 u38 38),Z2665,Z2665⟩,⟨Z3517,(R Z6638 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z963,Z4580,(R Z7382 u104 104),Z963⟩,⟨(R Z2052 u38 38),(R Z5267 u84 84),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2912,(R (R Z6073 u70 70) u104 104),Z2912,Z2912⟩,⟨Z3710,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z3982 u84 84),Z7058,(R (R Z244 u70 70) u85 85)⟩,⟨Z1382,Z4799,(R (R Z7660 u28 28) u104 104),Z1382⟩,⟨Z2343,(R (R Z5557 u38 38) u124 124),Z2343,Z2343⟩,⟨Z3188,(R Z6234 u85 85),Z3188,Z3188⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4211 u84 84),(R Z7166 u44 44),(R (R Z508 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4897,Z7786,(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),Z5744,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3323,(R Z6544 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z748 79),Z4456,(R (R Z7275 u82 82) u104 104),(R u79 Z748 79)⟩,⟨(R Z1896 u38 38),Z5178,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2705 49),(R Z5833 u124 124),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3575,Z6663,Z3575,Z3575⟩⟩,⟨⟨Z1142,(R (R Z4616 u38 38) u124 124),(R (R Z7426 u28 28) u85 85),Z1142⟩,⟨Z2128,(R Z5286 u84 84),Z2128,Z2128⟩,⟨Z2961,(R Z6103 u82 82),Z2961,Z2961⟩,⟨Z3756,(R (R Z6959 u28 28) u70 70),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37983 ok37983)
