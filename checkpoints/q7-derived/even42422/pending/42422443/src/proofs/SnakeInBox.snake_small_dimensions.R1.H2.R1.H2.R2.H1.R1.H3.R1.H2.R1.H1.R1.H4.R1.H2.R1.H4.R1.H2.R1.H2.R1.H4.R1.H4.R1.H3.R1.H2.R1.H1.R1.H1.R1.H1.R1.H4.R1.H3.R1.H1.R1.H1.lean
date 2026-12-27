import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s25087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119856431841296) (lf 57349) (lf 57349)) (node (lf 100616656707719) (lf 101164465455116) (lf 100616656707719) (lf 100616656707719)) (lf 117112149942421) (lf 1153058410315284664)) (node (node (lf 79791760605864921497911300) (lf 102265856147496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583686673) (lf 8117477200926966628372) (lf 7583686673) (lf 7583686673)) (lf 193520556802080) (lf 17249018081)) (node (node (lf 87970662170764) (lf 15033172044) (lf 87970662170764) (lf 87970662170764)) (node (lf 1414197357163462682) (lf 107763280150566) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 66527500754985) (lf 3522875)) (node (node (lf 10477894764999764770828) (lf 6567779555349635563528) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1044945627757707400) (lf 8117513256112264724548) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8255332403) (lf 3391869))) (node (node (node (lf 1597579) (lf 92366493253656) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 120955675049996) (lf 57727112241161) (lf 57727112241161)) (lf 135254360342726) (lf 16846250203)) (node (node (lf 5033385995) (lf 92366493548584) (lf 5033385995) (lf 5033385995)) (node (lf 8929061901273685835922) (lf 9003056024455457079316) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1876163) (lf 3375377)) (node (node (lf 1946361877) (lf 123159932829786) (lf 1946361877) (lf 1946361877)) (node (lf 581699) (lf 129753781469226) (lf 581699) (lf 581699)) (lf 136904835670185) (lf 3391821)) (node (node (lf 270359) (lf 8560054936911655288840) (lf 270359) (lf 270359)) (node (lf 42336231399437) (lf 1654858) (lf 42336231399437) (lf 42336231399437)) (lf 8121131093) (lf 10940022812))) (node (node (node (lf 10000343173) (lf 95665028186136) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160357) (lf 7231871355800711905300) (lf 128105521160357) (lf 128105521160357)) (lf 1126020867820175514) (lf 17249050869)) (node (node (lf 86321394720907) (lf 123156980039726) (lf 86321394720907) (lf 86321394720907)) (node (lf 11437512781245968695318) (lf 107763145932836) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 7852630117) (lf 3408159)) (node (node (lf 5838675991) (lf 8265096208204882935862) (lf 5838675991) (lf 5838675991)) (node (lf 8412670170696942895236) (lf 8560280139982768406578) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943787) (lf 3375457)) (node (node (lf 6509830173) (lf 1114120) (lf 6509830173) (lf 6509830173)) (node (lf 130855776895118) (lf 120960372670546) (lf 130855776895118) (lf 130855776895118)) (lf 8121147479) (lf 14631329882))) (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (node (lf 1053937981793255562) (lf 101165002326036) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 68725987057693) (lf 2105591)) (node (node (lf 9731956871) (lf 116560715481146) (lf 9731956871) (lf 9731956871)) (node (lf 8120639543) (lf 127554355527716) (lf 8120639543) (lf 8120639543)) (lf 9003074085041038983332) (lf 3178801)) (node (node (lf 1269787) (lf 5460866824533992112136) (lf 1269787) (lf 1269787)) (node (lf 8486466154191170060422) (lf 129754720993336) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584210991) (lf 3342701)) (node (node (lf 1466531) (lf 81373255860236) (lf 1466531) (lf 1466531)) (lf 8929206034056095482002) (lf 66528306077753) (lf 79169937670160)))) (node (node (node (node (lf 155659) (lf 138548129792016) (lf 155659) (lf 155659)) (node (lf 8486285992611741450374) (lf 107761535320076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 134705007206549) (lf 2056315)) (node (node (lf 92918464454789) (lf 116559507521576) (lf 92918464454789) (lf 92918464454789)) (node (lf 1369155862459121680) (lf 129752305074196) (lf 1369155862459121680) (lf 1369155862459121680)) (lf 17181712604) (lf 3187075)) (node (node (lf 10134659219) (lf 116562057658446) (lf 10134659219) (lf 10134659219)) (node (lf 16845856947) (lf 1359910) (lf 16845856947) (lf 16845856947)) (lf 62129453998121) (lf 3195205)) (node (node (lf 10478164980977407000588) (lf 90169080578056) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 50033081294923) (lf 129755526299716) (lf 50033081294923) (lf 50033081294923)) (lf 16443662515) (lf 3539325))) (node (node (node (lf 1089541) (lf 12482723864) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 120955675049996) (lf 31338833158153) (lf 31338833158153)) (lf 1108003719927611542) (lf 68727329366109)) (node (node (lf 11476770955) (lf 981877085260431400) (lf 11476770955) (lf 11476770955)) (node (lf 3422855189) (lf 93469494558756) (lf 3422855189) (lf 3422855189)) (lf 1892547) (lf 3408153)) (node (node (lf 5704458261) (lf 136354475212896) (lf 5704458261) (lf 5704458261)) (node (lf 1630403) (lf 8560118010396182773810) (lf 1630403) (lf 1630403)) (lf 1117020816129196200) (lf 3457359)) (node (node (lf 188431) (lf 8560090965708674318344) (lf 188431) (lf 188431)) (node (lf 59929625468997) (lf 120959835799626) (lf 59929625468997) (lf 59929625468997)) (lf 136905641320661) (lf 13087604776))) (node (node (node (lf 11074117765) (lf 1117009263874179096) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962468516) (lf 93468420816916) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 53332555817037) (lf 16980549869)) (node (node (lf 79174300680324) (lf 102266795671606) (lf 79174300680324) (lf 79174300680324)) (node (lf 135802102669491) (lf 8707745998485074772004) (lf 135802102669491) (lf 135802102669491)) (lf 7852564517) (lf 3178789)) (node (node (lf 12282159239) (lf 1116994970223247418) (lf 12282159239) (lf 12282159239)) (node (lf 56630151028807) (lf 9003074055346641010738) (lf 56630151028807) (lf 56630151028807)) (lf 1941613) (lf 3490145)) (node (node (lf 10805813393) (lf 120955406614536) (lf 10805813393) (lf 10805813393)) (node (lf 102158438020455122562727954) (lf 129757942218856) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16712130803) (lf 15033983072))) (node (node (node (lf 13355835527) (lf 138548935098396) (lf 13355835527) (lf 13355835527)) (node (lf 3154468903) (lf 7453367392674450538516) (lf 3154468903) (lf 3154468903)) (lf 68725718491165) (lf 2023663)) (node (node (lf 11745222791) (lf 12483166266) (lf 11745222791) (lf 11745222791)) (node (lf 8120639529) (lf 8707854084876131860516) (lf 8120639529) (lf 8120639529)) (lf 16040927463) (lf 3326257)) (node (node (lf 85232590957988797898440714) (lf 76974940848136) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 40136939708425) (lf 108864805060676) (lf 40136939708425) (lf 40136939708425)) (lf 16040911055) (lf 3482023)) (node (node (lf 92370051022980) (lf 7231862344203410636812) (lf 92370051022980) (lf 92370051022980)) (lf 51132995624981) (lf 13872496543863466164280) (lf 8264843985735028801552)))) (node (node (node (node (lf 1204357) (lf 1008885488885170192) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 9002893890470824935436) (lf 2751782949) (lf 2751782949)) (lf 1098999269653364884) (lf 8255135803)) (node (node (lf 756683911430455428) (lf 11275206696) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3959873587) (lf 9002956945263654748180) (lf 3959873587) (lf 3959873587)) (lf 17181712544) (lf 3285391)) (node (node (lf 12013723795) (lf 119860995244116) (lf 12013723795) (lf 12013723795)) (node (lf 1532061) (lf 134151559610406) (lf 1532061) (lf 1532061)) (lf 108807751488355205487591464) (lf 3293511)) (node (node (lf 10805813397) (lf 6567788562548890320904) (lf 10805813397) (lf 10805813397)) (node (lf 129207314768011) (lf 8707908145663846449220) (lf 129207314768011) (lf 129207314768011)) (lf 16846315699) (lf 3441023))) (node (node (node (lf 4630585349) (lf 14227767320) (lf 4630585349) (lf 4630585349)) (node (lf 7046766601) (lf 8707854071681992327180) (lf 7046766601) (lf 7046766601)) (lf 67626072629275) (lf 14020102025499227553884)) (node (node (lf 11476885643) (lf 9298275998224501112872) (lf 11476885643) (lf 11476885643)) (node (lf 7852204069) (lf 8560090981101837107236) (lf 7852204069) (lf 7852204069)) (lf 1925283) (lf 3522841)) (node (node (lf 85771907383428) (lf 138555109113976) (lf 85771907383428) (lf 85771907383428)) (node (lf 46734412161093) (lf 8707746006181656166450) (lf 46734412161093) (lf 46734412161093)) (lf 8255266891) (lf 3424597)) (node (node (lf 1319055) (lf 101164197019656) (lf 1319055) (lf 1319055)) (node (lf 12249124504285601103884) (lf 1900648) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 136905641205973) (lf 13087719478))) (node (node (node (lf 13221798021) (lf 92369446043676) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962452104) (lf 7453286327881157722132) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 51133398294557) (lf 1056891)) (node (node (lf 1171471) (lf 116560447045686) (lf 1171471) (lf 1171471)) (node (lf 828762948696850582) (lf 8560181053094384680996) (lf 828762948696850582) (lf 828762948696850582)) (lf 15638241477) (lf 3326245)) (node (node (lf 18143619751945) (lf 1135023662652096588) (lf 18143619751945) (lf 18143619751945)) (node (lf 98531217785703672605851654) (lf 108863999754296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 138554371817700) (lf 3195235)) (node (node (lf 15100813457) (lf 8707908112678497615880) (lf 15100813457) (lf 15100813457)) (node (lf 133605361361107) (lf 9003074078436385194076) (lf 133605361361107) (lf 133605361361107)) (lf 16577880279) (lf 1597552))) (node (node (node (lf 13745036271623) (lf 1116978477548535836) (lf 13745036271623) (lf 13745036271623)) (node (lf 131403384971407) (lf 8117450179329202356244) (lf 131403384971407) (lf 131403384971407)) (lf 121510733455517) (lf 8658067569)) (node (node (lf 1140973581) (lf 119860189937736) (lf 1140973581) (lf 1140973581)) (node (lf 16711622839) (lf 9003074047650059616292) (lf 16711622839) (lf 16711622839)) (lf 16040911047) (lf 3506485)) (node (node (lf 14698127515) (lf 6051198663690790535176) (lf 14698127515) (lf 14698127515)) (node (lf 1477237857281671176) (lf 8117477227315245695044) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 7584211053) (lf 3424633)) (node (node (lf 1368103) (lf 8707601870102859120652) (lf 1368103) (lf 1368103)) (lf 64327672045637) (lf 136905775554745) (lf 95667175669776)))) (node (node (node (node (lf 1204359) (lf 85767007469592) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 8117477196528920117260) (lf 3825541159) (lf 3825541159)) (lf 1761367) (lf 16980599003)) (node (node (lf 900812294115631236) (lf 8264925063722461151272) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 837769598262853778) (lf 134150351650836) (lf 837769598262853778) (lf 837769598262853778)) (lf 106994141370981130044981282) (lf 3326217)) (node (node (lf 14161436819) (lf 138552693194836) (lf 14161436819) (lf 14161436819)) (node (lf 1515681) (lf 7453367404769078444074) (lf 1515681) (lf 1515681)) (lf 128108608430249) (lf 3457353)) (node (node (lf 14832345237) (lf 8707610875103090622472) (lf 14832345237) (lf 14832345237)) (node (lf 1053962173196812426) (lf 127556637229126) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 8389566579) (lf 10939924496))) (node (node (node (lf 2483200005) (lf 917528) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335497) (lf 90169885884436) (lf 101716168335497) (lf 101716168335497)) (lf 121510733373595) (lf 16980599029)) (node (node (lf 9887797105876965343236) (lf 11677564974) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1387172460662915092) (lf 8117396144929766834212) (lf 1387172460662915092) (lf 1387172460662915092)) (lf 7315726437) (lf 3440925)) (node (node (lf 116558702747780) (lf 1116988373153480750) (lf 116558702747780) (lf 116558702747780)) (node (lf 125908377215173) (lf 134152364916786) (lf 125908377215173) (lf 125908377215173)) (lf 16846266603) (lf 3490135)) (node (node (lf 87971266216078) (lf 107761266884616) (lf 87971266216078) (lf 87971266216078)) (node (lf 1504262753983447054) (lf 129757136912476) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 1117027414004498644) (lf 1597516))) (node (node (node (lf 2617319431) (lf 100066027552796) (lf 2617319431) (lf 2617319431)) (node (lf 102816082649227) (lf 8560090972305744085012) (lf 102816082649227) (lf 102816082649227)) (lf 68725987057749) (lf 1007727)) (node (node (lf 5301723147) (lf 12214730806) (lf 5301723147) (lf 5301723147)) (node (lf 1107986125593821334) (lf 120957285662756) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15906676901) (lf 3309863)) (node (node (lf 10330428900450345598996) (lf 1135030259721961548) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 127008023060679) (lf 127555697705016) (lf 127008023060679) (lf 127008023060679)) (lf 138554371817700) (lf 3211625)) (node (node (lf 352291) (lf 6567707499954620760076) (lf 352291) (lf 352291)) (lf 133605092909203) (lf 9150697582724241866934) (lf 16644595832))) (node (node (node (lf 22541666230281) (lf 9150593952646429409308) (lf 22541666230281) (lf 22541666230281)) (node (lf 130853629149326) (lf 108861583835156) (lf 130853629149326) (lf 130853629149326)) (lf 1135030266232520860) (lf 8657969249)) (node (node (lf 79724190736521) (lf 138551887888456) (lf 79724190736521) (lf 79724190736521)) (node (lf 1531963) (lf 8560090982201348735014) (lf 1531963) (lf 1531963)) (lf 15503777959) (lf 3522871)) (node (node (lf 14698373275) (lf 8559955857719852957704) (lf 14698373275) (lf 14698373275)) (node (lf 128106595131529) (lf 127556503011396) (lf 128106595131529) (lf 128106595131529)) (lf 8657969257) (lf 3187075)) (node (node (lf 88859811120682653817520134) (lf 7231925394598193938444) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 12544308438262509879316) (lf 136905641238713) (lf 9664299024))))) (node (node (node (node (node (lf 90117) (lf 123154966773776) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 101164465455116) (lf 100617059360903) (lf 100617059360903)) (lf 134704470319253) (lf 1121531563521933496)) (node (node (lf 92918464454791) (lf 109962437656616) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583637521) (lf 8707773011286746021908) (lf 7583637521) (lf 7583637521)) (lf 1585337444088905760) (lf 2105593)) (node (node (lf 87970662170760) (lf 917580) (lf 87970662170760) (lf 87970662170760)) (node (lf 1414197357163397146) (lf 9002893904764476096550) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 66527500738633) (lf 3350935)) (node (node (lf 85837127537679366701088780) (lf 6789140484234552836104) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127556839325832) (lf 9002956971651933814852) (lf 127556839325832) (lf 127556839325832)) (lf 16577896691) (lf 3416479))) (node (node (node (lf 1335443) (lf 1134999473395925016) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 127552744914956) (lf 3825541157) (lf 3825541157)) (lf 118211594469526) (lf 16846250171)) (node (node (lf 5033517067) (lf 8265096200508301541416) (lf 5033517067) (lf 5033517067)) (node (lf 3825623077) (lf 9003074038853966594068) (lf 3825623077) (lf 3825623077)) (lf 1876131) (lf 3408145)) (node (node (lf 46731190542357) (lf 14630649946) (lf 46731190542357) (lf 46731190542357)) (node (lf 614467) (lf 101167015591986) (lf 614467) (lf 614467)) (lf 1117020816129425608) (lf 3359055)) (node (node (lf 270351) (lf 9002776794681489833992) (lf 270351) (lf 270351)) (node (lf 59929625469003) (lf 120959835799626) (lf 59929625469003) (lf 59929625469003)) (lf 8389566565) (lf 11274616867))) (node (node (node (lf 11074084997) (lf 100063074762776) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 91269397528596) (lf 128104447385737) (lf 128104447385737)) (lf 1126020317460381850) (lf 17249050861)) (node (node (lf 86321394720901) (lf 11677859886) (lf 86321394720901) (lf 86321394720901)) (node (lf 11437512781245968597014) (lf 107763145932836) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 7315693637) (lf 3440927)) (node (node (lf 5838921751) (lf 963870383332311094) (lf 5838921751) (lf 5838921751)) (node (lf 1026937276495052932) (lf 8707854092572713254962) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16846250187) (lf 3408225)) (node (node (lf 2214797329) (lf 127552476479496) (lf 2214797329) (lf 2214797329)) (node (lf 130855776862350) (lf 134154512400466) (lf 130855776862350) (lf 130855776862350)) (lf 8121147447) (lf 15033172003))) (node (node (node (lf 11208302727) (lf 123155772080156) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578863022218) (lf 8560117993903508357140) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 68725718556749) (lf 2105583)) (node (node (lf 11745239183) (lf 117660227125306) (lf 11745239183) (lf 11745239183)) (node (lf 31339772715033) (lf 129753378816036) (lf 31339772715033) (lf 31339772715033)) (lf 7047274567) (lf 3211569)) (node (node (lf 3959660571) (lf 6051162634893771505672) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 134152767569976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7449731119) (lf 3408241)) (node (node (lf 1351717) (lf 8559955859918876213260) (lf 1351717) (lf 1351717)) (lf 1744981) (lf 13872528070710259515496) (lf 1008885487810838544)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264925050528321617936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 107761535320076) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 134704470204565) (lf 8389615723)) (node (node (lf 110510650499205) (lf 117659019165736) (lf 110510650499205) (lf 110510650499205)) (node (lf 167133283991568) (lf 134150351650836) (lf 167133283991568) (lf 167133283991568)) (lf 15101296800) (lf 3195139)) (node (node (lf 10403094675) (lf 123159127523406) (lf 10403094675) (lf 10403094675)) (node (lf 12550758555) (lf 127554489745446) (lf 12550758555) (lf 12550758555)) (lf 66527500509225) (lf 3293509)) (node (node (lf 10478164982626875768844) (lf 8560027915313891016712) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 58829174317131) (lf 134153572876356) (lf 58829174317131) (lf 58829174317131)) (lf 16577880275) (lf 3359103))) (node (node (node (lf 872488965) (lf 13422362648) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 127552744914956) (lf 57727112224777) (lf 57727112224777)) (lf 51133398278219) (lf 114852675792889672658419804)) (node (node (lf 13624254603) (lf 1008898683024703528) (lf 13624254603) (lf 13624254603)) (node (lf 7852154917) (lf 97867541135396) (lf 7852154917) (lf 7852154917)) (lf 1892515) (lf 3424537)) (node (node (lf 5704491029) (lf 138553498501216) (lf 5704491029) (lf 5704491029)) (node (lf 1663171) (lf 8707691962986127622194) (lf 1663171) (lf 1663171)) (lf 1117020815994978472) (lf 3490127)) (node (node (lf 1288047087359016974) (lf 8707664918298619166728) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 51132458639373) (lf 8707854105766852788298) (lf 51132458639373) (lf 51132458639373)) (lf 139104664576213) (lf 11678277678))) (node (node (node (lf 13221601413) (lf 117655261069336) (lf 13221601413) (lf 13221601413)) (node (lf 1044928033423917192) (lf 93468420816916) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 68725987057755) (lf 16980549853)) (node (node (lf 85771571798154) (lf 109963377180726) (lf 85771571798154) (lf 85771571798154)) (node (lf 101717107859607) (lf 9002893903664964468772) (lf 101717107859607) (lf 101717107859607)) (lf 6778560549) (lf 3195173)) (node (node (lf 14429642887) (lf 981901273039798348) (lf 14429642887) (lf 14429642887)) (node (lf 43435608825863) (lf 7453367412465659838520) (lf 43435608825863) (lf 43435608825863)) (lf 68727060930637) (lf 3514795)) (node (node (lf 1319069) (lf 127552476479496) (lf 1319069) (lf 1319069)) (node (lf 120410953392339) (lf 134155988795496) (lf 120410953392339) (lf 120410953392339)) (lf 16712130791) (lf 917539))) (node (node (node (lf 11208417415) (lf 7822239228152575868956) (lf 11208417415) (lf 11208417415)) (node (lf 3154436111) (lf 107762072190996) (lf 3154436111) (lf 3154436111)) (lf 123709890978005) (lf 140754267586798)) (node (node (lf 13892968591) (lf 136351925076026) (lf 13892968591) (lf 13892968591)) (node (lf 8120639513) (lf 9003001990056021557284) (lf 8120639513) (lf 8120639513)) (lf 16577798375) (lf 3375413)) (node (node (lf 10537361555) (lf 8559919828922833928200) (lf 10537361555) (lf 10537361555)) (node (lf 57729259986953) (lf 108864805060676) (lf 57729259986953) (lf 57729259986953)) (lf 16040911023) (lf 3252619)) (node (node (lf 125355601207458) (lf 7453223273088327909388) (lf 125355601207458) (lf 125355601207458)) (lf 64327135158341) (lf 13872528070710259417144) (lf 92368640737296)))) (node (node (node (node (lf 1335429) (lf 9150593946049359642640) (lf 1335429) (lf 1335429)) (node (lf 31338833174565) (lf 108861046964236) (lf 31338833174565) (lf 31338833174565)) (lf 1098995421161226388) (lf 114248065300118170422165562)) (node (node (lf 900799099506311300) (lf 136350717116456) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3691405331) (lf 120956211920916) (lf 3691405331) (lf 3691405331)) (lf 843877) (lf 3178761)) (node (node (lf 14161207443) (lf 123159530176596) (lf 14161207443) (lf 14161207443)) (node (lf 2072763) (lf 9003001991155533185062) (lf 2072763) (lf 2072763)) (lf 108807751488355205353373736) (lf 3342663)) (node (node (lf 10805813389) (lf 91268592222216) (lf 10805813389) (lf 10805813389)) (node (lf 1053962173398212802) (lf 9003056050843736145988) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16309182643) (lf 3473791))) (node (node (node (lf 1409392645) (lf 14362001432) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335525) (lf 9003056020057410568204) (lf 101716168335525) (lf 101716168335525)) (lf 12765696388745191309338) (lf 14020088513050675347548)) (node (node (lf 13624500363) (lf 100067235512366) (lf 13624500363) (lf 13624500363)) (node (lf 7852204053) (lf 8707664933691781955620) (lf 7852204053) (lf 7852204053)) (lf 1990851) (lf 3244315)) (node (node (lf 116558702747794) (lf 1008901980485681198) (lf 116558702747794) (lf 116558702747794)) (node (lf 97926681079912863791333380) (lf 9002902918560800620594) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8255266859) (lf 3359063)) (node (node (lf 1269911) (lf 8560117987306438590472) (lf 1269911) (lf 1269911)) (node (lf 1695823) (lf 1933420) (lf 1695823) (lf 1695823)) (lf 139104664461525) (lf 13423108168))) (node (node (node (lf 7231862348606289805445) (lf 7822176177757792567324) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 97866467393556) (lf 1400875) (lf 1400875)) (lf 51133398229021) (lf 1056887)) (node (node (lf 3154255887) (lf 117659958689846) (lf 3154255887) (lf 3154255887)) (node (lf 1107986675685277862) (lf 8117477209723059650596) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 15638241445) (lf 3162407)) (node (node (lf 31337759285257) (lf 1008926169741606988) (lf 31337759285257) (lf 31337759285257)) (node (lf 98531217821732469624815622) (lf 108863999754296) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 138554371817700) (lf 3228003)) (node (node (lf 1843361) (lf 9003056017858387312648) (lf 1843361) (lf 1843361)) (node (lf 120410819158163) (lf 9003074085033454960744) (lf 120410819158163) (lf 120410819158163)) (lf 16577880247) (lf 16643981347))) (node (node (node (lf 40133852209159) (lf 7896161312436369653788) (lf 40133852209159) (lf 40133852209159)) (node (lf 131403384938639) (lf 8560172037099036901396) (lf 131403384938639) (lf 131403384938639)) (lf 139103322218709) (lf 8658067553)) (node (node (lf 1140973577) (lf 123158724870216) (lf 1140973577) (lf 1140973577)) (node (lf 136901614297257) (lf 93469628776486) (lf 136901614297257) (lf 136901614297257)) (lf 16040911015) (lf 3359031)) (node (node (lf 12550627475) (lf 6567707497755597504520) (lf 12550627475) (lf 12550627475)) (node (lf 128106595147973) (lf 8707773037675025088580) (lf 128106595147973) (lf 128106595147973)) (lf 7584211049) (lf 3449251)) (node (node (lf 30239724216359) (lf 9002749775282748817420) (lf 30239724216359) (lf 30239724216359)) (lf 51132995510293) (lf 136905775456441) (lf 100065222246416)))) (node (node (node (node (lf 1597575) (lf 1116978477548142616) (lf 1597575) (lf 1597575)) (node (lf 2751782921) (lf 8560199054298754662412) (lf 2751782921) (lf 2751782921)) (lf 1540295949585891350) (lf 16980598971)) (node (node (lf 1138699) (lf 7896026211044618059816) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322978) (lf 8560280123490093989908) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1892581) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 123159664394326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2105529) (lf 9002893906963499352106) (lf 2105529) (lf 2105529)) (lf 136904835899593) (lf 3490121)) (node (node (lf 14832345229) (lf 9002758780282980319240) (lf 14832345229) (lf 14832345229)) (node (lf 8634058124478159274122) (lf 129755660517446) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68727597867093) (lf 13087408144))) (node (node (node (lf 4630683653) (lf 16643981336) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160359) (lf 90169885884436) (lf 128105521160359) (lf 128105521160359)) (lf 1126020867820241098) (lf 16980599021)) (node (node (lf 9887797112474236461066) (lf 116559910174766) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1499191) (lf 8560118002699601379364) (lf 1499191) (lf 1499191)) (lf 7852597349) (lf 3490077)) (node (node (lf 1237015) (lf 7822257256844736544822) (lf 1237015) (lf 1237015)) (node (lf 117111478853765) (lf 127555295051826) (lf 117111478853765) (lf 117111478853765)) (lf 15906726091) (lf 3539287)) (node (node (lf 1318945) (lf 107761266884616) (lf 1318945) (lf 1318945)) (node (lf 131405532717255) (lf 129757942218856) (lf 131405532717255) (lf 131405532717255)) (lf 1135041812513980628) (lf 13825761358))) (node (node (node (lf 4764803079) (lf 109961632350236) (lf 4764803079) (lf 4764803079)) (node (lf 129205167055019) (lf 8707664924895688933396) (lf 129205167055019) (lf 129205167055019)) (lf 53332555767837) (lf 974959)) (node (node (lf 5301723143) (lf 136351656640566) (lf 5301723143) (lf 5301723143)) (node (lf 1515577) (lf 127554355527716) (lf 1515577) (lf 1515577)) (lf 16443547845) (lf 3162411)) (node (node (lf 10330428896601853558792) (lf 1135043453861691468) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8486466157489772093634) (lf 129754720993336) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16913375460) (lf 3309929)) (node (node (lf 1351843) (lf 7231790286609372577804) (lf 1351843) (lf 1351843)) (lf 8929206034056162730178) (lf 2039929) (lf 702640708586242064))) (node (node (node (lf 40133852274697) (lf 1116978477548830748) (lf 40133852274697) (lf 40133852274697)) (node (lf 130853629116558) (lf 108861583835156) (lf 130853629116558) (lf 130853629116558)) (lf 1135030266232471708) (lf 17249050873)) (node (node (lf 88520417976457) (lf 14227767372) (lf 88520417976457) (lf 88520417976457)) (node (lf 67623924949019) (lf 9002812839971183280166) (lf 67623924949019) (lf 67623924949019)) (lf 1908841) (lf 3359035)) (node (node (lf 1286173) (lf 8707529810309797806088) (lf 1286173) (lf 1286173)) (node (lf 127556839325892) (lf 129755526299716) (lf 127556839325892) (lf 127556839325892)) (lf 13577380161132323242088) (lf 3219847)) (node (node (lf 100617059377319) (lf 8707664920497642422284) (lf 100617059377319) (lf 100617059377319)) (lf 134705007206611) (lf 141303956185273) (lf 113259361976336))))) (node (node (node (node (node (lf 286725) (lf 9664593936) (lf 286725) (lf 286725)) (node (lf 6715398561535624495238) (lf 8707691942095406694412) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 134705007206597) (lf 1153058410315186360)) (node (node (lf 110510650499207) (lf 11274911784) (lf 110510650499207) (lf 110510650499207)) (node (lf 167128854757392) (lf 1212436) (lf 167128854757392) (lf 167128854757392)) (lf 1585337444088905760) (lf 2105569)) (node (node (lf 87970662154376) (lf 16643981388) (lf 87970662154376) (lf 87970662154376)) (node (lf 12550824107) (lf 108862791794726) (lf 12550824107) (lf 12550824107)) (lf 66528037642313) (lf 3547567)) (node (node (lf 10478164982626875818004) (lf 7231862342004387381256) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 127556839309448) (lf 120959433146436) (lf 127556839309448) (lf 127556839309448)) (lf 16846332147) (lf 3441021))) (node (node (node (lf 1597587) (lf 11677319192) (lf 1597587) (lf 1597587)) (node (lf 2751766537) (lf 129751768203276) (lf 2751766537) (lf 2751766537)) (lf 135254360342678) (lf 16846119099)) (node (node (lf 9597722763) (lf 954855487496159272) (lf 9597722763) (lf 9597722763)) (node (lf 3825623061) (lf 91270471270436) (lf 3825623061) (lf 3825623061)) (lf 1925351) (lf 3457297)) (node (node (lf 1677893637) (lf 136354072559706) (lf 1677893637) (lf 1677893637)) (node (lf 680003) (lf 101167015591986) (lf 680003) (lf 680003)) (lf 1117020816129425576) (lf 3408207)) (node (node (lf 221207) (lf 97865662087176) (lf 221207) (lf 221207)) (node (lf 51132458688525) (lf 127556905664586) (lf 51132458688525) (lf 51132458688525)) (lf 8389566549) (lf 11275624488))) (node (node (node (lf 13221568645) (lf 116553870311448) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160329) (lf 8560036929110215540756) (lf 128105521160329) (lf 128105521160329)) (lf 1810525) (lf 17249050845)) (node (node (lf 702640716170477700) (lf 136351119769646) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107957927) (lf 8117450188125295378468) (lf 101717107957927) (lf 101717107957927)) (lf 7315693605) (lf 3490079)) (node (node (lf 12282159251) (lf 1116992771199991862) (lf 12282159251) (lf 12282159251)) (node (lf 1630279) (lf 8707908135768241799218) (lf 1630279) (lf 1630279)) (lf 16846250155) (lf 3440993)) (node (node (lf 6509830169) (lf 129751499767816) (lf 6509830169) (lf 6509830169)) (node (lf 1728595) (lf 9003002015344788996178) (lf 1728595) (lf 1728595)) (lf 7986798647) (lf 15033720928))) (node (node (node (lf 13355786375) (lf 10469900316) (lf 13355786375) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 8707691946493453205524) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 51132995575837) (lf 2056439)) (node (node (lf 13892722831) (lf 119859250413626) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136281) (lf 134151425392676) (lf 66524279136281) (lf 66524279136281)) (lf 7047274535) (lf 3244337)) (node (node (lf 6107144219) (lf 7231754255613330292744) (lf 6107144219) (lf 6107144219)) (node (lf 1646665) (lf 9003002001051137835064) (lf 1646665) (lf 1646665)) (lf 16040943823) (lf 3441009)) (node (node (lf 10773348921001831055364) (lf 8707529812508821061644) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 51132995625029) (lf 113643749955258445950943288) (lf 79172353589264)))) (node (node (node (node (lf 1106053) (lf 819734304535265296) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 8117450174931155845132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1098999269653364932) (lf 8389615707)) (node (node (lf 110512261111941) (lf 119858042454056) (lf 110512261111941) (lf 110512261111941)) (node (lf 167133283942416) (lf 115458653700116) (lf 167133283942416) (lf 167133283942416)) (lf 140752589652128) (lf 3219847)) (node (node (lf 12013707411) (lf 13825343566) (lf 12013707411) (lf 12013707411)) (node (lf 16845856939) (lf 129753513033766) (lf 16845856939) (lf 16845856939)) (lf 108807456308923179341512744) (lf 3342661)) (node (node (lf 10537361557) (lf 8707601867903835865096) (lf 10537361557) (lf 10537361557)) (node (lf 99740291179273090748661770) (lf 8707854102468317904964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577880243) (lf 3383707))) (node (node (node (lf 1409359877) (lf 622616) (lf 1409359877) (lf 1409359877)) (node (lf 3825541129) (lf 129751768203276) (lf 3825541129) (lf 3825541129)) (lf 67626206978075) (lf 14020102025499227619436)) (node (node (lf 11476787339) (lf 1116985074618597416) (lf 11476787339) (lf 11476787339)) (node (lf 7852154901) (lf 97867541135396) (lf 7852154901) (lf 7852154901)) (lf 1990891) (lf 3473689)) (node (node (lf 117108525670547) (lf 16643981424) (lf 117108525670547) (lf 117108525670547)) (node (lf 1728707) (lf 107764085456946) (lf 1728707) (lf 1728707)) (lf 7315742795) (lf 3539279)) (node (node (lf 1319067) (lf 9002812823478508863496) (lf 1319067) (lf 1319067)) (node (lf 59928551661581) (lf 1720402) (lf 59928551661581) (lf 59928551661581)) (lf 139104933028069) (lf 13087653934))) (node (node (node (lf 11074183301) (lf 123152819290136) (lf 11074183301) (lf 11074183301)) (node (lf 8560118005452542083208) (lf 7231925398996240449556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 53332555816989) (lf 16980484317)) (node (node (lf 85771370446980) (lf 12214435894) (lf 85771370446980) (lf 85771370446980)) (node (lf 135802102669479) (lf 108862657576996) (lf 135802102669479) (lf 135802102669479)) (lf 15906709733) (lf 3227941)) (node (node (lf 14429905047) (lf 1008922871206674508) (lf 14429905047) (lf 14429905047)) (node (lf 56630687948871) (lf 107764488110136) (lf 56630687948871) (lf 56630687948871)) (lf 13429788193594314408036) (lf 3539297)) (node (node (lf 15100813469) (lf 129751499767816) (lf 15100813469) (lf 15100813469)) (node (lf 133605092925651) (lf 134156257230956) (lf 133605092925651) (lf 133605092925651)) (lf 16712130775) (lf 1335408))) (node (node (node (lf 13356032135) (lf 819740901605031964) (lf 13356032135) (lf 13356032135)) (node (lf 11142328842320922066958) (lf 7748515297854340235284) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 123709890977949) (lf 2105473)) (node (node (lf 7600842263877932630150) (lf 116561655005256) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279021593) (lf 8707908128071660404772) (lf 66524279021593) (lf 66524279021593)) (lf 15638257863) (lf 3391797)) (node (node (lf 10537361547) (lf 8707493781512778776584) (lf 10537361547) (lf 10537361547)) (node (lf 57729259970569) (lf 111063828348996) (lf 57729259970569) (lf 57729259970569)) (lf 16040714415) (lf 3375481)) (node (node (lf 1026913085091496068) (lf 90169349013516) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 46734814781461) (lf 13872528070710125199416) (lf 6715371526736136437776)))) (node (node (node (node (lf 1597573) (lf 1116971880479064080) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 111060070252556) (lf 22542605918217) (lf 22542605918217)) (lf 9003002017000365523092) (lf 16980599027)) (node (node (lf 900812293645844612) (lf 138549740404776) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 102816619585683) (lf 127553281785876) (lf 102816619585683) (lf 102816619585683)) (lf 876645) (lf 3211529)) (node (node (lf 12013756563) (lf 14227996756) (lf 12013756563) (lf 12013756563)) (node (lf 2072733) (lf 9003074048749571244070) (lf 2072733) (lf 2072733)) (lf 136904835915977) (lf 3375433)) (node (node (lf 10537312397) (lf 91268592222216) (lf 10537312397) (lf 10537312397)) (node (lf 981897982089117834) (lf 9003074065242245660740) (lf 981897982089117834) (lf 981897982089117834)) (lf 9224480056519836713138) (lf 3506559))) (node (node (node (lf 2483134469) (lf 14630469656) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 9003074034455920082956) (lf 92919941079177) (lf 92919941079177)) (lf 121510733439179) (lf 14020102025498824900700)) (node (node (lf 1155085) (lf 102266258800686) (lf 1155085) (lf 1155085)) (node (lf 7852040213) (lf 101166076067876) (lf 7852040213) (lf 7852040213)) (lf 8929278100447367282850) (lf 3375389)) (node (node (lf 116558232961156) (lf 8265096203806836424750) (lf 116558232961156) (lf 116558232961156)) (node (lf 97926681115941660810297348) (lf 1458226) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7181262891) (lf 3424599)) (node (node (lf 1269903) (lf 8707691939896383438856) (lf 1269903) (lf 1269903)) (node (lf 1504262753983479878) (lf 1998964) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 1135043461982863588) (lf 13423370312))) (node (node (node (lf 1105927) (lf 756690506821730332) (lf 1105927) (lf 1105927)) (node (lf 10994736874783047434250) (lf 97866467393556) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 68725718605853) (lf 1056879)) (node (node (lf 5301739535) (lf 119858981978166) (lf 5301739535) (lf 5301739535)) (node (lf 1107986675685277846) (lf 8707773020082839044132) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 16443613413) (lf 3211559)) (node (node (lf 84626873552489231146975240) (lf 1135026961187029068) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 118211393167559) (lf 8707773031077955321912) (lf 118211393167559) (lf 118211393167559)) (lf 15906717924) (lf 3260771)) (node (node (lf 303139) (lf 9003074032256896827400) (lf 303139) (lf 303139)) (lf 133605361377491) (lf 16577781975) (lf 16644333688))) (node (node (node (lf 13745036271621) (lf 8265096193911231774748) (lf 13745036271621) (lf 13745036271621)) (node (lf 96218677297294) (lf 8707745989688981749780) (lf 96218677297294) (lf 96218677297294)) (lf 123709890928797) (lf 8658034801)) (node (node (lf 1140957193) (lf 13422690376) (lf 1140957193) (lf 1140957193)) (node (lf 16711622825) (lf 7231925408891845099558) (lf 16711622825) (lf 16711622825)) (lf 16577781959) (lf 3424567)) (node (node (lf 14698111123) (lf 7231790284410349322248) (lf 14698111123) (lf 14698111123)) (node (lf 110514274869385) (lf 1605700) (lf 110514274869385) (lf 110514274869385)) (lf 7584194665) (lf 3473785)) (node (node (lf 88859811120685952419553314) (lf 91268860657676) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 64327672045589) (lf 141303956283625) (lf 102264245534736)))) (node (node (node (node (lf 1204363) (lf 11274616856) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 8707773006888699510796) (lf 7046766631) (lf 7046766631)) (lf 1540295949585793046) (lf 16846315739)) (node (node (lf 2885787659) (lf 819747498674798632) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 8707854076080038838292) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1925349) (lf 3293453)) (node (node (lf 1220629) (lf 14362214486) (lf 1220629) (lf 1220629)) (node (lf 17181376672) (lf 1392682) (lf 17181376672) (lf 17181376672)) (lf 136904835899561) (lf 3162443)) (node (node (lf 8117288054694580748428) (lf 7453250292487068925960) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 51132458688581) (lf 134153707094086) (lf 51132458688581) (lf 51132458688581)) (lf 8389599349) (lf 1335320))) (node (node (node (lf 4630814725) (lf 16912449560) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 8560027921910960783380) (lf 128104447402121) (lf 128104447402121)) (lf 990912328639266970) (lf 16980599005)) (node (node (lf 9887797112474035109892) (lf 117659421818926) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11437233557518980268054) (lf 8707691955289546227748) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7047258181) (lf 3522845)) (node (node (lf 1677910023) (lf 837769593765707830) (lf 1677910023) (lf 1677910023)) (node (lf 1026937276696404162) (lf 129754318340146) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 15906726059) (lf 3359067)) (node (node (lf 2214830105) (lf 9002893888271801679880) (lf 2214830105) (lf 2214830105)) (node (lf 130855776895174) (lf 134155988795496) (lf 130855776895174) (lf 130855776895174)) (lf 1135043461982748884) (lf 13826023502))) (node (node (node (lf 4765048839) (lf 10469605404) (lf 4765048839) (lf 4765048839)) (node (lf 837765199679471754) (lf 9002812830075578630164) (lf 837765199679471754) (lf 837765199679471754)) (lf 68725987057741) (lf 1720445434587955310)) (node (node (lf 5301985295) (lf 138550679928886) (lf 5301985295) (lf 5301985295)) (node (lf 3825655849) (lf 129753378816036) (lf 3825655849) (lf 3825655849)) (lf 16443547813) (lf 3195179)) (node (node (lf 10330428900450345598984) (lf 1008922872280514644) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 7896134315035445444742) (lf 134152767569976) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1957999) (lf 3342697)) (node (node (lf 1368227) (lf 7453151215494289850380) (lf 1368227) (lf 1368227)) (lf 8929188018558074372242) (lf 66528440295481) (lf 756683904919994384))) (node (node (node (lf 40134926016521) (lf 95668786282536) (lf 40134926016521) (lf 40134926016521)) (node (lf 3154452497) (lf 9002902902068126203924) (lf 3154452497) (lf 3154452497)) (lf 1843297) (lf 17249050849)) (node (node (lf 720655664502898824) (lf 14362001484) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1414162721943142426) (lf 101166210285606) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 66528037642343) (lf 3391803)) (node (node (lf 15944730714125) (lf 9002677715489687502856) (lf 15944730714125) (lf 15944730714125)) (node (lf 110514207752328) (lf 134153572876356) (lf 110514207752328) (lf 110514207752328)) (lf 1990771) (lf 3244411)) (node (node (lf 96218610196615) (lf 7231952416195958210572) (lf 96218610196615) (lf 96218610196615)) (lf 121510330785941) (lf 1153058410315284712) (lf 116557896908816))))) (node (node (node (node (node (lf 90119) (lf 136349106503696) (lf 90119) (lf 90119)) (node (lf 8486322024707362447522) (lf 7453367388276404027404) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 121510330671253) (lf 1153058410180968632)) (node (node (lf 110512261111943) (lf 113260972589096) (lf 110512261111943) (lf 110512261111943)) (node (lf 167133283991592) (lf 127553281785876) (lf 167133283991592) (lf 167133283991592)) (lf 193522637217824) (lf 3162371)) (node (node (lf 1812111379) (lf 16912449612) (lf 1812111379) (lf 1812111379)) (node (lf 12550824091) (lf 111061815083046) (lf 12550824091) (lf 12550824091)) (lf 66528037642281) (lf 3178821)) (node (node (lf 10478164982626875817996) (lf 90169080578056) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1663051) (lf 127556503011396) (lf 1663051) (lf 1663051)) (lf 16443662547) (lf 3506557))) (node (node (node (lf 7158066364012550996100) (lf 12214255640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 134149814779916) (lf 7046766629) (lf 7046766629)) (lf 135254360244374) (lf 2072701)) (node (node (lf 10403029131) (lf 963862686750916648) (lf 10403029131) (lf 10403029131)) (node (lf 7852204083) (lf 8560036937906308562980) (lf 7852204083) (lf 7852204083)) (lf 1990887) (lf 3375385)) (node (node (lf 46730922074117) (lf 15033303136) (lf 46730922074117) (lf 46730922074117)) (node (lf 1614019) (lf 8117396152626348228658) (lf 1614019) (lf 1614019)) (lf 1049465172316979368) (lf 3440975)) (node (node (lf 221199) (lf 97865662087176) (lf 221199) (lf 221199)) (node (lf 59928551710733) (lf 129755928952906) (lf 59928551710733) (lf 59928551710733)) (lf 139104933028083) (lf 11274838056))) (node (node (node (lf 10000375941) (lf 113257214492696) (lf 10000375941) (lf 10000375941)) (node (lf 828755251310133384) (lf 9002758786880050085908) (lf 828755251310133384) (lf 828755251310133384)) (lf 53332555817045) (lf 139104664527069)) (node (node (lf 702640716170477700) (lf 138550143057966) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101717107957911) (lf 8560172045895129923620) (lf 101717107957911) (lf 101717107957911)) (lf 7852564549) (lf 3522847)) (node (node (lf 14429642899) (lf 1135007169977909302) (lf 14429642899) (lf 14429642899)) (node (lf 47834058006599) (lf 9003056040948131495986) (lf 47834058006599) (lf 47834058006599)) (lf 15772246187) (lf 3473761)) (node (node (lf 6509830161) (lf 134149546344456) (lf 6509830161) (lf 6509830161)) (node (lf 50033618231379) (lf 134155183489116) (lf 50033618231379) (lf 50033618231379)) (lf 7986667575) (lf 15033172035))) (node (node (node (lf 11208351879) (lf 136349911810076) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 9002839851673342902292) (lf 1433647) (lf 1433647)) (lf 68725718556701) (lf 2056431)) (node (node (lf 11745222795) (lf 123157785346106) (lf 11745222795) (lf 11745222795)) (node (lf 3825541145) (lf 8560280132286187012132) (lf 3825541145) (lf 3825541145)) (lf 6912794663) (lf 3309873)) (node (node (lf 6107389979) (lf 76974940848136) (lf 6107389979) (lf 6107389979)) (node (lf 57729259987013) (lf 8707908139066776682552) (lf 57729259987013) (lf 57729259987013)) (lf 16040943791) (lf 3457393)) (node (node (lf 125905424130181) (lf 6567779557548658819084) (lf 125905424130181) (lf 125905424130181)) (lf 64327672045651) (lf 13872528070710259515448) (lf 85771570872336)))) (node (node (node (node (lf 1138821) (lf 9150539902853831098384) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 8707745985290935238668) (lf 1384489) (lf 1384489)) (lf 990909030104334484) (lf 8389615675)) (node (node (lf 110512261177481) (lf 123156577386536) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466419) (lf 8117513229723985657876) (lf 1466419) (lf 1466419)) (lf 140752589652128) (lf 3227907)) (node (node (lf 14161191059) (lf 136353267253326) (lf 14161191059) (lf 14161191059)) (node (lf 1126002723126591642) (lf 127554489745446) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 108807751456828358694338600) (lf 3162439)) (node (node (lf 10537361549) (lf 9002749773083725561864) (lf 10537361549) (lf 10537361549)) (node (lf 99740291233316286277107722) (lf 9003002007648207601732) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16846315731) (lf 3408255))) (node (node (node (lf 2483101701) (lf 13825064984) (lf 2483101701) (lf 2483101701)) (node (lf 7046897705) (lf 134149814779916) (lf 7046897705) (lf 7046897705)) (lf 50033349713947) (lf 14020102025499227619420)) (node (node (lf 13624270987) (lf 1134999473396514856) (lf 13624270987) (lf 13624270987)) (node (lf 3825508373) (lf 8117369123332002562084) (lf 3825508373) (lf 3825508373)) (lf 1925315) (lf 3490073)) (node (node (lf 117108525670533) (lf 16912449648) (lf 117108525670533) (lf 117108525670533)) (node (lf 1613893) (lf 8560172053591711318066) (lf 1613893) (lf 1613893)) (lf 7315742763) (lf 3277139)) (node (node (lf 1319063) (lf 101164197019656) (lf 1319063) (lf 1319063)) (node (lf 59929625468941) (lf 1802332) (lf 59929625468941) (lf 59929625468941)) (lf 139104933028053) (lf 12215148598))) (node (node (node (lf 13221666949) (lf 136347495825432) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468488) (lf 7305712375291212873748) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 68725718605909) (lf 9445872513900345131228)) (node (node (lf 85771571798148) (lf 113261912113206) (lf 85771571798148) (lf 85771571798148)) (node (lf 135801968418983) (lf 108862657576996) (lf 135801968418983) (lf 135801968418983)) (lf 16443580645) (lf 3309861)) (node (node (lf 963870385950048390) (lf 1117009263874179148) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 47834057990151) (lf 8707746009480191049784) (lf 47834057990151) (lf 47834057990151)) (lf 13429788191944845590604) (lf 3162467)) (node (node (lf 1319057) (lf 134149546344456) (lf 1319057) (lf 1319057)) (node (lf 118211795902611) (lf 9003056064037875679324) (lf 118211795902611) (lf 118211795902611)) (lf 16712130743) (lf 917571))) (node (node (node (lf 1122313) (lf 7822320292945868685340) (lf 1122313) (lf 1122313)) (node (lf 131403384971431) (lf 107762072190996) (lf 131403384971431) (lf 131403384971431)) (lf 139103053766869) (lf 8658067577)) (node (node (lf 1187857) (lf 117661166649416) (lf 1187857) (lf 1187857)) (node (lf 12416639145) (lf 9003056033251550101540) (lf 12416639145) (lf 12416639145)) (lf 15638257831) (lf 3424565)) (node (node (lf 12550643867) (lf 9002641686692668473352) (lf 12550643867) (lf 12550643867)) (node (lf 1477237857281687560) (lf 111063828348996) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 1076488969238724782) (lf 3408249)) (node (node (lf 125355399856260) (lf 90169349013516) (lf 125355399856260) (lf 125355399856260)) (lf 64327135158293) (lf 136905775554793) (lf 8264898028930557345808)))) (node (node (node (node (lf 1138823) (lf 10469212184) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 111060070252556) (lf 57727112241189) (lf 57727112241189)) (lf 1098999269653250196) (lf 16980599019)) (node (node (lf 900812294115631238) (lf 6715398561528040243240) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 133603213631667) (lf 129752305074196) (lf 133603213631667) (lf 133603213631667)) (lf 876647) (lf 3293449)) (node (node (lf 14161240211) (lf 136353669906516) (lf 14161240211) (lf 14161240211)) (node (lf 16912957596) (lf 101166478721066) (lf 16912957596) (lf 16912957596)) (lf 136904835915945) (lf 3424585)) (node (node (lf 121506572181645) (lf 8560036922513145774088) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053955576127045770) (lf 1622086) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2007157) (lf 3539327))) (node (node (node (lf 4630618117) (lf 15033171992) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 7231862348601457147924) (lf 128104447402149) (lf 128104447402149)) (lf 138003542139083) (lf 139105067245805)) (node (node (lf 42333143965709) (lf 109962840309806) (lf 42333143965709) (lf 42333143965709)) (node (lf 1387172460663029780) (lf 101166076067876) (lf 1387172460663029780) (lf 1387172460663029780)) (lf 1876069) (lf 3391773)) (node (node (lf 954848892909928580) (lf 9150593962542034059310) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97926681115943859833552900) (lf 129754318340146) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040960235) (lf 3473751)) (node (node (lf 1237135) (lf 7305793433487435923464) (lf 1237135) (lf 1237135)) (node (lf 1504262753983479822) (lf 127558113624156) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 1135043461982863572) (lf 1335372))) (node (node (node (lf 1006706695) (lf 95667980976156) (lf 1006706695) (lf 1006706695)) (node (lf 10994736881380117200906) (lf 8117369114535909539860) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 53332555767885) (lf 1007735)) (node (node (lf 3154239499) (lf 123157516910646) (lf 3154239499) (lf 3154239499)) (node (lf 1107986675685179542) (lf 1343524) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 15906676933) (lf 3227943)) (node (node (lf 10330320810210796666888) (lf 1117015860944044108) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 113812943986823) (lf 1507384) (lf 113812943986823) (lf 113812943986823)) (lf 16913375466) (lf 3178857)) (node (node (lf 319523) (lf 6051198665889813790732) (lf 319523) (lf 319523)) (lf 120410953375891) (lf 16577650871) (lf 16643981379))) (node (node (node (lf 40133852209157) (lf 9150539909450900865052) (lf 40133852209157) (lf 40133852209157)) (node (lf 130853629149350) (lf 9002893894868871446548) (lf 130853629149350) (lf 130853629149350)) (lf 139103322218653) (lf 8658034785)) (node (node (lf 10035172900632860393480) (lf 136352864600136) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 136351858475176) (lf 97867675353126) (lf 136351858475176) (lf 136351858475176)) (lf 16577781927) (lf 3506487)) (node (node (lf 12550627467) (lf 81372987424776) (lf 12550627467) (lf 12550627467)) (node (lf 128106595147913) (lf 120959433146436) (lf 128106595147913) (lf 128106595147913)) (lf 8657969261) (lf 3506553)) (node (node (lf 88859811084653856798556166) (lf 8560054939110678544396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 64327135043605) (lf 141303956283577) (lf 109960827043856)))) (node (node (node (node (lf 1335435) (lf 783718697226534936) (lf 1335435) (lf 1335435)) (node (lf 31338833174537) (lf 1146892) (lf 31338833174537) (lf 31338833174537)) (lf 135804116164807) (lf 16846315707)) (node (node (lf 5033271307) (lf 7822257249148155150376) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376418857106) (lf 9003001981259928535060) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1990885) (lf 3326221)) (node (node (lf 1677893651) (lf 136353804124246) (lf 1677893651) (lf 1677893651)) (node (lf 565315) (lf 127554758180906) (lf 565315) (lf 565315)) (lf 128108474212521) (lf 3244363)) (node (node (lf 270363) (lf 93467615510536) (lf 270363) (lf 270363)) (node (lf 59928551710789) (lf 127556637229126) (lf 59928551710789) (lf 59928551710789)) (lf 8121131109) (lf 1597464))) (node (node (node (lf 9463472261) (lf 1008901980485435416) (lf 9463472261) (lf 9463472261)) (node (lf 101716168319113) (lf 8707601874500905631764) (lf 101716168319113) (lf 101716168319113)) (lf 1126020867820241050) (lf 141304224719085)) (node (node (lf 9887797112474236461060) (lf 119858445107246) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11437512781245968695334) (lf 7453367401470543560740) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 7047258149) (lf 3359007)) (node (node (lf 3691192343) (lf 7896161326730020814902) (lf 3691192343) (lf 3691192343)) (node (lf 1026930679425286276) (lf 134152364916786) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040943819) (lf 3318163)) (node (node (lf 2214830097) (lf 108860778528776) (lf 2214830097) (lf 2214830097)) (node (lf 113813011087502) (lf 134156257230956) (lf 113813011087502) (lf 113813011087502)) (lf 2023543) (lf 14228676692))) (node (node (node (lf 9597689991) (lf 116558702215196) (lf 9597689991) (lf 9597689991)) (node (lf 1053944579064422562) (lf 101165002326036) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 53332555702301) (lf 2105595)) (node (node (lf 9731956875) (lf 12482871354) (lf 9731956875) (lf 9731956875)) (node (lf 3825655833) (lf 134151425392676) (lf 3825655833) (lf 3825655833)) (lf 15369543845) (lf 3359023)) (node (node (lf 10330428900450345582600) (lf 1135043453861691504) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8486430125394151096454) (lf 127555697705016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584211023) (lf 3244397)) (node (node (lf 1400995) (lf 81373255860236) (lf 1400995) (lf 1400995)) (lf 8929206032956583854226) (lf 70926621122665) (lf 9663873040))) (node (node (node (lf 40134926082057) (lf 100066832859176) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583686697) (lf 111060607123476) (lf 7583686697) (lf 7583686697)) (lf 193522637217884) (lf 2105597)) (node (node (lf 720655664502898824) (lf 14630469708) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1414197357163462698) (lf 101166210285606) (lf 1414197357163462698) (lf 1414197357163462698)) (lf 66527500755017) (lf 3440955)) (node (node (lf 51129237069837) (lf 6125057697579801018376) (lf 51129237069837) (lf 51129237069837)) (node (lf 1044945627757707400) (lf 115461874925636) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7852679251) (lf 3375485)) (node (node (lf 127005338443943) (lf 7453313345080875483148) (lf 127005338443943) (lf 127005338443943)) (lf 134704470319301) (lf 9445854497302812360888) (lf 117657408552976))))))
set_option maxRecDepth 524288 in
private def p25087 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7e3b5871e8dcb1dac372469b8ed61a6a371c77b0dc51afe3bc86be8d0f1de4343465d8f2619723aac7970cb91d4e3c7865c8ea31e5432e474f8f221972363c78b0cb9184e3be861289331d5424c46c58ea61262361c75109311afe3a7849883571b140d546b78d8e06aa359c6c303551a3e35f81aa82d31acc0b4400b8d1e002a345c68b00151a1e343800a8793070424287430f061adc0b181850f02183c31787410f1a1bec1568300871f0c8c1c74325864a0f22657c327195d323e11a8c8e941b074c5064c8783ba321a648c1df1921314627c8c5098e7076c6394cc5838e319a634c1cf18d130de1958c36984707346114bf783c22fda09cc1db027130fe1958c3e98370c8460d4bf1864e2fc20f4c1db03d107ae0ed81ea84bb077c12e426183be098212fc1df04bd0d061938340867f0c9c19f4343864e0d0a19ec32706790e6e195839a872b0cac1ca439386560e4a2dec1e10b790f6e19683da84170774105420783ba081a106c1dd0419098e0ef82628533078414c429d83c20a721f0c32d07c108160ee820486c30ca41b042a183c20a8214dc1e105350a7e0f0829e84cb077c132436386520d8a1afc32906bd0d6e194835a86bb0ca41ae439786560e5a1ccc32b07310f7e19683de99530ca46544c8183be320260fc1e1183d2f8e0ee8be28e5f013c3974cc3899e16d2660c10300ce082265fc1cf063932f60ac8cbb8e8a1aae3b986aa89e7081410584f304f132e62c982d8996f09d407480e301211b0636081aa996b11142064cb3899e1494658c4a70b691ce63a587388deb1dcc37a4caf89ae0d0a656c06300da0e02655c66b04e606e2654c06d09f20d8a653c0e901ce009a19ac31f06691236239848c951b2a341f783eb14dd2a3654683f716fd32960b1818497030fbc5c04ca38cee116c64d81c119431d340c286bd8e0a1af264fc16b004d32763a287718ee61dc264dc1c108b6120a64cc4ef0a49325e0318041012131b626f8c6c978b2a7c5c783ed1789325633086650c9d324e19683270825324619585470969323e0218c8d80c60242645c4f7190d322600c8090990f018c10544f789ee13cc33543dd865a043c1ee4c85865a0f7234bc73f0d2d320e0ee84ef040d32062a380b304c531fe337859d0c5d07be0ed84dd03dd31f613b8b6b8ad6159c25a425783b2027412b4a19941e2e1c1b58b6a941f0db41b48b9e941b1a1418e4a07940e283c506839f1461283e5038a19073a283a63dc36d097a0cd250ec1db04660b541064a198746281e50e8a190752281a63cc6650cbe18124e8c999043a274263bc6710c5d2e361d283a1171931c60ed8c708e171cfc3854c7589ba16d2639c04903d131c602481ee98df135432485b498db01443ac4b4f89f22d3a635c12b03091d8e3c087830ec531a6071810098cf19e42424c658db61b22631cc470cf619aa630c1d11881317e3428c5a8bf717cc2fd866a8147028c12a4c5d9202152c49541ed83b601340f64c5b83a6124262cc0e501fd2b2e56584c9098a2e52565cac909822b2a62bc4d30eb13156018833298a70ca403480eb06c531461628b4e989f2dd41d68a1e989b134c02487588dbf1e3436f4183890a060c625c74318931e0c35b4c478c2e185425a4c45889a23fa621c1cf1883038c08140cf8a7e15ba065c0cb001e033a104c1dd041130fe0558396969f07745a74c3d8d060bc418e4a15942a2dec61c8b6c942b28541d0839f144928565d383ad142930ee26785f90a4904160e7810498730e9c1cf8a0897b303ac5ec4c3781560e6261ac32904f60f04036836287a318741e8843e986726e44e283ad12cd30c66188b7b07562892618c3a9075e2822617ca2117720eb45bb4c2d899a30ae29d85548e931d2c3a44c29839e040a613c04717ba009a612c61102ce0c02611c47509193086312866a983f164c08c829c983b038c0e780fc9837139c02e83529833085460bc1d50d2b0204365877b0d2930560238130982704343034c1183a21a142484607808e065409846038c0e19843014c0f8e661e343534c0d84560752605c64d0aad3026030805f001a3014603c30b03711d7e3b5875e980b064c07d80c49807063c0dc4c01844e07525ffc2ab16c52ff62eb814d05a92fee07a89b097f3005c007809297ef1644312829e97eb175c0a6842497e717bc2fa866a97e3012c19f4bef828217040ae8bed8bd62fae357874b0eed2fa60d881af04f619a416b4be7827e170c16185eb0de61e343b64be58c3210fa09cc4d303d504ce09c80110265026605480c4812f0264006809697bf0cac5ef4be389de08ec165806b04152f865ee813097bf151c059839697bb042c08481b897b315b41e04b4b83c22d2a388c73f0e211c760ca80ce8e1f1de438e46898d121c3a3acc1db03d90016002800109ca07da397c32717b11b6e3bc86da8d231a44397468d8d1a1d625edc4df17ad1b563bd86d497b3136c20583428dbb1b543bd86dc8da71de43694bd783b607ba5aac7470d4b1da4352455b828e052c01345578ab612742ab4145829205140134b4f80da082a2dec10d0539020e0418089004d16de2de849f0b6d2d2e0868589053907960f28b55075a2d2a0f2c3a707422d3a0eac1d503c92f56033806b037100ae5ea8bd7005600bc4eb4bd797aa25c401a896097ab00b4019803912c5) (q (ReplayFast.packedGroup 6 0x3546b784868c4b035439b87330e521d041dc86551b6505e60bc8625087d371633d85af0c01355e3398d569b871a043004dc1838a01ec6894dbf81be0384013447588ea36f63408c549b77074c2454db98ce6112c2424db78d0212426dac1bf0e821d1c34786a502fa03da6d9c1c7090d36c62e38143058536be0e78dad85ea26ca6d5c31119f51e260a085c108351d4e23487888dfb1bf43a94da98a9620b26d3cc050c6926ce341831c9307260c11882251575260e4d9822713051d363a287470ee21d9c3a685ea9b4b1c04241474d8cb615ea37cc4871b3a1be43a64c278152077c6134da398ba249a6d0c1c102ca11346674d9f85ca2eaa6cec2e5027e170c1614d9b91e620dc49388d70a0a1da26ccc14d0851365e3068ce29b2b07140ae4d938b82179a5cfc347173d364609f814111a52eae09f8d8296e3281c39f8b71075a2eaa08bc117022606e26c7c1411b0536362a589309b1714241b74d89907a152c41c4d87879610826c2ccbb02a9360e33b8cfd838a33f26c0c00d002e03320b7c16f0371345603d8d1481d715b407583c29a97050c6a54d7f811e040a6bec53d04c135ee2c485b88a5705942288c6a8a5314a424d852a9af300fc0624d75879610925f3c14117ce121a079c163037e03cc0c080f101ea1acc355815481e71ae435a86ab0d1e03cc0aa4c099aea05d414c487190e230244964d7789aa16d26a6c56d1a9935d660f8d75053530261888c089a0315141314c09920a152c604845d08c624a46bb8916981319c46048685141a23ac6ac860f05de18c446d877f05221bec6128d011249302647589290c1e30226bbc685184521c64388806998b06140d28154946304840de81848f1f07043c74871925a19c431388710196155c48288670a9602dc0df883b0242279409984691462062c35d846b0f0e2494306863090e3219c4388d77120a152c05b81bf0ce224a46628c0919a61d143a18657034a1bd4624876b031618d446d82b3055a0b026bbcd591a8a356a4abc15d10f31abc37b487190e221e4234895690e3118422e8870879319cc1e44bf7853e2fdc2c9843e9aeb164421f4d5d88b235726b9c041012535c65c680929adf0edc6b6c7290e8d35ae0b5812d033935a61488c249acf11640e28d569aa7050c6a94d65980a31da6b1c2b70dda1aa26b0c10d0531357e0a684269abb31dc6028cc49ab70a044624d598506224a6abc4831aab30143174d538b8e0a4416087558df21d52671c67319c5354613d81fd04060bda6a7c32d065610f26a6c0eb04f5352e2e382c09a9300640984c8b99160602681cd030e4d351e35b872c9a8b0bbc18e86610cc634ea3c4c1630c1e1e240c34d438d561aca1e4c4610791350637d868f060204ec14782d49a7f1a343614d3d81ea062a69dc1fb04f606dc16b4d3987962fd260cc0eb18311a7e34f870c9a6f0b7c67f4d3580de07c427d824e995f012c6574d33808234c65c680909a5f06d40814d2783a2349a688c1c10246344464d4d2d9892061a695c33116e934a608681349a4f19f42484d2589ba07aa691c04309b22f5a690c14505ed347e13c8d1d8362124268dc7331a331d0424344778cfa11da68bc16b02da009a68ac13f02b9344e2438d119976057a687c3450771343634f87608b1b16343354d0b809a2f5a684c68d0d95341e1e5843f0cca109238cc7190e8d341634281cd091e066c6344d038e6a1072680c46d091d0c0e06881a7060533fe0e3807b19fb121c65d815c981319e46048cc499f709d413d856704c533e6326867d091133de6248743090133d6368870c886718441c4843299e7051416b42d1828a0b42678c34719df171c676c143083933ae070810299d30e5c50a47898c621af635e878899cf03940814ce580c60822671cc0909093386277820899bf13640f54cdd89f20d8207fc1b501fd336e324841699a707046694cd98cd2109a181c30304a609e266bc0e304f111de23b8c548eb3010c3ac4cd58b66193a669ccc51896061a668c0ab0199333e0c38c4b0909333630c84409997157c1a383b8999307442474cc78086315a645cc490d5131ee0e8849098ab07342474c2f868e0dba60cc56d04f130263188c058ed61d0a600c6c70e812f9e3478740971b017c03081b8943b13b43cbc4cd0a491e5600b80908f270d542134791808607a23c7c67308c2120a380c7010e991e3637d83008f1704642c9829e8f0702d40824781943a08223bec017181113ce0ee84f28ef7077464541838382060a3bcc02f18311dce33b84828ed30b945f3474b986230ba39fc3a717191cae0188c7a8a6b0c7c62a40a38a6a028a382c03f18090d4e25f8c0084ab076412a432186420d4a0fcc1d703f107d60eb81f483ef075c0fb438d86460e32199c31f06650cde18f833686a30c841a846b78e0a1ada380c7050e011be638286f88d631c1435841ab8e9606aa35dc74b0d751c6e3a5872a8e071d2c38d46af8e961aba374c7030dd11b4638186d08d3f1c0c34f46998e061a6234ec73f0d391d9e3b487668e531da439447198ed21c62398c7730e611bbe3b986ee8e6b1dcc39a47178ee61c5a3b5c7830f011c863c187208dfb1e0c37e46ed8f061bb2363c78d0d8d1a3e3c6868e8e7b1e3439e47338f1a1cca391c78d0e451bee3c686fa8de71e3437946138ed6184a0b4c76b02d1) (ReplayFast.packedGroup 6 0x3b844044ee389ba137c7428edf1dc624c42d0841712313b8e2ce88709dc316744034edf89ba2efa76dc64f162b066c06549d189a6126c63981e9001a010c18c8edb0412274458a4edb9db213743848c7303d2010c60e8edd1db63af418a8851103a04845444edd8506141c4034edb91261fac2ce8a3501ea275276cc4dd09a63b5e33186690bf93b5609080f2962b127424d856f10fa0a0462c87ea93a308c44e84693972a2c5451a89d5043a03d43494ed3855a38944d54ed19ca6121a767c14d1d9b07ec16b4ad38252217a562c2830fcd2afe24e849b01fe03f443b80e30add02fe2e185ea817702ec56283a3157d02ee1cf83a915a5000e05f800301753b2e1bb80651c653b2664e84869d8f16744964ec5875a240a761c8951d83152c4424ebf824220e275ec8950506202275dc4d317911d962bd85eb0ee21d9275cc0e304e93ade1c4888c9d6b1d1c759c7670af53ac607181c9020527ae4f58abf074e27a24f5c3ad073e27aa4f6cac1075a27b270dc1971c353abe2d285a112613ab6088829c8d2700c41b6805904421a4c0404eab828233f2709c06506bd1c3624e849b1d551c2602681e88e0f1db42f34699841e12dc5868add09ca137c11f8b7b138a00c41b6853500b21c1c38687090da61a643468e129d5709bc104801704c13aa613f88f498a7127c24d82c51c4a00641504c3598a630d2689c1c51a252f9e0e28be69aa303a46a84e3b8cde38ea6cbc44b1b2d359e3398d669a2b070c68a4c0d806a0752219c167086525962658ea884030524100472b805e303233ec03d12c90c7e33e848c83b30c7c39540a383b2028a754c03d06653a9e0d681b50201138e27184e516092c1e1b2850d09c613945838b0506ea2c041d083328a6b12f429a4ea589be31c2751c57511211df64c18223045e262a12ec09d0a5e095202fc0a900be018c3be8cfb04b93a865ee81369abf175c6af44eb89d213ac3354ddb89a2376a5f8c4d117e13a5e2388e969d3f170c1604e9d848e134c1274e9b8152029413c4e99890a35b41dc4e9787963a526d3c6790a96369c3c74e9582e210fa0e6c1cd09153a4e03f82e31b29374600c81471ba13a46278835e9d1f19a40a5842700d206e2100c20105ad2cce4e080f5143d283e0e480e1037126de4db8b33141e0dac5bc4b339d1e26e24dbcb33136d2d1e11f8096936f3a3c4db4b33941e2da2566c36715992a8627281f694fb29f415482b5167129f654582ab14a5293e52782ab055229f2527ca4f056a2cca52ccaa1168e0ad452c4aa185560aa45504e8f93860d9c4df4cc78486331a746c58d053d21de07281b89037206c09488769027116c54944518386071440943c7878e114454742b785220ada745c56509693a2606a855f077110e621c83989d0f02a41314e858cc6199c3274e838cf617f2612c1630cee070422684830e8a1d043a187710df631242f68c25055a0612740c1c1030939fe0e081869a3719dc6c947898cee071468d87889cfb1dc42f34e7b8b12387a73cc5890b69368633b8da09cef08fc04a4e75846631b2349c6d30d2539ce256849f0ab139c605482609cdb011c0ca8e6c9cdf0b1414d4e6d9cd20332735c20f18d939a600e81308ef301643bc4df19be20752733c10d0261399601a83528a6b0db429a422189ca016411081f6981b12fc6064e63897e0752730c53d04c5351e6a383b69cbf1a9c399841c9cbb010411c8e5b80c6025272cc5891caf043414f435180ba139c1a84e55838a19dc2418e53993a17aa728c141038a19cc727ccbd0905393624e82629c03126c70046878166151c1cd40db8b120a7a06cc0d901b61a1a725c4dd18e1392601e8cf5066d07be02681ee8dfb184437e8d689c8f09a40fb4e45821e0f82721c4d90eb1384e2868e1301010d76032835c9c83241c480844b11fd38fe33986349c73117471c4e3d83ba076c1244cdd80da337271dc4590b3638e63b98e37993a179a07fc1ad01fd38d602e81f6930313bc712497392e60aac156897092e725cc15a89809c6713b41af4e318a7a1552717c53b072d38b62a383989c5734240ea4e298556296a1c6cbf50539027e04f852d0719389e271836b00b60d4212bc52f04ad3896162820a9c47138c1b5850e9c2b38540ea4e218daa1a2a1c6c3a70719387e162829c9b33175c6cc4965806a00bc4b24e1d83ee0a2436bc6e50dad386e0238e19826e385e00e80cc9c2b1b5436546478c8e13542dd4e13850207da708c7710bd9383e36981f69c1b005c0644e0b8022382600e80c69c0f19342ac4e0589c61432701c1950199380625285509bff05046c98dfd97d605626fdc5511bf312b42da469f8d3e02f26fbc29b0532129c6fac019041937ce04e80b884cb151c05982649a7f34fc2874df19a1214326f7c0dd035537b627c806d041937ae00b80c69bd310d461b4de780ca0d826f2c045067d1d7e3af854c9bc7162414d4de189b231c205ec09d01791a6e34d86cc9bbf133c2dc432186d6138c02d83209bbb043c09a4ddb808a0de419f4dd9808a0d0a6ebc0630409375630786c699eb33d40ea4dd1894e0d7c6e84dd383be077413b4dd187b210a22c6c5910b190afe2e1829105c20afa6e7c60f0c612d7652f8b5d056a2ad26e6c5ab0b662daa6e5c6630921372664e85ec9b8f14f42a84d6f8b82050420e4655838e))) (q (ReplayFast.packedGroup 6 0x11ac6dd416982d22052779c0a71de535c6022809282ef2fe401f8ef317f200fc3828d7082db05b40bb831695ab2b244f883a115a93c1e334809505ee00645c68f291e0d3b6e01f8ede9cb7038c18c8e5b1db53cd61fd842480bf00fc646805e9e6708fc3c84f1d9c66003478e4c298ade039461440bb81762b54564839d15d1262e036820892ff25fc10e898a9dd701ac7754f318cce198c3348be319552fb62e18bed1a291d860738760931f25cc4c749d18cce198c4e84f2f8b423cb60948a989e57167471b8486986f19dc0e383b91ada121a438c1b5186e09d20b4c87112bd04962ce866f01aa070c2f387770eda1abc38d81ab1baa1b1c0ac815d076e041c050860d02420494038800b82d2002a794c307053d3c9e0e28f269a6f04fc69b4f278b8604fc33b84870e8a3c9635586f50ee23c925decbbd0aea2efa792ce9f02b20ab42f34f2382ca328a790c121078d3c7e5d8857517650c2e2b6830a9e3b03340824a87951215d454342b98252168415c4f1b8cc619a43024f1991b224b409f86631e2a05740ad8d95037a04a449388651846245278bcd5312393c562e186a70d5e1bcc3bb82c1052223a4189892f1e2719bc2ce85e69e23357c17b4d218cd2348401382d9022a21da787c00f002e025202fc03f0122017c65b4f0d95c23c2e10e8aa49e1301045f04f0780c6018416c4f058cee3c0e0e284869bd700346f54f018d263bfe1758ec49dfb26d417583369df70ab45594ef990060a0c4474ef79b1a241277ac88905061ff2779c18f01893ba6774827f05061fc238ec0470e393bc6412827f10393bbe09f8cfc83b3076456b4ed3893a126c7694e8f8fbe200c0e28ed098370a0403d88248e23003476f430b9d220d6c00b80e91d1e33ec18582748dbb1b740fb46d98db21c4460d4eed83ee1b5e36b82849db7025400b8b8d1db63ae2775c2cb04153ba63f5828110f93b8603d807f0fd5335666a88889dbf029c0c780cc9db70c2c67d4ed98dea36c2571cae30aea2b82762c7df1d770a044124e1d91660a043f94e1b8fee0a0445b4d5991060a0c3fb4acf93122b0c1b48ace8e2b0d1c617841d0e661c5238cc719090d339e0e8849d093631846734985805a261261bc30b016233ea58dc30b04c52c6633b8ed09627199c3318b1a948f03d468949b58fbe0a0c40e41d983b2134c5d8409b81360e5a4d1cbcb152a0ab459d499d833204ca3b0c0a904e91c260cd84168dd3048434cccbd090d184624381291979177e189829e8a9b0c4c44a43379ab2201a0ecc6110aea076441c84dd0aea134c33486630bfe24b47598337141a0c7449381cb0cee219429ac1211a250cde2ba88390cc6283418e8cbf124e06ec0e588050cee219407a81e78242121c3a287430d5631240ac81a503010766308857509ba137c24e84b70cce198c19b820f046608fc0f3831905ea0bbc49688390d3203bc4da828d0dd21d840ec89cf0b42167448a892f0a9a193c189852d0a5e11bc7438c37133907662ba828d0dd21d843ae86e70e16127425b86670cc614d42d0859d122a0764497854d0c9e0c4c296852f08de3a1c61b8b188a6b15d424e84b70bbe0db429a81d90a1a0ea41f1812909ca2c4c70d8a468d3315d441c88d909ba137c38486990aea199c3318d9f124e268c58dc5a10b3a24544e8892e934715d44b78ec513791a6646c8839093e382438e869912fa26b409082910e1b219418888e88e1315d4402883900f623d426984df07091a7e090818a8bbf2c0c27280591c3a099c1348e7116350cde2ba84dd09be1574384889103d231cc10e82310052010c76c892d063226d441c880504fa230c2b6890d066e177c2d0859d122a24bc18f8927120630e432a4337896e25bc4cd89bd12fa0eb4386812902420cdc34f89a28c23184475d4eb385d620e2704c6670cc6167476d892e957f06545f049999d661dd234cc29b053a0c4470446118c22266426e84d30cd2198c2ff8699125926d655f81b701f9266630889b5093613744cc823f093a0c64769cc4319cd323e072856e936b26d424d84dd1332201411f8ee6980324bc18a886493a311cc32749b59db224b426e8b151d0a3b7c2ce892e93331c2444881e9043a08c4006804313aa2664769897a8c2730fc5d346118cc6184465f84d309ba19a433185ff0af2184c4e88a0d063a06bc0e589b500de08d416b869910ce24a441d88db02420b7c68949b58cc61374269861313a219a42ff8e9d0d32201c349883b03f6236c16f89b501ea28124e8c6690cc617fc76e8893141a0c7444781af103a27440378c8f1b3e0b5c43f49d19dce1faa34ccb5b0bc22efa309c66303270c740c980ca8c23274411f8ee1020a274417782f5063208fc11982db0af213742ae8699088a184c3498ee70fe61f7c2e18bbf0b4216743fe880908e611bc189880310021fd40e284830c223002349cd5b100d184e26e84df093e099c3498ed50b3a3b9c3f9880906261fd414d8291166d14c629886130d893b56403883b11b63b9409f83150626219c76a88ea9dcf289407a89c48d33274411984df0d3130c6463828110111a6634c8c3117713b964988871100d3b864e882f506323b844e8831903ce08fc119849d09363b94673cce70add3b9624e8eb91d0e02a418880cc9dc724642ce89169dc327440f384dd0e3a2c547428edf1dc6) (q (ReplayFast.packedGroup 6 0x283418e8927035e072c41c8865024233144c8892f11b20c4c16a8e5714bd064e23380e9044a08441138223032621944028ee90ada24344e98927107204844f1892d14ba2bec329815f17d617a257dcca314bb165c58949e3824206fc17888d9027e055407986a70d5223a4379876b06260b0c15e892f0ca6195c1558af90c5d274e06a88390242264446c82f1125a19dc6894991837e04fc0aa86a70d5a1aac379868f0d4a1d1416180f70ca605fc24241939dd20894108822704460c4418a892f107223a430788050cc6070c4c88927032619cc2cb8d67122a16c44e9892c93232644496859d0cde308c48a812919452646178847511b2245409f82910b4a04a46b18154832720140e189270ce6064c4f1892c832723a40e5849f09360bc47a088d90536064a233c0e9044a088c33186691322119c5068b6915f61802233ca5d0b2e0a0c56282250422089c11189b50242119c3f982f1066e19d46514afb936a2b14141880316d219e468885b10ff92be62228dba94bb0a0c1138211158a089411189b50242119c3f982f116d20cdc33a8ca30b3a168475e89d10ff9119e0de8121027e055435386a90de61dac15e8db105860aac14887ff0cae1fd41898ebd18ee111422a846710021ff41e58178932303a414182250422089c111849f0cc60c4418a81cb0fea3af418e860f136a26442678a5d10062be41788d5c93530aa44d44af98fea199c33187f305360a4457c877b135129762cb8671038a359c3fe85b113a60cda4c8c0e9062a3af433882830cc6072c18e8311044a08441138223093e26d44c88a5d066e167457d8ca38bda1ddc357815f82be06840ad4afb8252308c3fe4a5d8fea0bc423a87f305361ff414885a5025226b457d8c9714b9264618a8ebd0ce2198c0e5831d06223ba440181c513220cdc4f1c59d13a7372424349918fea072c24f849b05e23d043f985bd0327063469982911c122642074c89103262b1407484cf0cc619a44e98a0d111e18144f149d38cd2274a4f1c89313c60c4c2d988811112291e0b1812b1945278e2cb8a471d79274e16d8ac50fd606fc40e81211b0a223c4f182f713a6224c2cb8ebd0ce216dc6ff888b029a3cd46dd49e3899e16c409989fb13c615d44f24d858fd6331475e83130b5a16cc44088931112058c6514cc5837e11843c78f4d0e8a1d0c07a86ab18923312669c1a50309064e0748891062a3af433183111102183c3f581cb063a20740c9888f19a6357661185b699a72074440860f093e0bc42d88d5d10fe0a6c4ce8889052204a4442854b14b5064e0e185971aae117444240e98cc6064c506831d0376072c3f5889110a203a44fdc0b71109064e0c9889093370aac4fd41938326266a523c4611b4e22124cdcac50fd606fc16d8669103a04844cd82f71126291c669859d0b423af44e8888899a7224c33a881d1bfe222c0a68a8b026636ec62ac3fd0849291e33a881d02421fac0df888f148e03a24cdcac5103a0c6416d82f110fe04fc6db881d02421fac079888106263af40df888f01d21e3c07a8d8483272244188831506323ba42b68663110e3af44408671032604740cc818d13363154447499b8c1e20743f582db1b82220c7908ee50b3a3d120c9c3151d7a19c440e8ee90ada0c4418c849f0cc6064c4cd8ee50b3a2a2c40e8129184622224cdc88105e211d443f829b11120a442d2812914b9064e440860f0fd6070c443888f1e823b942ce8d57088a112c7a281711119017e331805f032503a633386630fd6223c40e81211e9a3af4189864f11021114669405f83b23ba438e8f49044e0844112899b099e03a47a7805f10c9274e3258dba80bf017c4e988389e9f0c6424d818f1c12017c4cb40e9899e089410882270e3a0a0c0748ac500be26d44e9c12112f103a626d84cf06321c74250849f093a126c18a8311031e066c74389d30b6e382413a8a45132e03a407382a9007e009c57c8119081d382633386630cd23bac65549d38fea0bc43f9829b00be0a444d4499b9e92089410882271dd21c740f18f4f133621944e9892d1c12017c41c812112f9274e40281bf05b60bc446c805f107204fc090815512fa1a9c15586f30579266e18c871d093e0c540c7899b1dca38244e9499b831e0c4418c82f10536017c4b9899a9e9f3d241128211044e127c14180cb1dd20c640f183150622063c75e8f4f066e16744e9c05f1337274c798899a9e9f1fd438e82f10fe60a6c02f829112e626b27a4cf4911213d2e3bf862c9e933d2c77480cb0b2e0c54188818f03363af4440860f0ce215b44438f490fd535762cb85b118aa22246ae888e9e9722447a580ca99a7058c6694f4d88c21e3c625818a9e9706540cd818f06220c54774856d0fd6221c75e88810ce2183c7a083370b3a3d264da8f451e8f36ec4474f458386199c2ae86551aae0e1c225844111193d0e2ba85e49e83127c178829b14f93c8628d8ed696d32b1414189b5066e200c09086751a2507de5b48b011372016c27381f6958b2b144284ee99dd22244402827d118522a624d8f3f1e81215641088a710aa22a479088a49e83127424d856f06be03a413a4f3f931601b42b68e909e7b208417588ac9e773cec17582e110853cee4a282df109d2d665ad857516b1323618c8c8d012221c45c64c8f893a126c6348c8f02013ce602e8aa09e6f) (ReplayFast.packedGroup 6 0x1b2436686cb0db61b94346828501e22eec5ac8b210af202740518255092e14cc28785dd0ea21d2438d8487076e242a34dc51f041e08e45128035096e0754367870b0d921b4c133836517762c3479c8b9b06ea33a45bd80e712ca09d42bbcbdf1429026e24e849b0ade099c05c851f041e078c25b824b04de15dc2ba896b0d921b3436d86e5134227dc297809a8aef127424d856f04ce12dc4b681d50d9a1b94773828481af367446740b98cc6083c3348c7709f6133c28e8d710aee02e40378245047a283418e81af05ae035c2b686931c3a170c65b82810fbe0b9474740d78cc60c740d88bf9093a12dc24d856f1c26099c13a8cfb060a035c60686c90da62bf4136c2b105462ce206bca270562280205cc4b7041e31dc268867d03aa1b343728d710aee147427d866303c615746c2856d1c361a4c4b38cd5048e283418e81f1037630cc1428803090e1d0436f8c4f03aa1b3c34e869b0172035c1364c338502306c61988b899ab317c66a49678ada259c5048c1b06d235745094d85841e127424d856f04ce2ccc1424d7198ee133c6b88245177e0ac45ad4d71896e31dc268867d041e075436686e5093a126c4e28ee716f61fdc142836904ce2e6c2b78d5d877628543fc4c77841e12dc63b8bb31aba00d460686c90d9e1b6c369869d0aea2fe424e8d630ada098458f809d04ba0a0413480b916160eb40318d7116f1358e24e849b0ade384c1338b9904ba2c7c1378b13161535762ba8a2299d3127425b8b7b19d20cca63bc20f03c612dc1258d5d0aee15d44b586c90d9a1b6c3728a23134231dc70d49a184ce09bc142825d01ea26823b4c6750ed135760f1825105ea3b9c5dd87f70a0a201a632ce0f0d91286e00c809292d70754606802f12d5026e12e80a304aa026c50d496d805e00d44b64c038b3617b21a9cc0d18ca09720c7c05f03b20d4c0c7806f0cc6032c0e5831d166f2cdc41c4b5598be249a0c7c18f0a3e083c0f184b70936094412582db05de0bd40f88b55041a099c5b4c839100a236449682870386367409f86e30dee1b2c35781d5005e00e40aa435380be07640c784a106a6021c5b4818f06a6021c01f849d0936300c2b78663019603240e5801d014a02ac18e81b9077e0bbc1aa814e9807198c01f80cb0192072c3b0823906390d4e0c7851f041e078c24d825104960bbc5aa835304192d56006801700ce01ac062899f8396300a1a9c2670ada09bc1a9418f82ee063c05a820f03c612dc41c880511ea070c03d899f1186034c5db8251141a1474493892d0cee2d525dbc83900f62cde16d82ef05ea3c624cfc805016a1574133856d050e243437086e301aa1b6c36580f703aa1a840148723076e028c06480a9133d063e331849f166e15dc2ba80cb06220c540e5818f032a2c5418e8dad05de3bdc14d8bb70ada386c2478cd49a670a443fa4bb7893a199c3318c3f091e29f422084cf176e2e941d18e4099ab0b6c1778e1d0b863a3c1408c1b196f20946cf88c0993f233c46983471d1131de128824b13860bbc17a81f11836387434987690fbd2cde33180cb0622127c0e5831d05de0a6c0ca8a8905522cda4b2c03d12c91d7e3af86cc86a731dc1a98b2098ef127425b86138aea270c58f802f03aa1b2436d80a3187e2e921a9c49d138a2eec01783530d921b6c051861298a72dec1b48b9a96d300fc0538c9f1af12d560e3848716aa03da57ecafd16a22c4e2738e3495f720e403d89c082d706bc248405f80be05ac0e78c8e94bb0b6c17888d9107204fc7498cfd0d4e194c4f1c6f30585274e54a82a9167526b608a8f2893532f2451583ad170d259667a89648d3700d434d8df2800700d4001869b8d3607523c3c0c1031e1e1a0b5cc5f02d525f60668edf0152382475c416f833636ea0b5c05f039e07640b78225044602d424e849b02d6249c4be83150626219447481c10316058c73f86b90d5626a42b780e51da600fc76f81b9027620e409081549353198c0e7831510ca02d40c5831311d2058c73f8c490e86070424e8e87197e126c75c8e091dbe0034242820b0cee0bc4496497d82d6249c02f81d902de088c497867312fa21940e080b51d7e3d324bec1cf0942127424d855d06220304061818f11d21e1c307856f10ee05142ad8f1711b105ae02f81d902de089411380b504fe05ac18a831312fa215c46088b9116a19e40e0845f02c6333a4bec49d0cc6073c1898e87062a32fc24d878d1d7238246298edf008e26a44b9c1e312e625f415489ac9353133c4d4897882d705bc13f81d9044e017c24d855d02d6274c42b88c7118222e4338854b1d6a1e3a4e9c1cf09363b4c3c6c663039e32fc01f80cd1dbe02a47048cb682d70c44060818f033606543c388b5118e23040b588b88f0f073c3318cbf01c638246d545b383a2372a0c5c6670cc6111422d864f0b6624520b7c16f18be223a0c4c189033e062a233c59d0ce21ae435d87710f0e31fc31a86571e8505be05a81d9112205bc42886790382119c189888102c6333c3338663088a116c66a4467816a214444a81c1103a080e0908f4c832700e40ea416f86220c540cd8195110222544428f4702d7152c338860f08ba338c6e78a9d033e1dfc154878c81d305140b781b919f605ac101802680bf076402f846701d2089410882231dd215b424f86630cd2201448680d50326)))) (q (q (ReplayFast.packedGroup 6 0x27de35085db00de15742828a4f141207c458282490ada0b6c709815b13ed1a86331855d05de092418e81fb03762c143508e1a960b200c14088c08767017c1d98af399f2155a36cc6d916250ece3318cbf1b5e2bcc1778abf05b601bc1d9435786ae236a57ec6af0eee02fa57dc3150aad2bce3318cbf05de0b6c02f8549031615742828a0911ae170c36f4abf957e074c6e54abf850e017c26c84cd049607c412882f505de152455f88f700be1364266825105ea0a1c2a482db05de092c0f88abf159b201c49488db00f60d5a55fc55d149e19d46cd89571195293e35187f311ae070c350481b8242206a524c67308b2120a516c1ad087d289668183b894470d1c4b58a230e6e068c39483b893ef27dc56d4a23828225ac509cc0f02b928260e285b2940b04cc79749ff827e0d1c2e3841d0e6e1cec39486b11996068c0ae49fd94de29ec1b38a9493ef2b3456049bf8a0a2ec24b5c14112d5060e0d28182934326841188227130d26e609f8e9e93432b6c11289c2932719dc4ab496d827e1c4e090871292d70d1c2e0841c92cf1dac3b74957838a1be23b4c679090d1d9633c847e8ea3296451e4713837a322c0ac470f88be333a36fc6750ec91b3e2d085e68d4714143b446a18a0a16ca34fc87103711a766d580cc8d37314c4e24695808e2afa309c2a9057917762e182e50bd516ce33c8eb5090d035e48c845d11f5027e24387450e821bd439183b901ae243a04dc9cb0aea273202fc4a300be026c04f808f050f073c76941d99a86056204fc4a30136017c04f806f03b220e4143857985b636bc1778f1889c3051416a8439822a06e20ecc4a300be026c0ec82870316128c2d9809a87772fac0ae41d98946017c14382f50946026c2d984a3050e017c177809f050e0b6c03781d90aba056c41b883b104e19e428285c30bd61ddc3ba882d0e921c0c3b3847f06e20ea42bd415b82b60ece46d892906af04fc146c67919f9056e33a8505051a235c2e1813f0bd61ddc3b686af0de6056c15482c0851b07142438d130e8a0ad470841e583ca28144fe839f13fd027e04f828d050e128c59b805e851b027c251809b01de017c10781d9096e00bc0ea86cd0dca0a32143c4a3013607de3318cbe813f128c04d805f03b2198c082809f197d063e5cb836916e9027e04f823b041e127424d818f1852134425b82670ada1d847588f1d03ee26fc4dc8993007a385458941f7805e075436486d303ee0da45cb418f99ce062a04fc49d0936027c1338c2883170b6c4798daf05de20ac47b8f271195027e077849d093630a40f1824b041e127425b856d03fa09bc7488613177627145cd802f0e560dac02d86948137017c04f81d9031e026c402818b050d0d4e33b82f982ba09765f585e6831720e4037866304ba15b446180d305f2283418e8927039621940c580b71205062e0e180f70d461a9462487470f1e24bc0c5869e85f30b6c17782f511b224b47938b5484bb127424d856f05f2127424d856f04ce243441c81c30a3e083c25b825d047209bc0fd88d905be28041a98b1684bb01bc1b284b70aba15e41ab8035181a1b2436786cb0db61c2c346825d160e14342728bdf15e50d5e06a80f713ea1a8427287230a1a0ee43ab86d316250be6133851f041e28945dd80b91cc90a1e0ec805f031e026c04f851f03c6126c125825105b60a1c2b682ef05ea20e446c820d125a005c033835700d60be4793892685f312740e98dbb077e10e40dc4287896e076402f818f0136078c04f851f04a2092c0f8849d093615bc13381fb05b6083c17a8b6884af02e40ea409f83b2017c0c7809f0136198c334880511ea20e403d8287176e283418e8927035e095c28e823d125a0b5c6cf88d884af026c402856d0cc623d45db831d0396219441c81af093a0a1c5fc8261041e078c25b849b0cd20ecc1248063041a024c16a80110052010402281d509c21b2406d86db05f204844ef825714910ece40288f503c62edc1248063012601045ad82af15110d461348b0c850f026c599880483eb092c12881f105b60bbc17a88d9125a367409f89568147053416b409f83b2017c0c7809b013e1474496849d093615bc133820f096e028c12281f51d662802051c1d900be063c04d880515f623d204fc1d900be063c5d9809b100a23d4486849d093615bc133820f03c612dc57d8e130146092416d8a1f181a1b2436d86d31ac6201447a84e30aba20e404f8f391611027e06a8b05013e0ee2051c49b1c2623d424e856f04ce083c25b8239014607d660680b98d9a1b9414340a38cc619a45098a2314020d9c50484db0bfe289c2f0892c813f07d439386ab1a29026e05c851f0136027c2b68b590cc619a477f86050d25027e2b680a30766147c1b2820f096e08e45d985751616288c60686c90d121c3c1a8809f17320eec5d240a38766147c10781e3093e12dc24d825104960bbc106800d00320d5c14e83810672028c09a871300561b440ea40a389b60ce409a897314b2389c527409b8172147c107849d096e126c2b782670136028c2ba857904de288c60686c90db6097458f4579896e288c01a8c0d0d921b3c36d86d30e1609741b284b716162c7c5898bdf17322e941ba8c3906662de2051c09b093a126c2b782670172147c1b28663041e078c25b855d0d360924506831d04de06ec516803503aa) (q (ReplayFast.packedGroup 6 0x626091818896d3179c32b862a96b706f40908b379bfa179a577c45b03112b4e33b84868e0f37543834aab8de61bec15e826905fd27de65e84808307116c0e182eb0cee060c07a8d1083070484175867703061a624afc14d05b12526090878f08c21d143a186ab1892055c0d28e80928f089451e493d912a220443f888f1116183c3398d5291531f7c13e882482d3202413e88c680bf05a402f883890db050c20d405f93ee05a402f84d709aa21b418a83130c9a20dc4168817105219e40e0845f02c612143a18c491d0231ac08e8417106121b62ab805e8eab0484569416980be155c0b48cf900bd160646c8d9f125914c609f86ab0ee2057411880be87c3201446c892d112201e46cf41f592520b9446b4075838a19e424387410e461fac3d187a710fe195406a8e89027e367c4ab868f1626017434c8075020e0284710416987c2017c26684d503ea05a47748b070a623cec49689271e4e2362298ce1d0d262c1425bc2df1e4d06a63aa8e9e82d306a4493805f099a135433186690bfa017c1f081f503523cec25b8945027e14c418a81cb02d114c640a887b024203cc66289490626257a25bc4b71e4e203225bc549096e0c4418a8677038a3c9c243893d128e22a43a144b78cee3c9c36f886c835315b42c0805f09aa13340d48b0703ea0f842a4855d1252235c33a85c3096e0c4418a88e70d4224ac3078dd51e9512de40181c30ada152425b85308b03198c2c0805f09aa13340d48b0703ea0f842a489a291531dac45449a38cf20c7416d8ed51323071479384870fe61d0c3b586df10b20c4418a88c911ba22a62ce860f0c591b7e0e284870e86312409086991a26069407a81808b03017c26a84cd03522c1c0fa83e10a9212dc0dd81cb115214c62ae892911ae1f1c3e1890b1006218c27ec12101aa170c09f82eb0cea056436f81250d4e13f437987230d1e1b1c74f83b705f605942c08530915306a40e5805f09aa133458381f507c2136418c8251049201bc1bf81f111b6201c433890f05be03540908990835307d402f84cd09aa198c33481a911520c7229ac535113604a444441a980be133426a86630cd217f40d4489b911e19e424387450d56056409f8141113507d61f0805f099a13544d181f51dd20bbc555837f12592aae349837f85d62d5a0fac05f09aa13344d184d90ada0dfc0fa81a9112224b40e5805f124e19dc432812105ce13642668a599a26215603789a083eb0bbc0fd82488353072c0dd83e103ea017c26b84cd0a92157456283370cea2154447888702420bac2438d130e8a1d0403786ab0e4606a40ac49a38cc619a44c7c2f10bfd0dfe1f081f500be135c26c84cd09aa152424f8663063a30f46a2837f1122249c49683e100be136426684d5093e19dc16d89a100de323468980110082048440d829f062221921bfc663063a0b6c6a28c3d0ada157419b867510aa14d44478887090e1d143a086ab0e46263c40d811d1a26056403781a98352343c1bf498f8cc60c7416d8d450aba0b141638871037203441dc834506fe01bc646815f0022048414f83111589215614185071412200a29ac1c503861fba1f0c1cf03ea29643318cbf00be133426a8669115214d433181cf197e07d402f84d709b2133426a84a30942127c24e849b0cce0bc42ab8315062619344c7856f01ca3b4c64780850116339434a8d211dbe007405581b908820a7c0a683e1082a21544d182271e1914d60e781f50a6a29660478ed2949f234479389128a6b198c02f84cd09aa19a42fe85348ea329643a88a4f15dd206e53e8adf14720ab455545358cc6073c65f81f500be135c26c84cd09aa127424d82f70aae0c54326898f0ade03947698c8f01161a5476f81b9058e105c29a881b14fa28e229ac9a30a0e14d45424b1f9252247c33c8eaa931f2c7c621497392e6263a58fc0e300be073c2ab831509361e340804535823a0484094841710a50c2e31686570bcd07d64fb81f4850f3cfc18541f58a6a0a1c02f84d9099a13542a4849f163e2c1c331866911ea249c402892d038a01ec33b8d9f03ea2cdc24388d9063a1d0c10081af03961dac04982d510ca00442ef892f08c2167431a4b1f8a6a0a1c02f84d9099a025c4d088908a6b0a1c58f853496b324b446c8865027e3c540de8ab096ab193420b4b39824221b258fc663197e073c2bc806f1da514d602f8af30a6a017c26684d50cd2198c65f88a98bfa0bda29ac28711ea017c3318cbf05e20a1c16d8557062a2244493892d10ca01fc1d9c6770a690a1e02f8af3050e0ecc6ac8ee90ada025c02f84d709b2133424d89b713420d144548f3f06be09c400b8dab158a06f444788870fd619e42438b179ada3a2255fc0e30cc632fc3338e5b0ef6003c67d428780be133426a86690cc617f41434ab182420562143c28700be23dc579805f07660a1c2a4855d112624a42848a08949f0ab415a8ab08d43167449542878cc632fc2ed81cf0766127c1438f07007e323a1d9c05f09b2133426a8663157e01bc1d986a1149e2c1c62d88f7162e0b6c5664b178d2615b4331831d0396114622888071252236c48788670cf2121c09f80d50e8a36d43558156960f198c33482f50bfd293e331866905de09242ff81fb0d251a8624d805f0a92133426c84d7157e0ecc35089f795e6017a350c06f0d4227dc4798d9f1195) (ReplayFast.packedGroup 6 0x30743c388508e63207416d889305ee1cc46b1888a8e63071456987450e6a1aac2e08141083a360c0ac834f005a020237cc5a119450fe63aa88310256205a09ec13d00e2073c071856b18d234143c68102827b01c409e805f03d60fe441c8927122a04a439881290cc632fc16d856b02be1aa46348c49016a1e1c577886487f31e8c3318cbf07f20bc40e7805f03d6038c33386f9106e04a439887a90ef631a434a8a3b0422290a3d4c0e3039e307434a89768e63073c071806f044a307434a8a3a8df3198c65f82f1039e017c0f580e30ad619e42f486f90e861dac3988c3b18d22b5c5da8695056a2a123d3c06f18851cc602f879f0ad6159c3ce84b50cc619a42fe85970b4e20f422c8da91c7d1be60e780e30cd21be4398813b0372109c5a788708f47198c65f83f905e220c448988d10cf204fc37c479b8f0e31a237cc1c50cc632fc16d856b0df11b560e780e30da91d9620d8d4b078a0a3c2ca47318cc632fc16d856b038a364437cccfd0d3201bc3aa878718390fe63318cbf00be07ac2b5852505ee0fe416d86f9107624a4094867914b11be633181cf197e017c0f5856b0a0e2b841088b0f1c120b1459d82a9152a063409943f985b6245c28383f915c20b1458546d580de08941188c1d0d2a28f2356c5870b711a2e33a85070b4205fc3bb876f0e921abc37685e9106e04a42f6c2b9044a057a2f4c7690eca326c0e28459102e0c5441e43f99062244c48b81c50cee141c24387450ee205fc2cb8ee30ea209d618a8132827b198c03881cf197e0b6c07180ef04ce224440e888f11120a1433c81c50dce04a468986970d3201bc09d813d183a06e404080291dbd01c662f807082ff17b432985e880eb192c2db4071936a1ea43cd856d0cc619a44c181c507f201d42d485fd0c020b6c1788071023e09d46c88805121a01e406a815d18521a9c35686ab125e1a3c3528745062a03dc240817f10c909d60e2867905061fcc09f87ff0ed233f43a2821b1db1047e3338669079a14d42128595169e06dc0a38275060a0a62038c9b5130607142b6879b04ce157444888870fd61e8c3d3887f0cf2035409f86f91116226c2e38be70ed2195467e811f005a02843a280710d161cd437a86d51a22107237cc55d0cd20f3429a834506e632d474c407587f2260c6c2807487f326d44c181c50f3615ac02f86630cd235741fc85250e621be4402807913ee0c7430081cb0b4e21944a4892e93ef071416d82f111b204a409f89f71852116c60046f9936a357402f86630cd20a0c37c831d0c0206bc0e585a70b0e16242128ac50eaa04cc75e8a5503d61ffc22d8e51054628ea37cc2db05e21be409f87f28e6307142b6879b0cc6224444387eb0ed21d143a087430d561c8c6248e89068a300c44581410e620c740e588510246116c69e81569807198c3348421084e161c09d86010e630b6c39847a99ab223d23cdc5670ad6017c1f0853105061f343e88b6a8a631e6c3cc84b487c31e943d48b6a80eb26d42b3856b0ada017c2ae83370cee0f843d288870fd61ea403a86551b9a3a142378eb711090f860e2833715a61d143b8867705da0f846b882831dba1ffc2e085ea87c30cdc0e28ad30e8a19dc176853118060a0c1f04c038f361e646b687f280eb26d40e2856d066e2b4c3a087230cee159c2b5826700be157433487a51122221c3f587a9112a3a2425a83450a6a222c2e08dd511023bf43c483c5038a2b4c3a287710cce15743348d1b00ea165c14b85948a6b0f3421043f99b0a26d402f83f9062a07ac3aa8133152e2a5451d8575044e22421fcc9b51306357402f86630cd20fe42fe860505b60bc42dd81eb0b0e300c29a8d910df22014497807918511be60e286f8980710842128b4f02762e94398c1c511221be633c861087f326d40e283370cee2b4c3a2877107f21cc417686f9123a24bc2cd8d928e630cdc4da81c51122222c44a85c11dfa38ea1fcc1c50ada0cdc56987450ee219dc133855d07f20bb429886f911b22014486892f1abe035422c83451d311be675e8edd18050fe60e28ad30e821c8c3a287310cee106444888870fd6225474484590b360d1436c86f910fe36641e2812907f136162b3805f0aa935c6402891d00f2363a1f0c7cd0fa20f846b6c4b51ac70f345fa49b5936a20e24c1cef9124d14d6448853510390cde19b892c8efb1df411689829abb3bd448a4d43801a0832681c6731a05339e2ce867719cd348633b85c30bce1ddc3b687490e361bcc24381a303420ee4688cb13058531de3a285a118ed343e2e187069a07117423f4cf98b423b8a49ec6670aba24f474b888c99d3115c22c890699cf11fc66ac7450e861dc43b585e70cae31fa13ec7fd04fa22220b4c1691129333e056826092b716844ad4cc58eaa2a121b3cbb116ea0d9c5cb4cc1910e224c4b5888a996f058c7404c8f827e3a4a646c1c5027e27da645cc491d0128960a18a2498ef170c73e462f8c1a059431786bd0309316e23185a50c690c2e2ce830a944b0d1c2e38a2498a716746064c399312089c4e54c33827e30a24cbc2270422265a614c67319f917862f08bb097f306f45f74ba5974a2fe21b8c50b06e1303e1128ae0981b19bc22e81c51aae195c71c4bf995b62c2e1088b0a976f33946604ba5844e3c2a553c231043608945534b9b838a38ec2cd86571acd))) (q (q (ReplayFast.packedGroup 6 0x1c422b86630ada0f444158321031632fa1e8c18300be01c4280866908ae15b41e88429811e310a1e8c6750aba19a421483cd084a04ec0d98321105e209c3ef85c3038e03547448e990e5a1ca422286b70cba0f442168834885319d4190882f10621f7c58b85e8864319d40e284870e8a1d043b88723064210a4299c2e50a17255c6cf8d35017d10a619082db1e4d0c863f98e89119d060e33a805f00e2140433484570832083c13383450db2060c41b88d703ea14d42e18d9d12261bcc3b686ce830710641338071041e1b641a2805f0a0219a429a83450cea19a403884570832198c107856d04ce15740c180ef197e0a1416d86e10d121b4c190882f104e20c42d08d208643255c0e28ad311a21d142d081290ee205fc1908d12830719d4334807108ae198c0c1831d037606bc0e5848708521d0c1ea8c490a1620c440b852b1069142e4ab88d110b223540918f22830719d416d8183104e20c42e185e90b4238da0c1c67512ae07143f988d115a616840c1874510b21dc40e5817f0aea268a280c66908ae1064331820f0ace15ac2b682670aba142428586790a661afc28081c503e21b6456987410e463a241dc853101a232fc42a84b5002a062c75c808f183a02a434e46bf8f3a1e7c25a45338faa1f6425a450b8f761ef425a45098f8a1f2425a45018a022dac3d789570f3914063cf89570f61115e1778ece87df00fc04a43e18b8e050c33386690e6a1bd43b2428b838a048c65e8c9a850f115c481413d96be089c55b411f82821e246c983ef0d3101c602f856b00e20d9429386630cd204f465f81cf10aa0a1c145811f0f3e2dac0b68839103a14242b6882f05b6017c0f5856b06ca149c17b883b0a0219d441983470b822b442f582250eee1c0c617411f851615ac331813d039e01c41b2828710aa32fc02f85270cd2047c3e8873116d605b42b6890d05b6157417b892d0a02288c48e411f851615ac331813d039e01c41b2828700be07ac42a8cbf0a4e047c03f850b00e2017c09e8663197e21542b581cf06ca0a1c145811f00fe14240f5852705ee30e45d28ae1058a39744e9411f8ad60d9429386630cd20f840b682db0ada0bdc4498501023e19d44458cc106e31704399876d0bd50a2e331813d197e0b6c02f81eb0ad601c41b28527051620e444889150e6204a40af86af0eee0dc4496850b85e21e321b8c11f0b4205fa145c56b0cc604f4038836500be07ac65f852705160bc41b886bf00e2017c09e828b06e214243318cbf05e207ac2b583650a4e199c03f850b1cb62afc3bd804106221d54522821114790dc63318cbf05e215ac0e78365050e0b6c293856d0cd2207444383e110fe0dc44ff888b0842161c2fe43718ad6073c1b282870a4e0cf450c428b8cc604f40388cbf05b6017c07782670aba0a2c28486d5107620c42d0853302fe1ddc3818371066220b236ac5090cc632fc2b583650a4e01fc2858e5b007e31a2285c56b183a142c3c3875485172074142889311121b8c08f86750b421b2c145817f00ee1dbc3ba86ed0ece0ae42bd84c503a91afe418878d0a6704f402f81eb0ad601c41b2852700de1b5460e812b0f0e205a285c0e3039e307434a89788a03366419683cd16d50a2e09486f8827b01c44da8ee106ca025c4e0411f8a0a142c44840e9981e1e32038c07110aa038c0e78663197e15ac02f8669027a03a429387b516d6047c479828b02da220c47a882b0cc60b6c17b88f70a0e19d43d18c2311de2fe442d428b80e203a4441882b00be15ac29381eb00de1b5460e81210f0e216a08fc05f00e2215407487b516d615ac33181cf050e23d4293813d197e19a408f816d8b5217f208fc82b038a19e444182db05ee23dc2838ad30e8a1dc42f585c111de0f346cc40e980e2198c63d813d00e2215402f81eb0cc632fc2b580e90fa220e4448892716d60a2c17885a911b205b408f8c69123a1e1c432812111350a2e02f88550fa22dac2be826701de0a2c3708839038a22443e787cb0cc6073c65f82db03d6038c2b5855d0a4a0bdc49686770e621e8c5d2891d04de17040a08bef06a6365425d8501044e1a9c35f8aa90a661b1a398c8911072017c0f5856b00de1b5460e81210f0e2192074c13d00e2215433181cf00be07ac07186690e6203a43cf8b6b0f3616a42fe8c690d2a040c40d83790b26104a3cdc05f0ad6149441d8507176103a63318cbf01d20bc40b6885500be07ac2b5878d18761ea43e488d716d6047c48d889b02421e6c431489b8cc6073c65f82db01c6057c35386f318d236c434a821114751ea63318cbf0ad630ec42a82db0cf21ea408e8c9316d6047c6c88cfc90ab077c0ee8eb88f53071407181cf02be1ea4355837918d21d1434a8483088a105a3c6c6670cc630e43bd8ba482db198c0e7805f03d632fc2b5806f0436089460e878712fa00341058aa481d3198c0e78cbf05b6017c0f580e30ad6149417b88550f4630e4045878d0f8a1f24494891b0a0e19d45f78ae1037a08444318b0f062a03a40b68e088f1b21543318cbf05b619e40e2878d163e121c283874515c21dc415a817e8f4705346af8bf503720ca41e6887103ba2daa3c6c6790cc632fc16d8d128e6304f43318071197e0b6c077856b0ada099c02f881d111e221c14283e1038a19e437386970e6216a4178811f1b2233f434c806f0242) (ReplayFast.packedGroup 6 0x5ac212411f900a070c3e687d116d615b4486856b0cc61574334811f0b52050c48e81410316049c47a418b81aa0d1c31283b9083a1c8c3298d18828716a433186690296049e29085fc823f20140e187cd0fa22dac496867715a61d1408f891d0a02236417281f4823f15b4486880501aa15740e1892d15a61d0439183b9068a1f343e88b6b0cd214d2005c02d100a245408f8071070e00b441c802d125a01c4093800b1239049e01680a1038615b448680d500be1f343e88b6b00e2083c2b582670aba19a420c818b11b2049c0c588d9027e070c48680d506ca097468a8143125e1a9c1ea84770d1e248c0b28864824f04fc2e1834f07c224bc23b88650246056435386f30e46049a1f0c66f0b36179a1a7c7770eda1c6c379812787721b64161400b801624bc280810781420c545ac400b80be00b43e687d116d6002c03840a185b62832005c59b0cde17040a081c30ada243406a87cf0f96157428088d905ca07d46ff87270d661d3c0838123024e0ee41db80a10c1a183c1a7800a84bb19bc2cd845711b20b942e1825d1a29047e016891500be01c408f808111ea0f84481442d88b6048c2408cbb02ad047e49389150f9a1f445b588390ada243440280d50aba24b40e38677090e1d0439183b90e8a1dc4334842d123a3acc08f442d925a19dc402820f04ce10640c588d90b02255c03d86d88853005401080cc883729bc53d836912ed0f8619e8d2a870f074c6d643718aea2e221adcdcd13a10d3609f85c3037a068a1a5c08f18c10d262ae831108da20a437e883486430dc44b5429396c22d341d68a02851b0a340e181a2851b170c0d181290b4206f42f387e70ede0c4437682b70fe907d63b883e10b2e364a0d1c1290b422cda0c5c1fb029a32e45fa402d98be00b20adc13f038a0b7c374405783f6056c0a68e1305b2015c6cc41838b5218020adc0e303f6092c6388bd701fa003c0d78cfb052e0b6206cc1fb01b1052e1e68143884a10840a5835e81b3053416c8bf500af07841968593096900b6038820f0ad615b402f855d0cd21404016836500ae242c46b80d91b5e36b417a8803035e03542148427144a246a06cc83711ae04fc3e187c704ce24a40fa85050cea1a8c05f87770eda1abc381871b0de6345474f82850dc21b4c589829307720dbc03b80d880af00b41b280710a0215ac2b6805f0aba015c6d78dad05ea06bc2148143105e209c3ef80d519b2289441941439b5a06ec6d78679090e1d143a087350e46050c0ad87fb0fe633c43ff415b9b2219e467f82df193d050e6d6809f835e336202cc2df0fe5015e01683650cc601c42b5856d00be148c02b835b00b220bc41d88330a0a2e7a02cc5011b22016465f831d03962ec45cb850506d6114202cc67905b633fc14687a700b1015e2b5805f005a0d9433c80710a02198c10785670ada099c333855d0cd2027c16d8057105e20ec41385050b8602fc76887770eda068c0d081c70e361bcc1dc82c306960d24776409f863a06bc2164057838a19e41b284870e8a1dc4291850105b6015c02c8855013e04fc3d3828c813f0d943d888db096a14146e8817f0b2e16842ce88d111ba0f3418982990b2901664038f270fe5015e16d836501de01ec566815b0a0a2b6c5a389c2805b198c0388669005a0bd402b818b11e5015e03882f50cc619a433c8057031620aa02bc0710a0236b40e581ad0376159c2b5856d00be121c3a18c4900ae0b7c17a8daf00b20bec3fb408185ea0bea02ccdad05ea072c17d86df10b5015e6d786670aba232c3d787b1119e1fcc42c8521096a195458383870b52161c46884430a562352016c1830ada01c4280802d106e23cc48588d7123624a40fa8d91064220dc2ae81c30cea170c3e187c7024a24ac18a8863024237fc0ac859f0d5e13f43bb8575017d00b60c1856d00e21404331820f04ce157433c802d123e20ec48788db028207142e384870e8a1d0439a86f50d8e106c20e83c5069e0d3402b88071dda32fc16d8db080af199c2ae80d50caa1a3c1c3843102c2110c492402d8cf2060c2b680710a02198c10785670ad6099c02f855d028603bc65f828505b61b8437386d30d2e00b441788270d7e20cc69085970b3a0f8441e8745062a1da40e08816805b07146c88cfd0d3200b4040805700b6016404f41438cf2060c2b680710a0210bc333855d105e209c3ef88330286170c0e380d5090e19543a28741070e1cd4363868f083610c40b083c5088620d2217c679030615b403885010cc6071424387450ee217a418e81ad039614cc0e284870e863124333855d119e234c3f988590f1219541e2838708862354215842f024206122f4c0710a020b6c7938679038a121c3a2877111a617042f58575132114061778d4503f62fa20c1c56d00e215ac02f8669030636b417a81af05f610b621384299c260d7c00681fd07a32f5c12342fb8cc619a40c5c5210c09060e0c1866900e2115c331805f0a0223dc41d892911b619e40c583cd084a06bc18e82db08523b520c5c13f05be245c0e286108307176c02f80710a0219a422b856d0306062c41b88f31216235c0fa82fb064310a440142fb8b8604fc33a86670aba03540e18e890e4e1c9439687290dea1dc43b586b70cba3a7c0b082fb11ce0c44189886312561a840b285e5124215d41ea843f088a18d20c5c1830cd2)) (q (ReplayFast.packedGroup 6 0xa5e33a8663005a0c4418a8cbf05b6199c135c1c5090e3c9c3a288dd04d61dc42ce8e971a36234a135c8dd119223542ce860f0357112c6ab4161869e198c0168cbf05b605ac005805f02c22314494886711b6071409f8121085e0c4c47581630522114414b8597056e1bc437581ab0de609ac15e445182c611142378e81124a1ad437d8d68886319e40ad442f90ce04844948679126210662308288880722cc13f887e82c30d3c331802d039e32fc16d816b00160584460886311ae06f409f812108060c4c473816305223a7c37b86bb0d5e37bc0c08155121602d40378c58880705ac1a78663005a32fc0b088630242235c2e1813f037a19d416d86a1166d0d1e29b855282c3198c0168cbf05b60f541dc8663005a0c4c0e28675197e0b6c33381210512117c1a385971bfe05840b184031199058633a81210512113422288c911ca238c20183cb02c210fa1a3c663005a32fc16d867502420a24222805f0cce0d1a201cd9f12da01bc3c143b987aa19d41dc815b11b90f5679388588773071433a825c869f198c0168cbf05b605ac2ae834f062a0c441c5c38b076f24a448b893111d60ed62d2860f1acd0e2e33a835b0353239c46b892b0522183c09f85c303510d6e0e2835b1232035446e435b8b3a2e6c4688d0f11c10d3e331802d197e0b6c1a78929122e219c33c8070869f19d4331802d197e0b6c0b5834d038a0d3c42f80d510b10d3e331802d0cea32fc16d8071149d0d364898863069a235a06ac13f01a90d1e0a5864e866307740f082d2851b32740bf416b82d600b40058663197e050c16d8127051a07d418a818b1846002c2ce8151181a0b66442827f11710a360058663005a050c0938675197e017c16d816b0cd206f409083210b2e16d46ff8313051a053478884f113160b643c58bf48643002c331802d028632fc09081bd024e19d40e7805f05b619a41908151029627440c5859d151637fc146814d18aa123a190c121037a19d4005805f04ba062c1448445052f052c742428d917a09fc4454289837a120c3a287430d563124669815884bb11842ce822199aa120a0fac85104fe215a0c5c89504fe231a0b5c02d0016017c33181cf0286015c09380d902a216e409485a1151626742474151911e09fc460414b8a6e15520a1c2ef197d036633c8cbf05b6015c03880d9024f231413f889281b311f45cd868b112a0c544284071838a0484145845b193606946504057917609fc444402d8016199c331855d0cd23ba476280d91b5a0bd41c381bb035e072c17d8b0500e2386c33c84870e8a1d0c3a386ab18921d9c01681430282049c70e82d500ae162414b8b07062e13ec090857b02ae152460d864f0fea1114652412780163ba476280d91b5a0e1c58286790396056c03840578016198c7748ec5005a050c0a080d91b5a06ec1c38b0505ea0bec70d8679090e1d0439187450d56072c03881af00be199c33482d505ae078427b80570aca04840ab8c1b0fe21fec06e8cca805b002c3318ee91d8a03641c38b05005a0bd46d681cb00e206bc3348601084a371420183fb186211840908a9281b3002c34980d9005a002c3318126828722f414087fe824f283416d81d31d8a308c038848f037a0484222847308d630c4233818502ca22fc140880081b3002c3498ec5160a12dc06c8e1c823f15a474540d980163ba41778f0116ad01c642b82810fcd00b60058ee91d8a00b46d681cb0266331202bc531096a0a043d6402d801600b47748ec50d2619d402b8a0d05b60bbc70e813f0b860a3202bc00b0d2600b43318ee91d8a19a4582805700e23874177831d035e072c16a8589140901c676281c50cea049a02bc00b1d8a2c140e2802d0d2619d403880571b22047c70e40578016198c7748ec500be19a4177831d035e072c02b82d480e3002c349802d160a19d40e28071024e3872038c00b0cc63ba402f8669029a0bbc16a831d0396015e7808693005a2e6c61885df021a16e43aa85a114cd00b645d82810ff9002e02f826700e2083c016800b01de0a2437086e30da6015c6d787cd0fa22dac2be856d121a159c2b5855d0cd224b406c8927069623d42aa890306b624bc337814b123a20e41a387cf0f9602844b583210e6e140c27f87290d860e2c1da40d9907224b433b87cd0fa22dac0e280d9123a140446c82e503ea1d1456940d9838a24b433b87cd0fa22dac1338d6311b204fc17285c319fa050c4ab405780e2002c6d7802d00e2002c02b8839125a245448e866301b2041e63d892681b305042e081c50cee140446c82e50345015e0168839005a24b448a80710016017c3e687d116d6159c2b5856d0cd20364493834b11ea148c02b88d9031605ac0de8865141a15e40838151125e16dc481833d0b420cc42318b8f033229da0c5c92d0cde041c497416b8b8604fc01680a10346245206cc0d91259050e1108ed081b319dc0e280d911b2049e09f811f85ca03562e181a2801700b402f8071001620e440287cd0fa22dac2b6890d0ad6198c334811f124e035449685a90286370c2fe891d05e613ec290814111b223d42e3807b0e29035608f8927100a070c2b6890d01aa1f343e88b6b0ace198c2ae80a1024e24740a085c1184621942aa890301960d6c05b892f0cde140423488d9145207d423587270d661d3c4918431076d049e3318669079a) (ReplayFast.packedGroup 6 0x270421384e91c25028647a8805107236b40d782f500f6199c331866904020b5c27b856f019e14dc4e081770126011450a8902810301c40408daf020e0204038802d0fa21f3402f86630cd2073c05085690aca039425a8101020616a434a85fd06ee0de41df84131bd2105a050c00b005a230c44880710cc6020465f82f111b207cc02f81eb014109761c481651a8d028605084e91876320c2b78aa5162212b415582b515ee16f4521408180e2002c0408ee8820f00b441c891504ba002c01688c300e2198c65f8daf05b60bc444888d903e6041c09f8129038a056435386ab0de61d1416182bd0ca60a4464d870c84bb00b448a883900e2002c77488051b5a0e1c17a81cb124e219407482fb11e903a622d8123038601ec240842d0e86069464540d581ba2892050c0e904621e32038c25d00e200b4496407181aa198c0388c2301aa028406a8071005a002c33182b885a7129c256856e857324545068315062224bc67c88e90cde183c09482d31206118c63f87850d561bbc0af82b9056e089446c814311210b4e774880505de070c0b088d8857f242447d8389122101c606a866303a601c4246807101aa074c016866310ca24bc0de8121091e1114235892302ca18340c2c1850d7a31fa0b0c13f0b862cda038c0d5141a0b6c0168865122a06f4091816111220afc189890311d2119403886b90d561bbc2f642bf805a245409985b71e5d058616d816082930b541698149041103560168839005a035449642978ce6048420c40d5805a0354493426b836e040a06ac0d5005a09aa145c1b7020109ae3318cbf05b609ac4328315125e167413ecc0d120509ae3318cbf05b619dc090828902d3117c48140d9838a2b4c64e816881ab00b449680d5005a249a06ac0d501b105a633b850a81b300b406c883882a30f3421240d98cc60c740e5802d05d619dc40286df10c9035606a816906220c5416d86770016199c2ae815101b220f441482ef0c1e209c6a985c310661bf474b883482a30c4418a82db0cee199c0a882ef04d505a60b4825d805a20e20b4c2db005a05440b0c2ef16b1035606a8315062205841db883a82c3198c06a81cb063a0c4418a802d0016157449381610fbe20c441e8829038e116430785a11aad058633b82db06b60bbc0b08b9b02d1035601680d5125907d607a8948831704cc53040d581aa00b441c81330eaa0bac53040d5805a24b40a882ef05b6002c06a8803118220dc43188d70386034c090834d027e19bc0ac892b0d4e1a3c0b1831311cd035616d86770316205c42f8859038a03520c5c67705b6062c418882718ee326a0c5c2db0cee00b448a88d9027e0a2a0b0c27d117505460058ee881b322a440e40578cde0362016c02d0cc631ec02b41278cea16742a589990bc9015e093800b005a015c3318cbf02a20b6c333855d03160c541888161028620dc413883b107a20a433c85c30c1e1bf46a988351d2e20ca0c5c00b005a015c331815102c2050c41b8827104a205c41d8679038207d441e83131052058c24382910e8a1d0437a86fb031507d62ce84611b4e20b20c5c2bf04d20bf2093c00b005a015c331815100be049c0c58315068e16dc0b08143104e20c441e883b105a170c2d0867108c6152c1a48bd08317002c01680570cc6054402f818b062605840a188271062205c41d8133105220b42d0846502562a2c14880751af6295a0c5c00b005a015c0a88831102e20ec09985b70b4204ac5454127801600b402b8663197e054416d855d024e0c541888161028620dc4138831107a20ec41486790b8616843834127801600b402b8663197e05440938313106e20c440b883b148e20a20b0c00b00ae3bc20a8cdaf1de1049e16d8837102e20f441d867901b3070412e407182c631aa02bc02d0cc631ec00580710cc600b465f82f11b5e100c09f82db02a219e40e280d9062a0c440c5812700ae0b642a5845d1b2e338c49e860f04fe22d2093c1c50252116472740d9801601c40168daf02a201c4005802d1b5e19e43318cbf05b60bc4201813f03ea04840e2869880e3002c0168663197e0b6c03888c5024e050c46d813f01b20c54188893111d6241477b86710c1e0a44555877f0c62316c22e8917184624a206cc0710cc600b400581270286236c0e78867092210c449440718cc600b40e7800b02c2129c256856f01ca01c406c848f0336040206cc02d001601c43318311062a19d465f82db01b20c840a18297118224ac35088e71b46235c3078291027e18b4555877e864305440c58c5305b10366331802d06220c5465f82db0016157406c838a80e300b40e786630922198c016834f062632fc16d800b02c201c42d583210cea0ee409f8f2710c6239c0de81210522056443c8e9e8773235c42c81210512117c4664321805a002c3318143064207d2038c675197e0b6c06c834d07aa01c479388d0869f00b40e786630922002c0168663197e0d3c21785c3027e0b6c33a83b910c61a845ad442f85b60ee446b434f8cea32fc16d814302a207d40c581c504b906a60e28e3a81b3050c06c815082d72bf40ac416182c2198c63d802c82c3198c0168cbf05b605ac00586670aba0d3c0b08315062206a4462892911b624c44758679038a04fc30782911aa62aac48f87411d2e36e449241a98cc600b41888315197e0b6c2ae86750352))))) (q (q (q (ReplayFast.packedGroup 6 0x39406f839686b30ca41ac8147084a0f6425a47bd9d3603323ddcbb10a9e2c223dacc5f11551ece730825f015a09ea3d8ce9b0d291ebe117822315c102e65018b5f01722ada3d6c141142635ba3d4c5cd0c091e9e071827a8f471734212479f8a7a3a1a38bc7690e8a1c5c6c5407d8f3e01f43f5807f0fbd01f603e807b10391e7e44187f700f220aa3cec5d712bd1cb63968ca8886f150c21b83988dc31b8460c83948f37129c24f85228f27082c641806704f11e3626d85ba8f1307ec13d471b893a1c6a3c3c40500e91e162728d3e8f07117467142ff84a60bfa26cc4d904a11dfe26d83428a5719c4295477785e2173c3024149894a12b414f81488eeb1dd451346cf8d9e16944ad477596fa0eb45df44ab8a2e147425a44a38956128c29144c3898612f42638bd28edf0eb456e4767899a1cfc2a8476597662e841d38a1e8e9f3634496473f894a127429247378956128c29244b18962128c2a84731894a1274291472d97ea2d3a36ec5cf05a9153e272850c834306844f1433f8a5e153a028c051067d12560238e02864b15fc192409d813a12520bac17502351256396849509261b7412a472d83aa1ca436484970db60952115c4bf04561cac6848e228e5331940ea46ff8972089c2ba825686030b8414885c30c1e0c043b68f1286031bcc37d8300856f0adc37f44218b9a10822d8c129038a05622d4c5b10b5212d2393c1cf1afd1bbe01f86ee8e4b1734391c6830c091c6e25685ba8e33192422b422185d6088235ac4ed1bcd17561bd8dd90705156e33186610d6914d60078e6887230f2c29a8d87084619942ea81b30ab612d41c884428e2b073c0dc470f85ca2fb2386c61d0c4212d2383c0e507851c0e02783408d031a042444701894a155237ec0431ced11b603283750129073623681cc8df301941bd46f181f621da377c0ab004d1bb60548026867f137c19f438f8a5a0e3a375c05117b5177e2ef800b0b1907ce0e781f28dd3173c33546e1816638b2036c06d0dc11b9e5ea820c8ab312bc25085588dc313e41af46df861a340236cc58d05351b5654e8a75073a2a0a2c7c58f0b1619aa367c9510b3a253a05cce65044e02e2361c24102711afe277820a8d7b06f40df87e08b0b16142c1866a8d7704b40978ca68d7319cc22c85a50c1e355423f45cb8b96172425a46b78b9a17f235ac3550f2606dc1e146b38d0632fa350c5150d411a8e33c8db28d43146c623469f8cf6193a156c9d7055a279a34ec5a71d051a6627a866a8d2f13ac29146959ba6009c653806304f50ef64b3862c80d301a41de46938f661ed4013406986c201a41e045e1899a129429c85fb0a49174626585e08b2b15242ca41518ba20542347c2e5137114d62e885348147175c051468b89f2262a1d0cb8514520e845d446898022006404a45ed911e17b443f465d96ea0eac50f4655943e2e841d08b748ca713342aa463189ae3792315c1b3087d189633c8eb50909184644785ed903a367c44945e9954e265c4bf45e1898612f457645bd897e13142658b908b57004470b421593822b5c10a8b088b3f00e44ba459589862b2a0b0c2e502c1161e009801f0199160654783eb14e115f60b2844d1d0115e6265896480ef01dc0ae456f8246204a2b4c329064e0df215bc6ef056d159633b8f2a86033a7c0d2830088df11bc3274533838e14ca2aeca0716e21cfc1d783ab16e514ce05b870e8a632fec500412585d617040a0812483eb07140fa420380ba07e20fac1f504050eee0a083bb1b2503ce090813f05ca03ca295c54b1b9d142e52182691495140e140893489ff16dc54c44fd8bc22ed2274c1c715a512363b5862a810319dc04044738b3a05fa1b4cb7d173a0da44e34469838e2c62233c83f109a0a043f14465821e103222dc78b1cb2103a16bc31d035e0b5a0a9c9c102a62d5a22bc4d50aa110e6088843888a32a6c57382a9168106160de818483a30744072810086df1c641b7442f838a0d4a213c13f05791066278836288070e8453a43d59df628fa1dfc58905390d365718a8705520d321dcc02f182d0ede1e7842487170bac02b436b93822e5c1b58bb08713274c570435b97160aac596434f839e21da1a6cb3b0aea2cf20c7c18f13810d264e08b7506da2ec20a9c153150909ae0d7826a868f14fc1cb40a5814e02940dc432180960312137c26f04e21a7a0c1c183199e301a183c115060e0a6217ec2911a950bee0e08f4c85b306b469742b986da25a2145c1c505d6068a0c2c1210309041e172810684bb06bc1454221824206f4337859d02c107ce0728d7e830b183422a81650309068e2ce86770441060e2a0825e82ef0bac0d1416d8b8205046fe85ea80c301840a741078cde06f4091859b02c103762828bc881b311cc6dd40d58382058c3b4870105f902660248098819f0b9406c40a1827e170c792408195a617047294071958a2192016cad704222c22005c071014236bc050802d010223d408388390fa21f3400588c300e2017c3318669112232fc067890d0ad21594293816d0969033e17888d903e604fc03f81cf0cc6157406e8a5d124e11d4247890310ca11ac0de825d124502860168081020e1f443e6800b00e2017c33186691dd20bd405085690aca060c25a40a191ea201441c8dad035e0bd403d88c30cc61574334890d0142236406a891d0c0a) (q (ReplayFast.packedGroup 6 0x58c51844bd839626ca1f5c39f17450f7e5758aaf054e2ae21b7cbc1170a0fac5e3435d82e2353a08ac0db0f1604545f2425585e2173c16a81af1879001e4f58ad48003001c0008096800f0004003806507de31a20e8c1cf1879001e0008007012d04262c783de800f00040e88007021201bc1a288831122224c40e81c506dd04260008065012a010c12a810883a300040328095008609543458ba5000201941f7835d03a2223a1aec88f000201941af84f5094e0d74003800b0d121a2c3428a0d0cd60bdc3ce8309053d119e3308cbe86df19e4282836e87832dd45da83f715090ede473830111ad0e6e1ec8a1484ab001c0008528832f22e4442827f120504263458ba4800f1a2c00080650d06073c65f809507de3c3c37e80451d4e097443b8ecb04aa0d741af8e910bfa1e8c24d84a5094e19ac31c85bb1aea0fec1cd85510aba2e944424001832e0424003800106ee019418a8ee90116073c3248e830cd2095407283c119a204021a7c6491d050d1e3f7828111310cce29b85390cd50b4609f82e51b29001e16880070f222242168c00705a20ccc19ac0e3001609ea199c2d1000e1e44000806f068a3bc462f888f038a155c449800b039e19fc31d831d05b60bdc3d6866b0bae222a168c1971dd1072640f82810fb9065e00380010212002c0bac27706261eca0b9c4cb0669001e0848065000e02440088c970002390c0b98649103505ce33f85de8213155c00040d396d612d429e8278800f0ca403281dd0116023c5a7868b01c602e400381cf197e31a43318cd119ae2f643ad872c8173345c0e481b9020203040a2405f8b9e3712003c001011e1a2c07184f91dd6001c00e800b19ae39840b98714804714dc29e8cd6800f023c345808b00ca0774194805e80030194194802301a60004045800700bf009c0058e9b18d1001e00e80070002023c06980b900be13e46288eeb021205d439686e117b10426069800101c6073c08b405f81a60004071805e800f034c00080e3011e02e40328007021e0434084810b032e09ec278834e832f023c39686f118d1001e069800101c6023c04580b9004601941948007026213e47758d17039206e2002cd4d068e12f2000c0d304ce02e41bb837505a210741b283b7041e08e40038f1f000a000456b8bb106662c0453584e5007237c2000c37506ee0d94000400581a6099c1bb837505a210741b2819712ca2c045bc84e5000a14320cbc2d115ad000620e800115822b744f68e0b032e0ea456c40018f761d5c3ae86d30da20754000803d16022a845bc43b780ca024401480d304ce0b441bb8bb315ae1bfc5d84359893a37e20aec6df063619aa02fc0d3004601940038d4d04f619a420c856700be0d62069c3771e3e02e4270879101a62084285856f113a0b6c1a2806f02ba16f4453415d817213843c880d30ade001c0a3882102ba22b421a83b7021e22940948a8482bb176c17b40d381720d14047815d0ba2212c42087e506aa034c62f82f5108e119c4278563186d174605c82f518be15bc037892d11b2367c493415d81720bd40ae45bd8b8e05045098cec82bb023c2b780b905b60d14037815d109e1f9442185c118be119c67687330e8213a20aec1410b7a1eb44a285c702b916f60e281c318be20422b7c0b905de02e427080070ade1e4416d834500de2084453850b05e21eb4456456f8f3a04645fa450b838a1ed2270c2390d1512f65ef8276879f0f3c21a402383ba008c0034435828e1e8a1dbc5cd076d10762de85d1159212e456343db8b4e16b425a40b985a20dd41bb8065065202e40468e3d049213e420e86031b5a1a0c0d887770c0a37b433485cd0b9230d413c80b30a8e324401385a90b5a072c09980b3035e06b462f8705062e0c1408d83db086a1d2c47d8901105a15bc42e4335807a0cd21b8c37116f110761bb8f1f03bd0cd667a833483bf24b47598b568173077c03286ed06ee2d3c05c83538d061dda05cc68b04ce077c16883770db600fc20e80b90f5e3cf20efcc5f0652022c04781cf197e1984331867f0d060d4c0ee868b169e038c6348cd71d3613840ef435381160ddc1948791000e00740118cf31e3e023c03784bd115a22ac457889d038a170c09f82e50b3a0d4a168c32903b6010c79982d1011e107465f86610d06142c3458791000e12f4456801d19e622741728b568a1731cc634441d86ee3c7a168c06f00ca0ddc0218f330f9208d40038f1f16ae1c8c41c801d03b60ca40e1841d1e76028c28082d119e6002c08682950cc213d418e83630362072c1e0826505d621ec49c81210a1510761a28dad0d061f2c0e587770c0a05042df841d0e761ac40ab82df16711f2e34187770c0a173416f89428f93010c36d475b822e077c080415d9cbe0572385c5cd0bae0bda376c0070022024236dc06501210b46011801d00220b42297ca9707ee2f3225ec08f10410cce3dd803d1c55095627a85cd06c5001e58487c9176615d412a84bd0f220d94272850d0eae1d6c36d86d30e16001c1ba8365163a077c50f8c4f006e0cca002c7570eba1b4c368800503a9077e0ef8065065200fc376425586ea2dd2003c2690a5e2a8400382548f930ddc5d847c5839e0402391c7e505be0bac40688150b9e1c8a3c8c377174a083c3c8434f8f8a0bdc3ce834e8f8b1e8c1a7c34f06c51ece29e87b287b3) (ReplayFast.packedGroup 6 0xc0441443ef86120a6a061c3ef09962e32060c0c10186009a411c0d7122508461848e8c8043008410847e999be2e923aec9b1044a2ada30ccc6d0bd108a630c866a842708a4109899481af33a406b475b971a1d6a236c03b13ad0826022846c83d72f7408b841283d307ac0f4849b041117f60f584dd0bf9063e41182eb116101b6036818e8a5b1d74296879785622a2a3cac1c30fd11d9e1898dc68e0b00fc3ca870488f306dc5f1827a816302c458d4391882e0e4423c47058e0a210a321c2471d3a31c2311c84d048d15fe3b386430afe1d9a30fc6230c3e1a2a2bfc57f0f2d1ee62758c3a8b2b021467544cb9db60b62263c4c7099616545784697899e18e434b430f861e187c3dc4855899e16142da484f88260fb4418484d89de1b9a425c3330aa91cf6266873c8cd319a43318600908f187c31184aa8aa709ac21245458666154a186c54506190446088842a908700fc7798698901b20343744841814a033241fc2f504a1053e00b814e906732b4106430d861a097a417c58518e9207e3418732902b0bbc128481397aa0812408c4f70dcd19166fa829c8c7b18f4322480d8cca0c2416a420b80ce082a3f8cb4f07051fbe18880ca8fcb0c4c0f481eb001e39320aec31902b91eb655e87ad14c91f865a783808fbb27345c4836d17911e260f481eb001a1e223ecc5ab182911862308e508fab00041bd47d189ee082a3e7c3f30b011f2e2c083f717891f262e182e10ac91f0659882a914e91efe25682628f770fdc517443388ba10ca0fbc1f719ad1ee6311846e8f6b045c64246458c8a19aa201c40315051ece4ed89e5073e27722b5c3f707ea2e122b3c267094215ac2b385a91dad1ec62a1866a8f5b0aa4595452f8a5e2e223d5c5f10bee19aa3ccc799197d053e00e814e8f3b135c718463b8c76190c33547998c86155a15cca2b0572282a3c8c23f04820e123c4c49b041516362c682cf066611ba11bc23702711dde332865f0bfd1d762968a388eb7053c0dc47578096032239ec7010a451c7e27b820c8d8b04340134691896a193a2bfc63b09d514b615782b315bd084655b821115fd126656b8441976a0aac59a442b8b1a0a72191c64708810026260852d064610ac2bf86c509321c7c34880088e2f1c5c15782a314a51c5e52f82a9164517765078d8080ff071403f8716802b135c00a45938232164c70f45818b02177454883f114d917761f283e714ed16062c08a9e85a319dc2ee8beb05a1057616682cb02ba1cee05881b88e67173c4c7472d8a0e0bb40bf4395872e0e542a1843e8e4706e43178be08247048c0b047158b961802387c063047a3382386c68d1c091bfe24f85248dfb20e4378c4b711b11bbe203899c8ddb0eb42bc46db84762602293c00d1a910826006820889db010473341ed89a608dc0f6436389da0d8a227c04102610e3e2778526864b12946724009871e00241924447888e254c4ac844f1299111e36d8459088e255236dc9510896252a368c4ad093e155235dc6490aad1ac60068e0c8d4319cc67f45c78b8e21b2219c4330e7a1d0468143d587aa0ad4714469d801e1e5234cc03f1a61137e26f8d0a89531734300416582ca12a234ac4a10f320a043e64693899e16ea345c51b0a2a11ba289c45d18cd1446317819c84c302cc2a3826087fb1b8450a42b7856e35a21eec3fd07b91006235848f035e35d209ac04f021e100409a44f189de077426785f517e616142a2846e8927144c249851081a713c434c4015802a034a05cc01501710f6e00a83da8957005425545a9802a16a2328c0150ddd191e00a870c872300541c84635802a1a52319c0150d7518be00a8d168b9700542e545df802a33ca08fc015023d174600a8dbe8b7b0054613457d802a2daa2b1c01518f9156600a8c62896b00546234145802a0512041c0150105009e00a802688df005425a42ad855a27ca045c01501161ec4080426f8c3211ba0c1c26f0305154601e85508a17172434e450981521b7a185c66f061512ce3378cd4885b06f4216445588aa18ba050c2e1014112be0e08948830715040c144a988aa28c210fc21f15490a9651f82a5156512863d5848d8016374a0aac1c300f2055223dc6350ca218ca05fc677017d1126277823d190d10f600a85af0cca1a84741442989ca12fc10b850e87c3110c21e861908f50eae290824e86bb170c17083e08353170c0d4432d838a0582195c1c302c106a617281a8865319d4282870e864f04842be42198cfe32fa09bc0e30f11031e2468742812b157c31240258b9e1802010c22304322a9200dc4cb1c9100563dc801500362ebc1ae84b3094212bc25487c118be1124284401b8036066c00a401b8f721284257832706560e847038a14802b00941938015065a006c285813700371ee425983270656006c21483a10c8e285200dc32d064e1ee42de840f0656192c00d85591429006e25984a10c9616d42b1801b00420c9c00a8329018e03ec6d68683063a02542fc837a87430e841d58b6f074a282a2dec025002a04c2285c131082504de00a8025026e142c3df458f969a0a8c596456f97fe2c9204ec035013915a61578a6e8ac70ca4193818f0ad2009400d8021002a1a4a1d5c39d0756285a2a8c4cb03a914e6332865f0c01080e27382028a170c9c19683ed951a2e2c54c83ed178513e60e58dac89c3))) (q (ReplayFast.packedGroup 6 0x6cc045800b0d060b5c359875b0bf61084323810881171c3c5f186690115018e06084391035007e00280b901d6008400f80618bea17e418e401f81d600141bc803f00c2007c06684950e11018600283a701f20214010806301d636dc28a851b06ee0de401f81eb004e0304052800b05ae1acc03085f3026215641c8406381d60de4002803f03ba018c387813d012207ac013808b014e3cc43344021800a008405cc0fb0e0900860758111094e377c0028705010a03ac39f813d02221cdc2538c4d06ee0de401f806f02260b2c0058c5f0f4e1c1c1ee8c3f01720bdc01085ec8173357c05c81010f6a1d540d983e107da0afc53f413d836a03e434c411381d6001439b803f00c61124387809101c602e408080cd17c602a40fb411181d6129c44d80eb000a0e9c07c808502221cdc6268379007e01bc0f58027018202943b082cb18be0f74089821916ae00840c78851095e223a089c39b05ed044607580050e6e0de401f806319321c3c04884cf01c607ac013808b014e198c798831c81d700141d38001001608243ea813d01f61a0c63982cb05ae03e401f8edf03720444075886d0ba903ae104813d05ae1a0c00283a701f6002c07c803f1dbe06e408886b318e60b2c08980eb174a0d1a089c03f1dbe1adc089819b029d044e20886b702250b2e07c80fb07e9053e066814f1081082609e8005007e018c04880fb0d0630f43bd850909e504f63ea83a704120864636813c84130bdc16d87d518da08246af82cb18be01bc3a642cb8faa0e9c63682cb043204f62ab8f1f02790b2e00283a701f203ec042803f05ee077405c82cb108104f609e88908943126c6584437853e0b4c746440389421e9413f87cc87eb065478443dd9de220e21ecc63f0aad0e9e3828004804739640114117822e16041fa83dc868f0d3444841e583ca001c157834687370b1c40d439794c62aec1548b2886a313543248dfa868f1ecc20183a7075a29a2192c457072509860c68b8c81d717c4192404588720efa011c78b08190016002804501d6008c63683d90412376c13040eb8a6e001601183d9000a31a408780eb073615dc252849d19ca1d641a3853f0a1d0d1e4d48ba5112221f42ba835083f3224c175881c81d707e4002c3d90002008c34e84e31dd21bfc075874b072e001421b873f0d060d1a29fc53f0a8617ec39f44e38faa025a1ecc0230a760f6434e80230002138c717457f844615e22b1c67b0bfd14de022869d0ede18d2287c6b30e7e0e6a271c0eb1dd10d1e031800b068d08a633f822888af14fc3d843d78cfe19aa0e4c4d71855057e1eb87a281bf04840af409d885212fc71540558e36115a011cc5f004601540e48c6d013a376c63483531bae3c7c3b28ba51141027602a8023039208246ed8c6906a6375c6368c690f8a037c6be8ba516122b5c50f8b97163a0174134809c868f1ba43e842038b5e180a0e4c055039228540fccc69032d07260fc80550046133435985370aa9043e07287c4805b043c2274023805a31b46ed8023174a00040378bb116122b5c50f8b971cca1b2436986110405008e016805503921d9426b80230aa9072602a802d1bb631a4672849b094a155478f8902805b000402a802d03b6010c62b837b0d121fb2016c655039200b444241c980aa07240fcc05500020d9c1bd8c69068d0726634870e80ab317c2b180450122018c02a80011bb61be404b836500de2e945d884e316122b5c50f8b971cca1b2436586d30d1a07e425f8b130a1e0aec13381c88ac7317c2b18a150dfd0b5e34185cf05ad158e000809706f615fc28d88971dd21b447188562912f15fc04b800106f61dbc34a84490b9e002c34182550cd6187c746457f812e00041bd88970afe285244dc4cf1986149444cc67f0c7213aa44bc0970002226444b8b5691330dec27d82db05ee357c44c46f9812e010c62b8c6d0df1225e44282e7105916a61738830869f17dc2d44325869e155a130cf1f0f9a098400e87ec84c3002c13088910e0e335c5d28325072d098644b8260874b287c5d083a5175d07260e4884b976208745844023894a008c6724821807a212a1cdc39b0f8907260e4882086a30d4459043d987b21f1231ac00b0c6a3ba244bc0eb17bd1be637c809088db2e1c54a83f7179500de01b846c909700d401c89da904322744558d9f104110be2e1813f085d1fb62e887c48dff1fe444282831205129e25386fe87cb0f945e147af8a6e194a1a3c8b71d52220a09ec7af027907260e483471b3e1fb414088968c7f135431f884a8e03126c38044f380c6375c07184f28edf004464445a98be20ccc2d4474d974a224c40e888f1b1e222a35ac9ef0ede2b0a16bc2f105ad00562468014824706f4091459186ee1ad22b1c48d0ac50fbe2c883ee810f0234043808f0d2a009a2f0c6750e9912ce2ce84b28a6f14dc2f04899920a24043fc88fd038e020243dcc4f176521e65c28b8b07ea29ba3e7ca4105522bd2221c52d16b90fa611289c0828b0b54198814487bb0fa43e78b828647110c1ee83228bbf0cc42ef405197e20144128486d89b6206a089c1b90226018232ec65d175d1796337859d0bc91f2e6f6824a822f2f143e58b810b01042608b8108818f19cc06384848d6b1c3c05186b4909b033c4654101820202e4420484388720a62414c82b11ee232c25b88f28997) (q (ReplayFast.packedGroup 6 0x6f433a816a85a7041473682d2861b19e449642d790c620dc494822111ad0b4e169810484d3391c13486d685a70da40f9831b05de0c341208c4310360b5c18885ab05a50da6186824105b636bc177831b06d20c4c3cd835a86d336bc39e81cf17e231ec16c826b094e21dc719842110522b3c1b4869b0c52368c67382b507e90d2624d849f0c890c361a48daf05de310c62f834707060dac4144183861a060c33545098cce142466b4447919623dc479899310550d260828de10691107e22f841086930414752879106923c7c47a4361883e13d42c585d881af111c06b882281a7034c1b044518a1615d422845818c4609421eac3d516922bc41548aa2898f131c565457789b61c0a169c2d30539130e4938505125113062618577172613045c84577897212ec5ca456d938e261c15589a485a70b4c215455989920ee22a1c4bf097612e457845419356263415589d48a7f2f4c1558b448823248420889008a732b9c5e782ab168103fe07f8c1d102514de26d8de48a172ba454e82a91685063e0de818e85c31fcc40385c305c21f7a1e6c673090d0f06446888f08962252170c8031caa201a15fc3a9073e2a02016c2e105ea0d4417082f505c20afc11f808d005a2bcc1e683c11a52126226acddd059511be493892d10722eac46c43cd9062245c48982ef08dd0ede4828901105a12dc466402d857e155c3268315005a2d5215fc2e1057e14841c242bf86a22bcc34a855705c20e1428f8519096a0df4177867f062a0afc09983c109210afe3268695081a0edc1e6841f057d118e1b78806876f1c04368814b0bb218ea1b7cd5b12590d4e1db892882371a54013811b01890d3e3f98807069e1f7a06bc0d708c624aa1a7c99310050b863d7800505c20d4c1a7850b0c6e17c42fb84d50d2a0e0415fc333057d0d3e739835309aa16ec17083530d2a38041a7435385c2337c2ab867b0a161ccc1b7831305360c541a9436f8aae302c20b836f062a113c1c24525831a04c2170c00505c1146e468891712320c0447041a9905a240448388cd120a06a447d4515976a0ac61588ad689e713cc419414982921d72287c5f9196513ce6a1834289c7272407a8a28844f089c118897086c70d8c1be44b18a42180a08dc62f0235129e2ee86b080130e8c004439b9bd60e6a108c65f042106ae23881aa82bf051c0af42718a8209c2252c1e10d890c8e323832287cf190434b400987ce002224ac1e10b1908463338210892320c448b891308df12dc46844658a3211ba210c4211079114e0b0877288930a044934429918e2024140892e884324c446e84b7125504b6097812d004d106642b828110c91046229886282c307140b043f78bb232aa138c271199d0fd646d883b191a24a21f2c96312c20ad44b7430787de0c1c4084261832209821f0c011143500b6016840c87bb0bd400242f98b8604fc17c43a794e60aa4597439b8d2a382c328408f811e00121c8c23900090dde11d838e80c705cc031436f88ca105a139cdf70db209cc421435b8536206a1a9c13310350d1e17787ca864b19dc2f340558962015204fc09f092100c6018803b12e101567398e01064a0152198c04d1a5102be0578e2e864b0d3c6bb42e1870a28741be42dd80323892165c36f05ba0fc416542dd87ca2e2a16bc29b05a61b62165c3e716fd0afe069846e8413082416f82eb11b5093648282eb105908b612680908457200c05b8862844719dc76486770bc5087e056873a8427043474640ed803203b421c4209904e0b8441d41f9906e20ec40b8da1106907de4bb83f7139d07ae3dd89e083bb26ec07a8a0a8367353434340c788ba031a0d5c3d31d29063e0df87e282c3071c0e087da829f193466d4149844608b44c3413d9766287c1d78bae82571d7c0ea4113969a15e455b41118796107c19241019d862242048ca0d012103ee0278ea081d713bc3c940c3899e1492048c09101f502e62cb81608123030c1b285db0122180c78d8c791a4a02e45af89b1156e1cac11586cb16a61a342148aff06a62d3a048c0c30a2a146c04887a5111e20740e280eb014e173c08886830b9e18042cb88910f4a146c44a810117e609542c4857d10fa1acc14087ea82031e9428a851b0c12191c0d5888c81d7024406187a50a2a146c09c8ab701d617bc2fa81010223002c2ac41019122146c44a85451d822d82075c5390cd22d8c2b782b514c2043434186e9085502460758091014e044a048c0c30a2a146c09c85cf0662044c34186010256024435981110b4e15641ed857d06260402048c2130121044628d859705ce20f43ef8839038e0a04412811117e609542c4857c82570b9c41b411382721d72088c8390a2a146c3048647106a112c6b28db881d703ac301410997aa3382080cce100320522061c0c301f703345ab40eb9a4a1df2061cb5701863c6c63c80b881871acc0618d250bea01f44c482af0546002c5f9858512ee269c1848e5681872d5c06180cd83f20b9c174883a81872d5c334853901731a0c37480a7814e0b9c16e8826814f207416f887e8123087c4c4408b827e24fa042c35b1585018e4fc82ab1421018651a899b13e1008609581291031007e2b68418800b007c04b800501f6030a00fc403000a02e4075802100c200141d38085059604f40758021003e145428d8c4d06ee00fc03185ab1082) (ReplayFast.packedGroup 6 0x7be4a3897883b7076c118821b161d076e4e5821d1329046626685f50bde145c19983db0a89045e1f58ba7073a2ee207cc3f11531039602e810481c303e472584951c9607bc0ed80490ba2038407280e3036e06c40da8ea518e2099424d86e7090a046414a8219197e283418b865f03363a5420a811712222464489890911c210cc47d44678c7a0c5a0f7c0f908ce07bc24ac2d318e5119e72580e303b601242e8810d01c206dc68582650936119c3c044858f02198418e426581f231cc63884d3047e093a0d9c1b304c9085e2c4821687ff0ffc356447b881616da045c141011511ce43c856b07e62f1a232c3090dd110f609c85fc87630db41d84435862601c4440812108be32da11ac23500090e3621a838c884b101c099427184e22eda01bc32f006d063e0e0818e868f0d1c12844238b5e1a7a20fc07113f61faa1afc51f08c9097e2ab853d0626097c3cf8c68818b109421184f506bd00a601480c50055106615a8b92882317ec04843d7841e00121e2c0710822107c62240a397fa125405143c38a0625721dcc40b0aed09c60718362842f10143c640ad815a09c2085c10b0a49027610b809c8747199433084f7094d009634182f100490e7e1538b3485e708ec1794355844a0ee202cc0590fbd08be1178ea28483090462b423f847e0b4a1a2c9cf17160db45e5433f97aa1afa146c28d1e0904ae262812a867b22e448182810ff10bce268838e81633a1c05842bf8daa0afc53883a314d10b8e528839f14990b3632782cd0c2e185425540b18162067216ec24900090b363bb864e84e31b7c138866a817b02f4686833e84ff09a45f04179893e126c16e8e1e823b0944048409f983e05e460440898baa0cf2040c09f06a901c6038881680ff10246dd4071801601fc044886700e20bcc2e78d3b010101c642c807110b601fc04488670a42317c4318865038a002c34182f50f5221843b487450dea02046d681b104f607c416f8db08103020420c87e68113317c43184b300fd020603f8c5f10c602042ef407f90ca317c431800110d201fc23d885c80ff01fc4338081800221a462f88630bba217203fc55b000a0004434886510a201fc3a28771010101fe4328c5f10c61a8c62187e680e3219462f8863000221a43398f030e8a1aac3b8807100fe2144647885903a2219c040c59d0e5901fe0388c5f10c60004434867310ca3c0c3a287711b5e219c28282eb08e501c60388c5f10c61f9c00088690ce6178c20c405f80f20222000c3c310a2000442d8c5f10c616440e288650ed21d143558c8f10b201fc43382f100bd01fe62f8863038a0f0c42880010ed2216c3a286ab191e216403f83450102357c4304001823a219c0408861059a0f0c42882ed18be218c33b81c5090e1d143b888650a0e09fc05f885710b2357c03880010a123072040c3c310a20bb462f8863038a02042838864859b0f0c00282e3023a0f0c04881f118be002c28582cd07ad0b8e1e18851078a0b8c2f48c6d07090f1627d83c310a2047443382ed18be218c33b81c50016121c3a287710bd616fc1eb42e38786001208ec3c310a2164462f886300161e8433d843d0dd22164335813f05c616fc2e68861090a1bdc16181f1023a17ec43280910cf201bc67e411d801619ec33585cd10c20f0c42886e910b20b8c09f85910b5e317c43185ed088a179c3a286ab0e6a32346ca85c7023a01bc1e28619082517b63f4869e8bcf317c43181c50901121609f87390d5e33bc6ca834500de02442f9838287870f0c2f38866878712142c885af0785179e62f84b310c5121662f8863090a219c6d785210fce219420c885b0cf2178e2808d3710b1121633f8c5f10c6121425b8cbf10b2179c3f345df90ce12ce259885c8b23177c42885910fce21942f188590bcf140420c45e398be218c2c887e710be1a8c3a286ab0b6304fc16f85b08bbf16443f3828310c9164642f859110ce36bc0e780051882156a2c8c67f18be218c2ef859110a1177e62f886310ca19e40e284870e8a1dc42d0872c8ab7215c428827f10c90f0e17a860286ab0d542ad8d1d0785027e1aa809e8b23121465f409f8cc6027a259c485019e21642808f0505d610643f3821910d21174259448585de205c25b885888f7117433987e7038e12143a1876b0a96164423d859d10cd16462a5845d0ce617743f381c7090a1d0c3b5868319c611ec3048597001601c437482f5102e216416f85908bbb19cc22e81cf1b5e219440b88510a96071424287450dea1acc61e82db10b204fc67186570cb20b0c10e86248b2304fc35987e70d42216c25880708a7719dc339893089cf14ec38c44a3800a39b40824363800a040a19ac36307090b9e002810485a336bc1a882d284d301040238104847b0a6414d801d0f7d00de410803681130b9c6ca405d800a36bc002823d066a023c398806f09f600141228089047a17742518ddb0ca609a47388b570412001411e8245041e03bc2c88b971612017458e426990f6241441689010fda073c18e82d1003a19842ef88cc80bb139c02e82688bbb00141228a0c8b4f2dec5b683a316ed0fae1d483ea8b370014048440188d60f2c200848f0cca28b22c6c59b051a29222c5c66b05921b62285c81710c621644c98866894f0b3410343f5865223721b5c04b0f790c3633b830c86d31274685416b827e)))) (q (q (ReplayFast.packedGroup 6 0x175c33582290c36200461287f481ff01f462f80790506200c19b82e90a0e078203ec0050122002c07f807d020207a400281cf05b204244d04101801603fc03e83a303e201e477881cf18be224c44784a3132621fc16281e904e2206c11684a080fb01e400580ff1de2317c03e8893111e0b6c78287450e861dc4624876b0042040418a843482032254080830a81ff1e9c66b80e302ba0bda03cc8910016005403c892d06260c44497807105d2167433780ff063620e40c28121037a248c6ff8c210e16247207fc01500f224b4174831100e20c4c4978a0d00ae249a03cc0ff00e20c5400a892d11d224bc337859b05b604e4402814906022364002883900f2070c1dd891d029a05c40b7892682e31a1461185b7139d05be5cd828b122a1114225892302e2341a0a4c315125e00547634139862a24bc00a892d05ce1674010883905b60c54497892d181a05bc4934123981a008208dc533004103fe41c80ff100a005419b82ed00f2317c1d9892681ff001408280ff124e02d43428839037a23a40b181cf02f6002c1b18cc901a21114191813f0282236448e85d708cd03fe41c8015125a0bb433b82e7016a20e40de81e681d70fa456b407d800a076c09c8214802f0f4c08d4015802a083c0028105041e05241788015002e08140e78122802f1a0c00a81cf02920bc41078005109603fc03e806700d6267c6c0401582920bc400a820f000a005c3f8884a802f1a540a482f1002a083c002800b08223ba423c861f040e1afc07580171a01081e13b8319043d08161078005040a08520a4c205041e00140a44205841e04e41078c6d002a00144258d25103e1f820f7ca15004105e611381ee80fb1f442848204802b005410780050d0605e465f807d138a05244d7822f0272270a0bcc2f1041e001410381390bf20854641838f188605e403e856c840f083c4258789134100561078005002a081c66f89a1042a13341bb4207841e337c0a44015802a083c0028683197e0c740d8800b1dd2155c13c87e502910056178820f0e02002c36887af1096081c105825f0029086e1e6867304350ce60de82eb15610c8e69686c0859f211c63c42c986721a4212fc25f19ad0a7e1698246853b02843f941f985de20a20f0c59d0519065e40387f30142200a0c9c02f0b3d047e1578796822f045c2d34115875a006a061c3231c89027e0548d78803b027c32586410c720c4c22d801d197e002c2c5409f8016162404f85b909ba377c320863901860474189858a818700141168589013e16e426e8ddf022a0b241cc409f8c8218e404f86e90229027e04f80c3023e0e1404f811f07ba3c6a08fc589075e17e469280050739030e2c484db003a030c14e80110efd030e2c481d10b71027e06186410c72027c069c00b0dd1027e06185ad062a192c31c8649084616243208b4b1d5a0a7460f809f0f46004400c80d30682047c1f0807107f2106c0cb411f80e20fe40cb841b00ba27f2061c0c3022b0c4c6f140c3801608b416482cf0186133c26e81928187002c11682cf059204541f380c2822b16242dc864b0626116a00ec58906260a6c005822d0c8218e42c5801d059e030e3758192803b1624189829f0022192c08a8e5909b6190418a81e1018615f408f8ddb003a190426d864b09120d0c2d7831903f1030e2c4831305360a7c00886390c8213ac26d86e9045a162c1f380c3059e0de41e841f982a607e4038882d016e1f7a1d7c5211bbd0e66167824885bb0e6450a422d8c8218e4335419385ba08b205dc193017505162528144859b19ec166439d8122148408e433f96ca2ae41558b2681f321e423980f915250b9605b807081431f7c0e2813f05ca02843a2833f10120c54038812102b21a9c37983131a661a3a19fc78f00e20c4418087f4814319dc0e280a0867b117401042018802198432f820086770ebc0104225844a0752118c23116010c7e2ab83d90ac5050e28786410285044e298836502260dcc55a89af16c213141aa805b16a1044e1b2829302250a562ae802084cb19c43a9426380ba0b4c294421f843e1b7a12ec2c507dd08c64fa83ad161908066ba83cb0c5503e61f980f8835720ec282883881db0a8c1578a4c803b10dc00e80ec835322dc3fb828111e9065e47688ef078e23c20a1c7b90c72143a091c6bf0e220cfa060c53504c5008609180c102862334481882d004204fc17a8315120a01c42e18675037a12dc0bb890101b223ea010c197120a241c0a188cd0602237c01081a3862201c2010c197120e08c4010419781820bd40914015802a00b20a1c0c105de048a060c12301821404506814309f20eda0a1ca0d024603042808903105a2334480843100e1014e19d805282271d7408941238dfe001462180c1867a048c0d48071105a1edc0cb831509f2241c482824d0622237c18088cd05de050c50686610cbe240410081c50346111422588ff1d2a06ac3c580c104ba0b520d4c1971b5e048c0d48907046320b4482838b030a240479b88fe835320b46d78905039e19fc0a188cd096e0c7c4804123835220b4481819711f636bc4828675046219fc0a188cd0b42048a118cdaf004106a60cb8071062a36bc416890711f6241412681a9141a2e6c48041a99b5e0bbc62f81a8804305ec09980210d9e13fa010c17b02420084422421d8a0a0a3210dcc050c59) (q (ReplayFast.packedGroup 6 0x7bc04c809f0495033e375849880fb002c0ba8083005a135c33f805705de0bd4246800b03fe08ec1c884b50cd6033c03e85d8819f00b426b84ad0aa902ee324800b0cfe161402b82ef05ea0c54041864b017608ec28f8519032e09dc4388c91199a032c01083c505ca288205dc64b001608b41898639062a020c02b82f505de002c0cb80cb00420b9405d8c8104f2306413b81b501ce0e541c88361070502ee14a84db07fe10ec1e28a288107099c02b820f001603bc12f87a701c6335c0418315019e08ec1c8823305a6073c60e827f06260a143258c810dc600841b586cb057e107405d40cf8432020e091800b0f4e07c402b8137021e020c0a7812706ca02fc65f866d06ca015c10480df019e366a093c057029e043c00587a703e2038c09b8727088d03f63a780208107043c00587a700ae12340938c43046a01740478391010620ac0d5805700161e9c0fe8cd701c604dc24681cf01fa10e41048396829f28341a580be824f043c41d883d0246002c66b8259099503f65ee85bd010603f2091c00b00ae04dc0918daf11b5048e0058057026e23643d381fd19ae038c12f81cf015e30742de81230476052416980450699048e2ed8209104e086450688dd11ae167409140bf817e049c0a4cc731c9608fa093c0bf1e66041208dc54b0ce216740a481270af6195c08d41498b3a196c32c83bd0bc9046e3b1862c817f02fc087cdaf00ad02fe08d80bf021d000618a8000827304e41ab892c827310bc10e88d882371e6c13183e71985043e62f82db00ae0bbc16882d30496165c0f8810f0272046c06f828d124d046e08d8139906e20ec413817f0b861db40d082228237037c33a828d1b35037e49488db061a3c0c09f815b0e8a01c437a82bd0522037a087c1f1088e130c0d581c50236043c3b485050e8a236c35586f5027e184c0ac411b83e2111c0d584c315c6043e378892c82133abc77141018f36330a07fc40b04ea11ea06ec3f9031502be0028daf017e317c057805d011e037441b88f31252249c28282eb16ce086462e40dd811e017405f80af043203fc41c883b105a20ac6c480dc81ff0864186806f038a121c3a1876b16ae09341758931125a12bc22e852b00e2037e18888ea817f317c057805d000a01bc16d83dd01fe0bbc1db846f017e01c418a84210a962eec26181ab0a0a30cc46d40bf88de02fc26188d7106e24a4090816a817f117c0e084810e8a1aac3b880df104e20ec0d580be81ff0f7462f808f03f20012057c08f0c6203fc2ab80210f8a043c32680af074103fe2ab83150fb203fc0478631029d03fe3688557062a04cc69180050432073c6d6831318de0bbc1ad40fb85b609b41ef40f7803a39e206ac1b7035e102c23d831501f502060c68191037100ee6db803b01b203540408100807700ec08486851846032a01dc0ff15e6285407b4031807a00c201cc03b00722612084cc7b011e122c33083fb0aa504061ac839281ff101424540f78b2e036406a86851822308c03886bd105a0484481890711fe19c422a40d588d60802068c19f034a069c03d80f702fa055a066cec51071029e0e78315108101f626b85550666155c3808e3103e201f42e6831501962ccc1a7407d81b2347c2794079899a136203bc9df14d60eb4544407382662a6202bc00b00f2015c3418015103a01cc44781d3141a30f416d887f027e01dc188831300e2155c44a81bd024205643548c4902ca223461085f3091e2a1c235899c80ef015c00a8073111e074c61e887f141a0b6c40e888100ee0c5423a8895111204a42d282b7039a223203bc057002a220440e8073111e074c61e887f027e283416d800500e206f40b18713024202d40ec841f01a203f2039c057002a1a0c03c800b00e621fc0e88c3d04aa1ba477481b103960a3c184827900e2220412980d480e7015c00a881d0d06002c15d80a700ee222c2e6866b00e60c4430d807c80e7015c15d8015103a029c039888d038a01e433c8881019a0c540388121089a0a22066c88d08fa0f046d28d6880ef01e402b8015103a071403b86f70576029c066407380ae005440e81c5000a01e4039888b01220b6c178887f00ee1bdc066c2fd11020c44189807d80e20a5c44a40778cf21d24243407380f2015c00a881d038a01f444187690e8a1bd435587410016173411488950aae1a0c61088810cd6187430480050122057c16d82f1054221fc21e813f052230cc5568077167a2aac160842700e613142e2872880fb01e400580570b9a08a42ab86830cd6188430e84030d163c7a02bc0ff020222042a680ff0202220403e8c5f111e0cdc06680570345040603c807d01fe1fac62f888f066e19d4080860f112a0c54038816302350406080807900fa03fc3f58c5f111e1a8c3a086fb038e0cdc33a8ee90d8e15c42b9855f0446178444382a705fe3062080c07900fa03fc3f58c5f111e1a8c3a086fb066e3ba400586570b82170c445887f060604040b1816700e2223418a88950d7234e4444410181fe01e403e83370b8621fc32b85bf0fd6317c44786a30e861dac3a287710e82071c33a800b02020c5444a859d0c5a350475182db02fd04063a18c4900e20f2444a8229103a0c9c44640ff80fa01e414187df00f201f419b82e918be0a0c40185070cea002c0e280a10fe603fc40483150cfe01c4090816d0ffe) (ReplayFast.packedGroup 6 0x1e4402883900ae005c10c838b125d01e641c81690142015c00580a3027604fc0a088d9123a01e417a86dd079e0094341880d01b501e605181a501de05ec496807908a5028e077817b014624b422987450d560ce2051c1c100ae0bd405188f500f612043a287430e8e1aac62486a501a2055c0c380f11b69028e05080570a42080c0fa892e8143015c48a82870142176c17a8683002e36b427c8805037620e403880e911ea14843d4891d028210b407a8cf70311028648a8057125a0c340ef82ef107223642d081290659027e06583a08133172c302400f837e02dc0074087810e0c542228dbb112a11744474087810e2be4447408788be01c203cc743189228c2039c899094100de136856e806700dc019404d805e089201ec03d0325011e1728806802713242628bbe801f152c132400d808e003413a8556801b01cc020804d00ae0944005800d001e011c12384ef00f2013c00983510aae19fc326863b063a028c20685d3185a06b4061404780160034007805700820134039824703f6094402380870226039423182eb0199021e0208047020a01cc0068041009a015c12380870cfe07ec21481a900220332043c00b001a003c02b8041009a01cc12381fb197e118c1bf80cc801f1a0c12a86e90612084a006c041009a015c0398251048e13bc005804f008e004c007800d041a026428e86831b5a06c413c84f1010e1c542a381ee8133011c020804d00e6003402b824704a213bc1068083141a065c1048530810f01e43b38e6080e7013c023800f00e600040438c0b133a11ac1fe8020810f01cc6dd800080fb202441e88f9125e0fd4498407398be015c17782f504d2018e2318099160a0a74140882500a712dc4594033904227a40198a36809303ec19f40298e960082013c31500e1005e6d7892c80230044014859d05d6009c00b8057005a0a7403d8138805b0bac1778b568053009c00882eb0b3a19bc0148803038601ec17c83bb11ae246c2eb814d005a1124460402d80ae0004766402780220bac1b280bf16ad004600b802900ae24b4338801111b61404462836f0ac2201c494833d004d0046494836500ae0aec09f82df0022037c67e80bf03e201bc321810480570fe40394029802e015c3138a0d0d0a36ec17780290b3a00ac611846b00e2061411088d4805716dc4ce8a991e5e0fe4188851a80530d9450680bf00ae0bbc16d8dbb0d0a005c31388db100e34543548c49005216dc0848917133a3cb2014cc2308d601c40b28924804f07143b487430e42009c0378021020a152c05a83b11411009e31380af0042155c2a589c4802f015c27c800b00ae0bd43418dad035e189c18b880d002e01c400381f511ae0b7c5ab4017821e001c038800b0c4e200c14b805904aa1a0c2328316800f0e1c02b400185b6020c02b82f505de001c4148099002219d428280011006235c194883680030a7423485c3104e07846e088dd02420002008c8071252236c41d830d1a6d001e02b82ef05ea0b6c041800700c600ac210809900fa027c4038929107600440fa80708023015c17a8083100e071c17788db0016354424681cb01420c444758291005202a40298757005a0044013831b0db22cfc417835908a202c42258279124a06dc00b40118022012414c802108ba1142029c48d033a35ac288808700a608cc43840a9891a003c74d85108053002c6a88083091a18cc097812d1ac209e439180a9167e00a405980d5052902862388021124a1d3c30680c6813f0264210809f104e235c0e2828d0aca15d432b821a813f1084041809f06a60c4416b409f8b8602842748c9d0649026649386fd125901f621080830b3a201c49488db1076071c04c807d0aae00843a78bba80fb16642d1813f0106201c0e387d70fa619c41b28057041e15d42b9807d0cae1e0c01040999252144c010407d8e8a1d0437a86c70586182c3c2402b80ae001c17a82ef0106124408482db084200ac03e8927100624a446b88370ce2170c0e1813f02ed01f629d845908fe1d143a186ab0ee21dac22c807d0b620d7441d407d91b2236c2ba8b6880c7015c290800700c6020c27d823b1a9a0b6c177842100fa20ec496890f038a157c07e85b280fb13ec0f087df104e071c3e440638106001c27d80570a4208ec6a6802b001609dc23c848d1256249c3e187c71006242c494855f05de0d4c41b825b024a0d7c0a8891a8057015c084802b1256249c4018913125219c417788d7106e04a4195402b82120b6c0158917051a20c2015c53b05b6015c177842108b211fc1708745038e1aac2c6883b0b62236a014c79d0059001e18a83650106015c00582f505de19fc05d807d06261b6404c823b072208cc0cb8029019613041338057041e001c015875112e602b41ea4007862a015c107853502660f8c13786e100420b9403180068053015c17a82ef0132002c03e823b01060c540cb8233072207fc33f80bb06261b64246809f04f2039c1908029084a0b2409940298106099c02b820f0052033a04fc05704660e4411d81ff00161b6418a8267041e027c74380c10056033e3a8897307aa150c056c0f50aea095c156409f862a123424e8691084a206a04cc67f00ae0bbc00580bb00fa0bd418a82db010609dc13d80ad192a111404c84fb048a0b840658b3281330c4c640867f00161b6418a8057019e))) (q (q (ReplayFast.packedGroup 6 0x2bc0108c0b074900160028009000e015425885af0aad002602b8017001202ac02f8281117614042484009800e015401e8043065e32bc00481531666026a021c6bb1816010c00680f8807b015c00386bb011a00f4605804389aa03e201ec05516ae0cbc3758ad70012047a003c557062a001c39e80af0042021c50f8017137e011a003c05500ae001c01e831f0b9a337403384d704060222003c67b00ae0c5402a854909f602fc2668517029630b40578021000e287c2548071016e0b9403481c108be0254045403d8492010c12740398b56036a01ac9b7006900c6018803d00710316057819b0133015c17a82ef1b760004031404d809a065a040c04d0101016e02d809880bf013402f40a1809a028204fc04d013d018e0268062808f0134023407d809a01f2061c05b059d030602d82cc817f016c08c40bd809a1fba02cc04d00b102ee02683e0817301341cd40b7809a08aa05ac05b095502ce0268b14815f013406540ab809a1ff2052c04d1011028e0268802813701343ef4097809a201a049c04d0fe9023e026880a811701343fd4083809a1fda032c04d101d017602687fe80b7013434a40518f5a022c0514043808602bc0498065012e090c04386eb06cd0136028805d00aa005c0578057009a2b8c02e80af02920412028c0ab098a02940f1805d00aa005c05780ef00ae0144041809b011e0d941aa805b068e2e62055c05d00aa2eca052c05d015e013402b405d96ae02bc0288057020a09ac0e78cbf0d661c9c2ca80a50cc2038405980ab0a3e017416a80f70a5902ce057811c8163000c54240ad89b603da01ac381010d0016002803480db13e41fc406786ce0dec043405180a202bc082405d801a0512028c051017e086402e80170aae3c7a028c057017e073c043826b05b2040c43b805101c201b40334087810e02fc10c86b3141a005c41588f911ee029c479408780ae317c04388f2814f3c143a1876b0e8a1dc4175859d061615d41464087810e11f40d4882b11ee0004280884c810f13e40d48017105601c4280867902b6232a035c1f71375019e053824a809f0cbc0014045858e0112026c04b05a500d602a8090802700640a380c480072dd40018009077200d40098bb4806b0bcc02a802f9766023c5d8400996ea02b40018365001200d402a8e7507222b5c4e0872f176a00bc5d98bb109723c7c02686cb0d1a143424984970b3a04aa01acb750e5e2dd401a8b57176a0ac4198839e806b2d5c20586eb0a290026004806b00cd00260f68ad70012012c36d844080130de404881ed15ae148407f837913820dcc5cb805b06ca2ed42ac80ef0e3a2cca001cb7500061cbc5da400396ea02b404384df0006165c24c4003826a0154001804f021a08445d88b0915ae2eb45d984bb03ae139408586ef0262181c21f8baf02f6287c09e8629001200d45d080bd163a0c140d9408796ea004e37582b116ad000e3778003175e021c01040038006004c6ed86428027039400983790141004e00184d1009e0f42001c04f00aa09040258ddb15ae004c37784991cce304c0bd813d1666000c50f40ad96ea39ac1eb80ea81570b646208580814f017414f804b048d028e1528abc81170abc1518a5a810302c402b4073955a0a9c572406f8a420242025c5f9099e012c0398522809701bc3258dbb009617e4055406f8bf201ba025c1430a3201742fc84cf0102015416c810504d6161c3ec8d810116190432580ad1bbe07cc053804b06fa103c19a8111014502b626785f9010201740a1851905b209ac0828587011619040058584811703dc2da83170b060c3c18c831b1886060a040c5f9062a01be18d800b10a900e601c8a3680cf019c040405f8ffa317c41880b7002e02cc05a808b10e6050435187450d56017c42986a30e8a1bd433c883105ea02e443582df1dde34dc6d8806f017621ba045cc5f016e20c405687fd016602d40998121011502ee0f883aa8173140414088ba8117005c02b8831050222ec280808b0d461d143a186ab1892055c07a82fb0302058c05d8313123102d609980b5106102ce05b81330ffa317c41880b3016b21d409080b514c216a416f88a3128214041e140b585ea02e2059c7fd002e20c405b80b50626246400888ed050602cc44440b580e2238400b867902c602d205dc93b02420b7c09f815514c20bd444f40b9802a228a05bc015039636b444440b58a6623ea059c52105ea1c9202ac05715e60154058c2f5015502b60c781610f29015602a80be8157015c00082ef00c500ae084802a81331a0c04c403f80ba02b40658afb015a00fc6ed805d019202ac051819b00ba032a056c0211bb602b4605865c815b00846ed887a8153223c40e8889112a0ed444040a3822e0082050c3e11ae60984227408f8aea005a02ac799011e0154169805680ab192402a40818102149a03cc1c50906312c270401780ae02841778078800f005c00389268143005c49380a108ee01c446c8057070e0c4c41c892d11d203cc69388048143028400b8dbb124d028649788d9002e249c02b80a1070e24b4188830111d1028641c892f00e2236400b892700ae0e1c4968107030a2454235892280f3005c5068926802f20e400b8071062a24bc02b84f9125a1674175827c802f015c0e08079100a20e40508017017e0bbc33b808f11b20b4c09080b88143) (ReplayFast.packedGroup 6 0x2200cc2f509f2000441b892b006e010c06e82df004a235a000c08100020064009c00f00cd000600b8627000a13e43418dad062e06c406182810016001c33580130b9202d402d860309ba000200cc281002d003e280800e80030004571401584f6003a009c25b001d001e13c800e80072b5c000c0570002001c5ab82a3166900060628055000221ec0104001818a015400180010026005400c80070a7d006600980150dde000c00081e3000e14e4000801905560cec5194019800e2cd2009c0030002078c0038388800701540098019002a031425f84fb041e001c00181e30cfa398c01a86cd068e1b941338257050a15d403080f50a81006610781e30006004c01884fb097e01540038035068e099c1a682568027004c3778098802713ec0f18003107e004c3c38098802729f4003c057000e000400181e304a2092c00980070002078c0018251102a20fc125831b063209cc1898311009200aa009c25d058a00042c484db003a02b473d85bb0bee1eac00c85670e3d0036182823c800f001c0098d6106220032009c05705de001c0068199032a063418a8003021a28341888e590f162fdc20682cb01ae138c055400d800e0034733400780ae008c0f180070096162400e8003049609742c98e7b058a39bc182801b01ee16dc1a48c190632009c009803b0101006e0f1804b0006092c73d8019058a164c2c485f70f560e3438f801f0069001e0118589003a000c0f1800700ae094466180bd097a00e2003c0030122008c2c4801d000e000c0f1820f04a2330c34980b50d0617bc1f1845703ca006c5ba40278632011418d801d094216244d6800303c6092c177825d07ee0c1a011c023018a01da011c07700aa008c014806f004d00a6014802300ee015416d836500ae083c01782ef05ea307c3cd841307da0a6c032801b0626018a017c00303c601ac034811507c900a6011807700aa000c0148027006a083c628884a8053000c0f187dd05720d1415a8179022a01ac1b6846c804f01b40b9402380ee078c02a84c7004600a41b2802f0066009c11d80568067000c0ee8778805f01dc02a8046805301dc011808700ae0bbc60f841307da213c03d80aa804f2c0c15a8a408047000c4ba82b51379000e011832f0006009c06281e30046009c014802f000200cc1b28375007e0e240008007150e0f5c25f89e11cca1b2c3868a78807f0aa459a4033804614dc014402f815a007410b8681010100a601180070002005c5de82b5150d009e5ab82af1509008e1eb802706ca00a4020802f002a008c0b983e3133a1352011c023005200bc0f18015010900be0148041004e0d941eb802f02e615e41f18033032a3862019c00710f500be011858e805300a40628057004e0d941eb8007004600a453e804b03c600cc20e81d50d961a34017857902e60f8c11c803f0bb601d43a5403f86ca0f5c2bc81e30066001c02f402f83c610741eb87c1074e15d4448854f04721f3a014c023004e001c1b283d703c62d5c028802f05460abc2bf86ed05c60ea44ec802914ad008e0118027000e0d941eb805302e60f8c01f80c500da00741ee85b680db07ac376852e807f009c1b283d700a600fc2a886cb0d1a05cc1f18b5700e60abc00e85b70bb601b42498a9480db0abc01f8007150d014e03680530096005c003837080a7001c01f8053002d01b62b48b5680a701b42ba8a75056a2f32017c0ed16ad009e0138c5f0101009e01380a10e2d009e05d8057005e0efc17780bb005e0efc06d8309003a28340298101004d014e34180d2805f028405d805700ee0c6c177800b0855008e02084ed1a5206641888022804f0014017400f98be003c18988c7104a009c341806f10fa0bd402985210c0a173c5ab82df1165014e00888b6804f23040298089126d003e412800f18be2302007c01700de21f404482f508fa001400788b50cf2231c03e8027088a01e2007cc5f001e23040e5806f10fa36b403f400f80e222d462f80170792023c007893281132314029c06f10fa20941758b5705de014a03fc8c5002e029c412406f841e015a027c03f00dd000619780010d86012c56b8bb5056a02c2000cddb009e054c0004069979a25ec15a898c80cb212403d8064800320b400b800118be20da000c47d00fe0224000805709f201a2044cebb013501fe04d80af05ca287a015c5b7005501f601b80c0808b06dc022407380e6110a03bc11f16ad01ce6638007005d01b620c8a7280bf26a435a809d046100a60cd80b8802b39b400a813300aa102c2048028802b017c03f83150b6e00540cc8dbc802b0c542db82f5002a0c44054405f80be015a024cc5f0091018e00b808700fa141408d40498102012202fc00109f20bbc03140498092017c375844280bf012402f80b3082d017e0248021000e017a034c50100cf08245ab4049800e0084736804f10f5011e1b8801680870c5402180d9008e003404083c51cce019c37584070091019e18a800d1cce14d40408021000a02bc004836905b9011e02386eb01b2001418a80af0042020402fc77500ee0acc149404781b202042214043800e19fc137403d8c0600de01b85ef001608b201bc057062a16bc099800700da2a1c00b400996ae00dc039400795e600162ab8315000e00146058021015e01545ab8a1f013e011c2738c2d09f9001e2ab83150392)) (q (ReplayFast.packedGroup 2 0x48400180a5062e00440058083101a013c3d4805908c20172001c01709f201c417a80010136028c33c800500fa0c4c22280790125000602b8081002e000414080128003005c00082f51b5a06c400c800b05020054003800f001a002441e803d046e000a004c4f900e20bd400b867902b6237401b803d046e) (ReplayFast.packedGroup 1 0x62f80570002026c0018097005a0132001c0570d06000404d80a309f20bd46d68071035e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25087 : (runProg 6 (evenMask 217) (s25087,get4 s25087 0) p25087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h40 h44 h76 h86 h88 h90 h94 h96 h102 h104 h108 h120
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6633 u40 40) u44 44) u104 104) u108 108)
  have u95 := (R (R (R (R Z6634 u40 40) u44 44) u104 104) u108 108)
  have u47 := (R (R (R (R Z6635 u40 40) u44 44) u104 104) u108 108)
  have u111 := (R (R (R (R Z6636 u40 40) u44 44) u104 104) u108 108)
  have u24 := (R (R (R (R (R Z7547 u40 40) u44 44) u88 88) u104 104) u108 108)
  have good : Claims4 f s25087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4794 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z951,(R (R Z6975 u40 40) u104 104),Z951,Z951⟩,Z2171,(R Z3120 u108 108)⟩,⟨⟨Z164,(R (R Z5196 u22 22) u86 86),Z164,Z164⟩,⟨(R u24 Z1192 24),Z7148,(R u24 Z1192 24),(R u24 Z1192 24)⟩,(R (R (R Z2476 u40 40) u44 44) u47 47),(R u127 Z3296 127)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R (R Z5386 u22 22) u86 86) u102 102),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z7355 u40 40) u104 104),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,Z2656,Z3596⟩,⟨⟨(R Z692 u30 30),Z6751,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1868 u108 108),Z7755,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u49 Z2930 49),Z3874⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4934 u76 76) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z980,(R (R Z7018 u40 40) u104 104),Z980,Z980⟩,(R (R Z2236 u108 108) u111 111),(R u127 Z3164 127)⟩,⟨⟨(R u1 Z212 1),(R (R Z5282 u102 102) u120 120),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1287,Z7171,Z1287,Z1287⟩,(R u113 Z2528 113),Z3392⟩,⟨⟨(R u26 Z471 26),(R (R Z5408 u22 22) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7472 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2693,Z3672⟩,⟨⟨(R u15 Z727 15),Z6790,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1931,(R (R (R (R Z7798 u40 40) u44 44) u104 104) u108 108),Z1931,Z1931⟩,(R u26 Z2981 26),(R (R Z4126 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4963 u76 76) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1011,Z7058,Z1011,Z1011⟩,(R Z2345 u111 111),(R u94 Z3216 94)⟩,⟨⟨Z275,(R (R Z5323 u22 22) u86 86),Z275,Z275⟩,⟨(R Z1364 u31 31),(R (R Z7250 u40 40) u104 104),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u49 Z2546 49),Z3462⟩,⟨⟨(R u15 Z519 15),Z5634,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1762,Z7627,Z1762,Z1762⟩,(R u113 Z2739 113),Z3758⟩,⟨⟨(R u15 Z762 15),(R (R (R (R Z6864 u40 40) u44 44) u104 104) u108 108),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z7833 u44 44) u108 108),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u63 Z3024 63),(R (R Z4296 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5082 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1072 u86 86),(R (R Z7113 u44 44) u108 108),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2364,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z331 79),(R (R Z5356 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1398 26),(R (R Z7284 u44 44) u108 108),(R u26 Z1398 26),(R u26 Z1398 26)⟩,Z2593,Z3545⟩,⟨⟨Z618,Z6713,Z618,Z618⟩,⟨Z1815,(R (R Z7680 u44 44) u108 108),Z1815,Z1815⟩,(R u63 Z2815 63),Z3817⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6896 u44 44) u108 108),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2135,Z3086,(R (R Z4742 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4798 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z966,(R (R Z6994 u40 40) u104 104),Z966,Z966⟩,Z2181,Z3124⟩,⟨⟨Z179,(R (R Z5201 u22 22) u86 86),Z179,Z179⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z7156 u40 40) u104 104),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,(R (R (R Z2501 u104 104) u108 108) u111 111),Z3318⟩,⟨⟨(R u65 Z434 65),(R (R Z5390 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1480 94),(R (R (R (R Z7378 u40 40) u44 44) u104 104) u108 108),(R u94 Z1480 94),(R u94 Z1480 94)⟩,Z2666,Z3633⟩,⟨⟨(R Z696 u30 30),(R (R Z6759 u44 44) u108 108),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1873,(R (R Z7761 u44 44) u108 108),Z1873,Z1873⟩,(R u113 Z2947 113),Z3879⟩⟩,⟨⟨⟨Z35,(R (R (R Z4940 u22 22) u76 76) u86 86),Z35,Z35⟩,⟨Z984,(R (R Z7027 u44 44) u108 108),Z984,Z984⟩,(R Z2241 u111 111),Z3194⟩,⟨⟨(R u65 Z226 65),(R Z5304 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1296 26),(R (R Z7197 u44 44) u108 108),(R u26 Z1296 26),(R u26 Z1296 26)⟩,(R u113 Z2532 113),Z3433⟩,⟨⟨(R u26 Z475 26),(R (R Z5413 u22 22) u86 86),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7575,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2698 u120 120),Z3684⟩,⟨⟨(R u15 Z735 15),Z6815,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1941,(R (R Z7808 u44 44) u108 108),Z1941,Z1941⟩,Z2994,(R (R Z4192 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5040 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1018 u88 88),(R (R Z7075 u40 40) u104 104),(R Z1018 u88 88),(R Z1018 u88 88)⟩,Z2350,(R u94 Z3221 94)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5340 u22 22) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1371,Z7255,Z1371,Z1371⟩,(R u49 Z2550 49),Z3488⟩,⟨⟨(R u79 Z555 79),(R Z5705 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1771,Z7632,Z1771,Z1771⟩,Z2753,Z3762⟩,⟨⟨(R u79 Z786 79),(R (R Z6874 u44 44) u108 108),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2108,(R (R Z7846 u44 44) u108 108),Z2108,Z2108⟩,(R u127 Z3045 127),(R (R Z4300 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5087 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1130 24),Z7129,(R u24 Z1130 24),(R u24 Z1130 24)⟩,Z2368,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5360 u22 22) u86 86) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1409 26),Z7288,(R u26 Z1409 26),(R u26 Z1409 26)⟩,(R u113 Z2621 113),Z3551⟩,⟨⟨Z643,(R (R Z6726 u44 44) u108 108),Z643,Z643⟩,⟨Z1822,(R (R Z7734 u40 40) u104 104),Z1822,Z1822⟩,(R u127 Z2849 127),Z3830⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z6907,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,Z2143,(R Z3095 u44 44),Z4764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4898 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z971 24),Z7000,(R u24 Z971 24),(R u24 Z971 24)⟩,(R Z2185 u108 108),(R u63 Z3140 63)⟩,⟨⟨(R Z188 u76 76),(R (R (R Z5205 u22 22) u86 86) u120 120),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u26 Z1236 26),Z7162,(R u26 Z1236 26),(R u26 Z1236 26)⟩,(R (R (R Z2505 u104 104) u108 108) u111 111),Z3324⟩,⟨⟨(R u65 Z446 65),(R (R Z5398 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R (R Z7391 u44 44) u108 108),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,Z2672,Z3649⟩,⟨⟨(R u94 Z709 94),Z6766,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1917,Z7766,Z1917,Z1917⟩,(R u113 Z2956 113),Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4945 u22 22) u76 76) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z989 24),Z7032,(R u24 Z989 24),(R u24 Z989 24)⟩,Z2315,(R Z3201 u30 30)⟩,⟨⟨(R u65 Z237 65),Z5312,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1303 26),Z7224,(R u26 Z1303 26),(R u26 Z1303 26)⟩,(R u113 Z2536 113),Z3439⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5417 u22 22) u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1723,Z7595,Z1723,Z1723⟩,(R u49 Z2717 49),Z3710⟩,⟨⟨(R u79 Z744 79),(R (R Z6824 u44 44) u108 108),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1950 u40 40),(R (R (R (R Z7824 u40 40) u44 44) u104 104) u108 108),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3005,(R (R Z4264 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5057 u22 22) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1022 u88 88),Z7099,(R Z1022 u88 88),(R Z1022 u88 88)⟩,Z2355,(R u63 Z3232 63)⟩,⟨⟨Z300,(R (R Z5345 u22 22) u86 86),Z300,Z300⟩,⟨(R Z1388 u95 95),Z7262,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R u113 Z2570 113),Z3496⟩,⟨⟨Z576,(R Z5801 u102 102),Z576,Z576⟩,⟨Z1788,(R (R Z7653 u40 40) u104 104),Z1788,Z1788⟩,(R (R Z2800 u102 102) u120 120),Z3767⟩,⟨⟨(R u79 Z793 79),Z6881,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2115,Z7851,Z2115,Z2115⟩,(R u127 Z3056 127),(R (R (R Z4304 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨Z146,(R Z5163 u102 102),Z146,Z146⟩,⟨Z1171,Z7133,Z1171,Z1171⟩,Z2381,(R u63 Z3266 63)⟩,⟨⟨(R u24 Z356 24),(R (R Z5377 u22 22) u86 86),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u96 Z1427 96),Z7292,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u113 Z2632 113),Z3569⟩,⟨⟨(R u79 Z648 79),Z6731,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z7744,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,(R u24 Z2863 24),Z3860⟩,⟨⟨Z917,Z6915,Z917,Z917⟩,Z2153,Z3101,(R (R Z4784 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4912 u76 76) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z975 24),Z7012,(R u24 Z975 24),(R u24 Z975 24)⟩,Z2189,(R u127 Z3153 127)⟩,⟨⟨(R Z193 u76 76),Z5218,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1282 u90 90),(R (R Z7166 u44 44) u108 108),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u49 Z2524 49),Z3359⟩,⟨⟨(R u65 Z452 65),(R (R Z5402 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z7445,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,Z2683,Z3656⟩,⟨⟨(R u94 Z716 94),Z6777,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1922 u102 102),(R (R Z7779 u40 40) u104 104),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u26 Z2972 26),(R (R Z3986 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4949 u22 22) u76 76) u86 86) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,(R (R Z7046 u40 40) u104 104),Z1004,Z1004⟩,Z2330,(R u94 Z3210 94)⟩,⟨⟨(R Z270 u22 22),(R (R (R Z5318 u22 22) u86 86) u102 102),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R u26 Z1314 26) u30 30),Z7234,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,(R u49 Z2542 49),Z3454⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z5506 u120 120),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1752,(R (R Z7617 u40 40) u104 104),Z1752,Z1752⟩,(R u113 Z2731 113),Z3722⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z6841 u40 40) u104 104),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z7828 u40 40) u104 104),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R Z3015 u90 90),(R (R (R Z4280 u22 22) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5075 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1063,Z7104,Z1063,Z1063⟩,Z2360,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z315 15),(R (R (R Z5349 u22 22) u86 86) u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1393 u95 95),(R (R Z7274 u40 40) u104 104),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u113 Z2574 113),Z3505⟩,⟨⟨(R Z588 u44 44),(R Z5813 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1799,(R (R Z7670 u40 40) u104 104),Z1799,Z1799⟩,(R (R Z2804 u86 86) u102 102),Z3794⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6888,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2125,Z3068,(R (R Z4308 u22 22) u86 86)⟩⟩,⟨⟨⟨Z158,Z5188,Z158,Z158⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z7138 u40 40) u104 104),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R Z2398 u102 102),(R u63 Z3272 63)⟩,⟨⟨Z380,(R (R Z5381 u22 22) u86 86),Z380,Z380⟩,⟨Z1447,Z7329,Z1447,Z1447⟩,(R u113 Z2636 113),Z3579⟩,⟨⟨(R u79 Z660 79),Z6745,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1860,(R (R Z7751 u40 40) u104 104),Z1860,Z1860⟩,(R u24 Z2877 24),Z3866⟩,⟨⟨Z941,Z6961,Z941,Z941⟩,(R Z2159 u44 44),Z3112,(R (R (R Z4790 u22 22) u86 86) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4795 u22 22) u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z960,(R (R Z6977 u44 44) u108 108),Z960,Z960⟩,Z2172,(R Z3121 u108 108)⟩,⟨⟨Z173,(R (R Z5198 u22 22) u86 86),Z173,Z173⟩,⟨(R u24 Z1201 24),Z7150,(R u24 Z1201 24),(R u24 Z1201 24)⟩,(R (R Z2477 u44 44) u47 47),(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R Z1471 u30 30) u31 31),Z7361,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,Z2661,Z3613⟩,⟨⟨Z693,Z6752,Z693,Z693⟩,⟨(R (R Z1869 u104 104) u108 108),Z7758,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u113 Z2940 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4936 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z981 24),(R (R Z7019 u40 40) u104 104),(R u24 Z981 24),(R u24 Z981 24)⟩,(R (R Z2237 u108 108) u111 111),(R u127 Z3165 127)⟩,⟨⟨(R u1 Z213 1),Z5294,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 Z1290 26),Z7172,(R u26 Z1290 26),(R u26 Z1290 26)⟩,(R u113 Z2529 113),Z3393⟩,⟨⟨Z472,(R (R (R Z5409 u22 22) u86 86) u120 120),Z472,Z472⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7571 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2694 u120 120),Z3680⟩,⟨⟨(R u15 Z728 15),Z6792,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1932,(R (R Z7799 u40 40) u104 104),Z1932,Z1932⟩,(R u26 Z2983 26),(R (R Z4189 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4988 u76 76) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1012,(R (R Z7063 u44 44) u108 108),Z1012,Z1012⟩,(R Z2347 u111 111),(R u94 Z3218 94)⟩,⟨⟨Z284,(R (R (R Z5324 u22 22) u86 86) u120 120),Z284,Z284⟩,⟨(R Z1366 u31 31),(R (R Z7252 u44 44) u108 108),(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u49 Z2547 49),Z3463⟩,⟨⟨(R u15 Z531 15),(R Z5640 u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1763 u102 102),Z7628,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u113 Z2743 113),Z3759⟩,⟨⟨(R u15 Z763 15),(R (R Z6866 u40 40) u104 104),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z7836 u44 44) u108 108),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u63 Z3025 63),(R (R Z4297 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5084 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1074 u86 86),Z7115,(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2365,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z334 79),(R (R Z5357 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1402,(R (R Z7285 u44 44) u108 108),Z1402,Z1402⟩,(R u49 Z2597 49),Z3546⟩,⟨⟨(R u15 Z621 15),Z6714,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1817,(R (R Z7681 u44 44) u108 108),Z1817,Z1817⟩,(R u63 Z2826 63),Z3827⟩,⟨⟨Z864,Z6898,Z864,Z864⟩,Z2136,(R Z3092 u44 44),(R Z4747 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4809,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z967,(R (R Z6996 u44 44) u108 108),Z967,Z967⟩,Z2182,(R u63 Z3126 63)⟩,⟨⟨Z180,(R (R Z5202 u22 22) u86 86),Z180,Z180⟩,⟨(R (R u24 (R Z1206 u22 22) 24) u32 32),(R (R Z7157 u40 40) u104 104),(R (R u24 (R Z1206 u22 22) 24) u32 32),(R (R u24 (R Z1206 u22 22) 24) u32 32)⟩,(R (R (R Z2502 u104 104) u108 108) u111 111),Z3319⟩,⟨⟨(R u65 Z437 65),(R (R Z5393 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1481 94),(R (R Z7380 u40 40) u104 104),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2667,Z3639⟩,⟨⟨(R Z697 u30 30),Z6761,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1874,(R (R Z7762 u44 44) u108 108),Z1874,Z1874⟩,(R u113 Z2952 113),Z3880⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4942 u22 22) u76 76) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,(R (R Z7028 u44 44) u108 108),Z986,Z986⟩,Z2300,Z3198⟩,⟨⟨(R u65 Z227 65),(R Z5307 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1297 26),(R (R Z7220 u40 40) u104 104),(R u26 Z1297 26),(R u26 Z1297 26)⟩,(R u113 Z2533 113),Z3434⟩,⟨⟨(R u26 Z478 26),(R (R Z5414 u22 22) u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7576,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2699 u120 120),Z3686⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z6816,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1942,Z7813,Z1942,Z1942⟩,Z2997,(R (R Z4254 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5044 u76 76) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1019 u88 88),(R (R Z7077 u44 44) u108 108),(R Z1019 u88 88),(R Z1019 u88 88)⟩,Z2351,(R u94 Z3222 94)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5342 u22 22) u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1375,Z7256,Z1375,Z1375⟩,(R u49 Z2551 49),Z3489⟩,⟨⟨(R u79 Z556 79),(R Z5797 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1772,Z7644,Z1772,Z1772⟩,Z2767,Z3763⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z6875 u44 44) u108 108),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2110,(R (R Z7847 u44 44) u108 108),Z2110,Z2110⟩,(R u127 Z3049 127),(R (R (R Z4301 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5120,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1135 24),(R (R Z7130 u40 40) u104 104),(R u24 Z1135 24),(R u24 Z1135 24)⟩,Z2375,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z5361 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1410 26),Z7289,(R u26 Z1410 26),(R u26 Z1410 26)⟩,(R u113 Z2622 113),Z3563⟩,⟨⟨(R u79 Z645 79),Z6728,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1828,(R (R Z7736 u44 44) u108 108),Z1828,Z1828⟩,(R u127 Z2850 127),Z3854⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z6909,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,Z2144,(R Z3096 u44 44),(R (R Z4768 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4899,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z972,(R (R Z7002 u40 40) u104 104),Z972,Z972⟩,(R Z2186 u108 108),Z3149⟩,⟨⟨(R Z189 u76 76),(R (R Z5206 u22 22) u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u26 Z1238 26),(R (R Z7163 u44 44) u108 108),(R u26 Z1238 26),(R u26 Z1238 26)⟩,(R u49 Z2509 49),Z3351⟩,⟨⟨(R u65 Z447 65),(R (R Z5399 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z7394,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,Z2673,Z3651⟩,⟨⟨(R u94 Z711 94),(R (R Z6772 u40 40) u104 104),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1918 u102 102),Z7767,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u113 Z2958 113),Z3884⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4946 u22 22) u76 76) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z998,Z7035,Z998,Z998⟩,(R Z2319 u47 47),(R Z3202 u30 30)⟩,⟨⟨(R u65 Z239 65),(R (R Z5314 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1304 26),Z7225,(R u26 Z1304 26),(R u26 Z1304 26)⟩,(R u113 Z2537 113),Z3445⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5477 u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1735,Z7604,Z1735,Z1735⟩,(R u49 Z2718 49),Z3716⟩,⟨⟨(R u79 Z747 79),Z6826,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1977,(R (R (R (R Z7825 u40 40) u44 44) u104 104) u108 108),Z1977,Z1977⟩,Z3008,(R (R Z4274 u22 22) u86 86)⟩⟩,⟨⟨⟨Z87,Z5066,Z87,Z87⟩,⟨Z1023,(R (R Z7100 u40 40) u104 104),Z1023,Z1023⟩,Z2357,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z308 15),(R (R Z5346 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1389 u95 95),Z7268,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u113 Z2571 113),Z3498⟩,⟨⟨Z579,(R Z5807 u102 102),Z579,Z579⟩,⟨Z1789,(R (R Z7655 u44 44) u108 108),Z1789,Z1789⟩,(R (R Z2801 u86 86) u120 120),Z3769⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z6882,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2116,Z7852,Z2116,Z2116⟩,(R u127 Z3057 127),(R (R Z4305 u22 22) u86 86)⟩⟩,⟨⟨⟨Z150,Z5172,Z150,Z150⟩,⟨Z1174,Z7134,Z1174,Z1174⟩,Z2386,(R u63 Z3267 63)⟩,⟨⟨(R u24 Z359 24),(R (R Z5378 u22 22) u86 86),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1429,(R (R Z7300 u40 40) u104 104),Z1429,Z1429⟩,(R u113 Z2633 113),Z3572⟩,⟨⟨(R u79 Z656 79),Z6735,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1847,Z7746,Z1847,Z1847⟩,(R u24 Z2866 24),Z3861⟩,⟨⟨Z922,Z6916,Z922,Z922⟩,Z2154,Z3106,(R (R Z4786 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4919 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z976 24),Z7013,(R u24 Z976 24),(R u24 Z976 24)⟩,(R (R Z2212 u44 44) u47 47),(R u127 Z3154 127)⟩,⟨⟨Z194,Z5241,Z194,Z194⟩,⟨(R Z1283 u90 90),Z7167,(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u113 Z2525 113),Z3375⟩,⟨⟨Z455,(R (R Z5404 u22 22) u86 86),Z455,Z455⟩,⟨(R u96 (R u94 Z1645 94) 96),Z7452,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,Z2687,Z3658⟩,⟨⟨(R u94 Z717 94),Z6778,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1923,(R (R Z7780 u40 40) u104 104),Z1923,Z1923⟩,Z2977,(R (R Z3988 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4950 u22 22) u76 76) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1005,(R (R Z7048 u44 44) u108 108),Z1005,Z1005⟩,(R Z2342 u111 111),(R u94 Z3212 94)⟩,⟨⟨(R Z271 u22 22),(R (R Z5320 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1341,Z7235,Z1341,Z1341⟩,(R u49 Z2543 49),Z3456⟩,⟨⟨Z512,Z5591,Z512,Z512⟩,⟨Z1753,(R (R Z7624 u44 44) u108 108),Z1753,Z1753⟩,(R u113 Z2732 113),Z3724⟩,⟨⟨Z758,(R (R Z6843 u44 44) u108 108),Z758,Z758⟩,⟨Z2015,(R (R Z7830 u40 40) u104 104),Z2015,Z2015⟩,(R Z3016 u90 90),(R (R Z4282 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5078 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1064,Z7105,Z1064,Z1064⟩,Z2361,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z318 15),(R (R Z5350 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1394,(R (R Z7275 u40 40) u104 104),Z1394,Z1394⟩,(R u113 Z2575 113),Z3517⟩,⟨⟨(R Z589 u44 44),(R Z5816 u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1812,(R (R Z7671 u40 40) u104 104),Z1812,Z1812⟩,(R (R (R Z2805 u86 86) u102 102) u120 120),Z3799⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6891,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2130,Z3071,(R Z4733 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z5190 u120 120),Z159,Z159⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z7140 u44 44) u108 108),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R Z2400 u102 102),(R u127 Z3291 127)⟩,⟨⟨Z390,(R (R (R Z5383 u22 22) u86 86) u102 102),Z390,Z390⟩,⟨Z1466,Z7331,Z1466,Z1466⟩,Z2647,Z3589⟩,⟨⟨Z671,Z6746,Z671,Z671⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7752 u40 40) u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R Z2880 u40 40),Z3868⟩,⟨⟨Z948,Z6969,Z948,Z948⟩,Z2168,Z3115,(R (R Z4791 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4796 u22 22) u86 86) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z964,Z6980,Z964,Z964⟩,Z2179,(R Z3122 u108 108)⟩,⟨⟨Z174,(R (R (R Z5199 u22 22) u86 86) u102 102),Z174,Z174⟩,⟨(R (R u24 (R Z1203 u22 22) 24) u32 32),(R (R (R (R Z7153 u40 40) u44 44) u104 104) u108 108),(R (R u24 (R Z1203 u22 22) 24) u32 32),(R (R u24 (R Z1203 u22 22) 24) u32 32)⟩,(R (R Z2478 u40 40) u47 47),(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R (R Z5388 u22 22) u86 86) u102 102),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u94 Z1478 94),(R (R Z7363 u40 40) u104 104),(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2664,Z3620⟩,⟨⟨(R Z694 u30 30),Z6754,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7759 u44 44) u108 108),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u113 Z2943 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z982 24),(R (R Z7020 u40 40) u104 104),(R u24 Z982 24),(R u24 Z982 24)⟩,(R (R Z2238 u108 108) u111 111),(R u127 Z3166 127)⟩,⟨⟨(R u65 Z221 65),(R Z5295 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1291 26),(R (R Z7183 u44 44) u108 108),(R u26 Z1291 26),(R u26 Z1291 26)⟩,(R u113 Z2530 113),Z3395⟩,⟨⟨(R u26 Z473 26),(R (R Z5410 u22 22) u86 86),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7573 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2695 u120 120),Z3682⟩,⟨⟨(R u15 Z731 15),(R (R Z6811 u40 40) u104 104),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1933,(R (R Z7800 u40 40) u104 104),Z1933,Z1933⟩,(R u26 Z2984 26),(R (R Z4190 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5022 u76 76) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1016,Z7065,Z1016,Z1016⟩,Z2348,(R u94 Z3219 94)⟩,⟨⟨(R Z294 u86 86),(R (R Z5325 u22 22) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1369,Z7253,Z1369,Z1369⟩,(R u49 Z2548 49),Z3465⟩,⟨⟨(R u79 Z550 79),(R Z5650 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1765,Z7630,Z1765,Z1765⟩,(R u113 Z2744 113),Z3760⟩,⟨⟨(R u15 Z765 15),(R (R Z6867 u40 40) u104 104),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2083,Z7839,Z2083,Z2083⟩,(R u63 Z3036 63),(R (R Z4298 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1075,Z7116,Z1075,Z1075⟩,Z2366,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z335 79),(R (R Z5358 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1404,(R (R Z7286 u44 44) u108 108),Z1404,Z1404⟩,(R u49 Z2598 49),Z3547⟩,⟨⟨(R u15 Z622 15),Z6721,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1818,Z7684,Z1818,Z1818⟩,(R u127 Z2846 127),Z3828⟩,⟨⟨(R Z887 u22 22),Z6899,(R Z887 u22 22),(R Z887 u22 22)⟩,Z2141,Z3093,(R (R Z4748 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4835 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,Z6997,Z969,Z969⟩,(R Z2183 u108 108),(R u63 Z3127 63)⟩,⟨⟨Z183,(R (R Z5203 u22 22) u86 86),Z183,Z183⟩,⟨(R (R u24 (R Z1208 u22 22) 24) u32 32),(R (R Z7158 u44 44) u108 108),(R (R u24 (R Z1208 u22 22) 24) u32 32),(R (R u24 (R Z1208 u22 22) 24) u32 32)⟩,(R (R Z2503 u108 108) u111 111),Z3320⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5394 u22 22) u86 86) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1482 94),(R (R Z7381 u40 40) u104 104),(R u94 Z1482 94),(R u94 Z1482 94)⟩,Z2670,Z3641⟩,⟨⟨(R u94 Z703 94),Z6762,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1894,Z7764,Z1894,Z1894⟩,(R u113 Z2953 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z987 24),(R (R Z7029 u44 44) u108 108),(R u24 Z987 24),(R u24 Z987 24)⟩,Z2305,(R Z3199 u30 30)⟩,⟨⟨(R u65 Z232 65),(R Z5310 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1298 26),(R (R Z7222 u44 44) u108 108),(R u26 Z1298 26),(R u26 Z1298 26)⟩,(R u113 Z2534 113),Z3436⟩,⟨⟨Z492,(R (R (R Z5415 u22 22) u86 86) u120 120),Z492,Z492⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7592 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2706 49),Z3688⟩,⟨⟨(R u79 Z742 79),Z6817,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1943,(R (R (R (R Z7818 u40 40) u44 44) u104 104) u108 108),Z1943,Z1943⟩,Z3002,(R (R Z4256 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5051 u76 76) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1020,Z7097,Z1020,Z1020⟩,Z2352,(R u94 Z3223 94)⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z5343 u22 22) u86 86) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1376,(R (R Z7258 u40 40) u104 104),Z1376,Z1376⟩,(R u113 Z2568 113),Z3491⟩,⟨⟨(R u79 Z557 79),(R Z5798 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1782,(R (R Z7647 u44 44) u108 108),Z1782,Z1782⟩,(R Z2775 u22 22),Z3764⟩,⟨⟨(R u79 Z788 79),(R (R Z6876 u44 44) u108 108),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2112,(R (R Z7848 u44 44) u108 108),Z2112,Z2112⟩,(R u127 Z3050 127),(R (R (R Z4302 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5124 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1155 u31 31),Z7131,(R Z1155 u31 31),(R Z1155 u31 31)⟩,Z2378,Z3264⟩,⟨⟨Z349,(R (R Z5375 u22 22) u86 86),Z349,Z349⟩,⟨Z1414,Z7290,Z1414,Z1414⟩,(R u113 Z2623 113),Z3564⟩,⟨⟨(R u79 Z646 79),Z6729,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1834,(R (R Z7741 u40 40) u104 104),Z1834,Z1834⟩,(R u127 Z2852 127),Z3858⟩,⟨⟨(R Z914 u90 90),(R (R Z6910 u40 40) u104 104),(R Z914 u90 90),(R Z914 u90 90)⟩,Z2145,(R Z3097 u44 44),Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4901 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,(R (R Z7009 u40 40) u104 104),Z973,Z973⟩,Z2187,(R u127 Z3151 127)⟩,⟨⟨(R Z191 u76 76),(R (R Z5207 u22 22) u86 86),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1273,(R (R Z7164 u44 44) u108 108),Z1273,Z1273⟩,(R u49 Z2510 49),Z3352⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5400 u22 22) u86 86) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z7397,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,Z2681,Z3652⟩,⟨⟨(R u94 Z714 94),(R (R Z6774 u44 44) u108 108),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1919 u102 102),Z7768,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2961,Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,Z7036,Z999,Z999⟩,Z2326,(R Z3203 u30 30)⟩,⟨⟨Z247,(R (R Z5315 u22 22) u86 86),Z247,Z247⟩,⟨(R u26 Z1308 26),(R (R Z7231 u40 40) u104 104),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u113 Z2540 113),Z3451⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z5490,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1736,(R (R (R (R Z7613 u40 40) u44 44) u104 104) u108 108),Z1736,Z1736⟩,(R u49 Z2719 49),Z3719⟩,⟨⟨(R u79 Z748 79),Z6827,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1998 u40 40) u47 47),(R (R (R (R Z7826 u40 40) u44 44) u104 104) u108 108),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,(R Z3013 u90 90),(R (R Z4276 u22 22) u86 86)⟩⟩,⟨⟨⟨Z88,(R Z5070 u120 120),Z88,Z88⟩,⟨(R Z1046 u22 22),(R (R Z7102 u44 44) u108 108),(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2358,(R u63 Z3234 63)⟩,⟨⟨(R u15 Z309 15),(R (R Z5347 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1390 u95 95),Z7270,(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u113 Z2572 113),Z3500⟩,⟨⟨Z586,(R Z5810 u102 102),Z586,Z586⟩,⟨Z1796,Z7665,Z1796,Z1796⟩,(R (R (R Z2802 u86 86) u102 102) u120 120),Z3771⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6883,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2121,(R u127 Z3061 127),(R (R Z4306 u22 22) u86 86)⟩⟩,⟨⟨⟨Z152,Z5174,Z152,Z152⟩,⟨(R (R Z1176 u88 88) u95 95),Z7135,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,Z2387,(R u63 Z3269 63)⟩,⟨⟨(R u24 Z365 24),(R (R (R Z5379 u22 22) u86 86) u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u96 Z1438 96),Z7322,(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R u113 Z2634 113),Z3575⟩,⟨⟨(R u79 Z657 79),Z6738,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1848,(R (R (R (R Z7749 u40 40) u44 44) u104 104) u108 108),Z1848,Z1848⟩,(R u24 Z2872 24),Z3862⟩,⟨⟨Z939,(R (R Z6925 u40 40) u104 104),Z939,Z939⟩,Z2155,Z3108,(R (R Z4787 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4921 u22 22) u76 76) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z977 24),Z7014,(R u24 Z977 24),(R u24 Z977 24)⟩,(R (R Z2214 u44 44) u47 47),(R u127 Z3162 127)⟩,⟨⟨(R u1 Z200 1),(R Z5244 u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1285 u90 90),Z7168,(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u113 Z2526 113),Z3378⟩,⟨⟨Z459,(R (R (R Z5405 u22 22) u86 86) u120 120),Z459,Z459⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R (R (R (R Z7469 u40 40) u44 44) u104 104) u108 108),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,Z2688,Z3661⟩,⟨⟨Z719,Z6785,Z719,Z719⟩,⟨Z1929,(R (R Z7781 u40 40) u104 104),Z1929,Z1929⟩,(R u26 Z2978 26),(R (R (R Z4058 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1006,Z7050,Z1006,Z1006⟩,(R Z2343 u111 111),(R u94 Z3213 94)⟩,⟨⟨(R Z272 u22 22),(R (R Z5321 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1362 u31 31),Z7236,(R Z1362 u31 31),(R Z1362 u31 31)⟩,(R u49 Z2544 49),Z3458⟩,⟨⟨(R u15 Z517 15),(R Z5595 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1759 u102 102),(R (R Z7625 u44 44) u108 108),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u113 Z2733 113),Z3733⟩,⟨⟨(R u15 Z759 15),Z6847,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z7831 u40 40) u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R Z3017 u90 90),(R (R Z4284 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1070 u86 86),Z7106,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2362,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z5351 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1396 26),(R (R Z7276 u40 40) u104 104),(R u26 Z1396 26),(R u26 Z1396 26)⟩,(R u113 Z2576 113),Z3519⟩,⟨⟨(R Z590 u44 44),(R Z5847 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1813,(R (R Z7672 u40 40) u104 104),Z1813,Z1813⟩,Z2806,Z3800⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6893,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2133,Z3080,(R Z4734 u76 76)⟩⟩,⟨⟨⟨Z160,(R (R Z5193 u22 22) u86 86),Z160,Z160⟩,⟨(R u24 Z1188 24),Z7144,(R u24 Z1188 24),(R u24 Z1188 24)⟩,Z2454,(R u127 Z3293 127)⟩,⟨⟨(R Z400 u88 88),(R (R (R Z5384 u22 22) u86 86) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1468 u30 30) u31 31),(R (R Z7336 u40 40) u104 104),(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,Z2652,Z3591⟩,⟨⟨Z676,Z6747,Z676,Z676⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7753 u40 40) u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2912,Z3869⟩,⟨⟨Z949,Z6972,Z949,Z949⟩,Z2169,(R Z3118 u108 108),(R (R Z4792 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4797 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z965,Z6993,Z965,Z965⟩,Z2180,(R Z3123 u108 108)⟩,⟨⟨Z177,(R (R Z5200 u22 22) u86 86),Z177,Z177⟩,⟨(R (R u24 (R Z1204 u22 22) 24) u32 32),(R (R Z7155 u40 40) u104 104),(R (R u24 (R Z1204 u22 22) 24) u32 32),(R (R u24 (R Z1204 u22 22) 24) u32 32)⟩,(R (R (R Z2479 u40 40) u44 44) u47 47),Z3317⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1479 94),(R (R Z7370 u40 40) u104 104),(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z2665,Z3632⟩,⟨⟨(R Z695 u30 30),(R (R Z6757 u40 40) u104 104),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1871,(R (R Z7760 u44 44) u108 108),Z1871,Z1871⟩,(R u113 Z2946 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4939 u22 22) u76 76) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z983 24),(R (R Z7021 u40 40) u104 104),(R u24 Z983 24),(R u24 Z983 24)⟩,(R (R Z2240 u108 108) u111 111),Z3177⟩,⟨⟨(R u65 Z225 65),(R Z5300 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1292 26),Z7185,(R u26 Z1292 26),(R u26 Z1292 26)⟩,(R u113 Z2531 113),Z3432⟩,⟨⟨Z474,(R (R (R Z5412 u22 22) u86 86) u120 120),Z474,Z474⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7574,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2696 u120 120),Z3683⟩,⟨⟨(R u15 Z732 15),(R (R Z6813 u44 44) u108 108),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1934,(R (R Z7801 u40 40) u104 104),Z1934,Z1934⟩,Z2992,(R (R Z4191 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5033 u76 76) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1017 u88 88),Z7067,(R Z1017 u88 88),(R Z1017 u88 88)⟩,Z2349,Z3220⟩,⟨⟨(R Z295 u102 102),(R (R Z5326 u22 22) u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1370,Z7254,Z1370,Z1370⟩,(R u49 Z2549 49),Z3467⟩,⟨⟨(R u79 Z551 79),(R Z5651 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1770,Z7631,Z1770,Z1770⟩,(R u113 Z2745 113),Z3761⟩,⟨⟨(R u15 Z767 15),(R (R Z6868 u40 40) u104 104),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2084,(R (R Z7845 u44 44) u108 108),Z2084,Z2084⟩,(R u63 Z3037 63),(R (R Z4299 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5086 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,Z7117,Z1129,Z1129⟩,Z2367,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z5359 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1408 26),Z7287,(R u26 Z1408 26),(R u26 Z1408 26)⟩,(R u49 Z2610 49),Z3550⟩,⟨⟨(R u15 Z634 15),(R (R Z6724 u40 40) u104 104),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1821,Z7685,Z1821,Z1821⟩,(R u127 Z2847 127),Z3829⟩,⟨⟨Z906,Z6904,Z906,Z906⟩,Z2142,(R Z3094 u44 44),(R (R Z4752 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4887,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,Z6999,Z970,Z970⟩,(R Z2184 u108 108),(R u63 Z3128 63)⟩,⟨⟨Z186,(R (R Z5204 u22 22) u86 86),Z186,Z186⟩,⟨Z1235,Z7159,Z1235,Z1235⟩,(R (R Z2504 u104 104) u111 111),Z3321⟩,⟨⟨(R u65 Z441 65),(R (R Z5395 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1499 u95 95),(R (R Z7389 u44 44) u108 108),(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2671,Z3642⟩,⟨⟨(R u94 Z705 94),Z6763,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1896,Z7765,Z1896,Z1896⟩,(R u113 Z2955 113),Z3882⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z988 24),(R (R Z7030 u44 44) u108 108),(R u24 Z988 24),(R u24 Z988 24)⟩,Z2313,(R Z3200 u30 30)⟩,⟨⟨(R u65 Z233 65),(R Z5311 u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1302 26),Z7223,(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R u113 Z2535 113),Z3437⟩,⟨⟨Z503,(R (R (R Z5416 u22 22) u86 86) u120 120),Z503,Z503⟩,⟨Z1712,Z7594,Z1712,Z1712⟩,(R u49 Z2707 49),Z3703⟩,⟨⟨(R u79 Z743 79),(R (R Z6822 u40 40) u104 104),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1944,(R (R (R (R Z7823 u40 40) u44 44) u104 104) u108 108),Z1944,Z1944⟩,Z3003,(R (R Z4262 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5054 u76 76) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1021 u88 88),Z7098,(R Z1021 u88 88),(R Z1021 u88 88)⟩,Z2354,Z3224⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5344 u22 22) u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1382,(R (R Z7260 u44 44) u108 108),Z1382,Z1382⟩,(R u113 Z2569 113),Z3495⟩,⟨⟨(R Z562 u76 76),(R Z5800 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1783,Z7650,Z1783,Z1783⟩,(R Z2778 u22 22),Z3765⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R Z6877 u44 44) u108 108),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2113,Z7850,Z2113,Z2113⟩,(R u127 Z3051 127),(R (R (R Z4303 u22 22) u86 86) u120 120)⟩⟩,⟨⟨⟨Z141,Z5150,Z141,Z141⟩,⟨Z1168,(R (R Z7132 u44 44) u108 108),Z1168,Z1168⟩,Z2380,(R u63 Z3265 63)⟩,⟨⟨Z353,(R (R Z5376 u22 22) u86 86),Z353,Z353⟩,⟨(R u96 Z1425 96),Z7291,(R u96 Z1425 96),(R u96 Z1425 96)⟩,(R u113 Z2624 113),Z3566⟩,⟨⟨(R u79 Z647 79),Z6730,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z7743 u44 44) u108 108),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,(R Z2855 u120 120),Z3859⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z6912 u44 44) u108 108),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,Z2146,Z3099,Z4780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z974,(R (R Z7011 u44 44) u108 108),Z974,Z974⟩,(R Z2188 u108 108),(R u127 Z3152 127)⟩,⟨⟨(R Z192 u76 76),Z5209,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1274,(R (R Z7165 u44 44) u108 108),Z1274,Z1274⟩,(R u49 Z2514 49),Z3357⟩,⟨⟨(R u65 Z450 65),(R (R Z5401 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R Z7427 u40 40) u104 104),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,Z2682,Z3654⟩,⟨⟨Z715,Z6776,Z715,Z715⟩,⟨(R Z1920 u102 102),(R (R (R (R Z7777 u40 40) u44 44) u104 104) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2965,Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1000,Z7043,Z1000,Z1000⟩,Z2329,Z3208⟩,⟨⟨Z262,(R (R Z5317 u22 22) u86 86),Z262,Z262⟩,⟨(R (R u26 Z1311 26) u30 30),(R (R Z7233 u44 44) u108 108),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,Z2541,Z3452⟩,⟨⟨(R Z510 u90 90),Z5504,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1737,(R (R Z7616 u40 40) u104 104),Z1737,Z1737⟩,(R u113 Z2727 113),Z3721⟩,⟨⟨(R u79 Z751 79),Z6839,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z7827 u40 40) u104 104),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R Z3014 u90 90),(R (R (R Z4278 u22 22) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5073 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1048 u22 22),Z7103,(R Z1048 u22 22),(R Z1048 u22 22)⟩,Z2359,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z314 15),(R (R Z5348 u22 22) u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1392 u95 95),(R (R (R (R Z7273 u40 40) u44 44) u104 104) u108 108),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u113 Z2573 113),Z3501⟩,⟨⟨(R Z587 u44 44),(R Z5812 u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1798,(R (R (R (R Z7668 u40 40) u44 44) u104 104) u108 108),Z1798,Z1798⟩,(R (R (R Z2803 u86 86) u102 102) u120 120),Z3793⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6884,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2122,(R u127 Z3063 127),(R (R Z4307 u22 22) u86 86)⟩⟩,⟨⟨⟨Z156,Z5176,Z156,Z156⟩,⟨(R (R Z1177 u88 88) u95 95),Z7136,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,Z2390,(R u63 Z3270 63)⟩,⟨⟨(R Z375 u40 40),(R (R Z5380 u22 22) u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z7327 u44 44) u108 108),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,(R u113 Z2635 113),Z3578⟩,⟨⟨(R u79 Z658 79),(R (R Z6743 u44 44) u108 108),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1854,(R (R Z7750 u40 40) u104 104),Z1854,Z1854⟩,(R u24 Z2874 24),Z3863⟩,⟨⟨Z940,Z6943,Z940,Z940⟩,Z2156,Z3110,(R (R Z4789 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4922 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z978,(R (R (R (R Z7017 u40 40) u44 44) u104 104) u108 108),Z978,Z978⟩,Z2229,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z201 1),Z5251,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1286 u90 90),Z7169,(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2527 113),Z3380⟩,⟨⟨(R u26 Z462 26),(R (R Z5406 u22 22) u86 86),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7471 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2689,Z3665⟩,⟨⟨(R u15 Z726 15),(R (R Z6786 u40 40) u104 104),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1930,(R (R Z7788 u44 44) u108 108),Z1930,Z1930⟩,(R u26 Z2980 26),(R (R (R Z4060 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4962 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1010,Z7051,Z1010,Z1010⟩,(R Z2344 u111 111),Z3214⟩,⟨⟨(R Z273 u22 22),(R (R Z5322 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1363 u31 31),Z7249,(R Z1363 u31 31),(R Z1363 u31 31)⟩,(R u49 Z2545 49),Z3460⟩,⟨⟨(R u15 Z518 15),Z5632,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1761 u102 102),(R (R Z7626 u44 44) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u113 Z2738 113),Z3756⟩,⟨⟨(R u15 Z760 15),(R (R Z6849 u40 40) u104 104),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z7832 u40 40) u104 104),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z3018,(R (R Z4288 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5081 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1071 u86 86),(R (R Z7111 u40 40) u104 104),(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2363,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1397 26),(R (R Z7277 u40 40) u104 104),(R u26 Z1397 26),(R u26 Z1397 26)⟩,(R u113 Z2577 113),Z3536⟩,⟨⟨(R Z591 u44 44),(R Z5872 u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1814,(R (R Z7679 u44 44) u108 108),Z1814,Z1814⟩,(R u63 Z2814 63),Z3813⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6894 u40 40) u104 104),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2134,Z3082,(R (R (R Z4735 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨Z161,(R (R Z5195 u22 22) u86 86),Z161,Z161⟩,⟨(R u24 Z1189 24),(R (R Z7147 u44 44) u108 108),(R u24 Z1189 24),(R u24 Z1189 24)⟩,(R (R (R Z2475 u40 40) u44 44) u47 47),(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R Z401 u104 104),(R (R (R Z5385 u22 22) u86 86) u102 102),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z7338 u44 44) u108 108),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,Z2655,Z3593⟩,⟨⟨Z680,Z6748,Z680,Z680⟩,⟨(R Z1867 u104 104),(R (R Z7754 u44 44) u108 108),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u49 Z2920 49),Z3873⟩,⟨⟨Z950,Z6974,Z950,Z950⟩,Z2170,Z3119,(R (R Z4793 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25087 ok25087)
