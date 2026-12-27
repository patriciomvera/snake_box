import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s34148 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260685) (lf 107764085456946) (lf 57349)) (node (lf 121506572230805) (lf 136352529055840) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489704943750) (lf 9298276008120105762874) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 122608834707526) (lf 1925227) (lf 1925227))) (node (node (lf 92919001325703) (lf 3408193) (lf 7748515314347014651954) (lf 92919001325703)) (node (lf 88859811084653856798556166) (lf 92369177608216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 133605361377491) (lf 1117010363385905238) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926084186193) (lf 9002776794681489833992) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 13892706443) (lf 3309933) (lf 8117477227315245695044) (lf 13892706443)) (node (lf 96218744414351) (lf 1116978477548437532) (lf 96218744414351) (lf 96218744414351)) (node (lf 104576584825608357357961242) (lf 882786897200971796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986798647) (lf 882782497342455820) (lf 7986798647) (lf 7986798647))) (node (node (lf 5838659603) (lf 981891931620196380) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550600218) (lf 11543248940) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 15839256684) (lf 1925351) (lf 1925351)) (node (lf 141304224719069) (lf 1044916484390223892) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1597575) (lf 3522841) (lf 16376070260) (lf 1597575)) (node (lf 221207) (lf 92368640737296) (lf 221207) (lf 221207)) (node (lf 12175328519691862294538) (lf 131948912312384) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 115461539381328) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 3293511) (lf 107764488110140) (lf 2885804043)) (node (lf 57727112241161) (lf 116558433779736) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995510293) (lf 14966390792) (lf 51132995510293) (lf 51132995510293)) (node (lf 1990771) (lf 9002812823478508863496) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 3375481) (lf 8117513257211776352326) (lf 720655664502898824)) (node (lf 16308986035) (lf 1080949679992864796) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057755) (lf 1004396186532397094) (lf 68725987057755) (lf 68725987057755)) (node (lf 1693419988264583272) (lf 8117513225325939146764) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1261021641035644936) (lf 963877534318641198) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 68723839311901) (lf 8855401020266358947884) (lf 68723839311901) (lf 68723839311901)) (node (lf 1908965) (lf 1044932977064665138) (lf 1908965) (lf 1908965)) (node (lf 115457138689183988937637950) (lf 9003056024455457079316) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10000375941) (lf 3260715) (lf 129755526299716) (lf 10000375941)) (node (lf 1564823) (lf 9664200720) (lf 1564823) (lf 1564823)) (node (lf 100949364644900102929465358) (lf 136353669906516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063399416036) (lf 1099005865245966440) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 15944059559947) (lf 3342675) (lf 990907379091210322) (lf 15944059559947)) (node (lf 32438747504683) (lf 92369446043676) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443416725) (lf 1098983321566609416) (lf 16443416725) (lf 16443416725)) (node (lf 16846315699) (lf 8707908112678497615880) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 7822257249148155150376) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053717661) (lf 860285396771553322) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445854497302812360888) (lf 8560054943508725055508) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6789122479188201341064) (lf 1597504) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11806492703664705601568) (lf 102266795671606) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257863) (lf 134153237889140) (lf 15638257863) (lf 15638257863)) (node (lf 2105473) (lf 882796791798988838) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 120960372670546) (lf 13355786375)) (node (lf 10805813401) (lf 8855391997673941401616) (lf 10805813401) (lf 10805813401)) (node (lf 1513271052884099088) (lf 138555109113976) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194347) (lf 6567707497755597504520) (lf 16175194347) (lf 16175194347))) (node (node (lf 702640716170477700) (lf 3440993) (lf 115454224498748) (lf 702640716170477700)) (node (lf 33538124898317) (lf 100066027552796) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430036119) (lf 1004418175020449804) (lf 14430036119) (lf 14430036119)) (node (lf 139104664576213) (lf 107761535320076) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10537312403) (lf 878301993096364056) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 8855392010868080934952) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12986944728738600452128) (lf 13153894463) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 68727732084845) (lf 801722102901522452) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8043618171440365453450) (lf 963883583041880142) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940565910645915652) (lf 954865381221597242) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145191) (lf 891820484734795844) (lf 16175145191) (lf 16175145191)) (node (lf 3187075) (lf 101166478917674) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548869) (lf 3490065) (lf 127555295051826) (lf 548869)) (node (lf 121506840682637) (lf 5756068777307456864272) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630345) (lf 14630469696) (lf 1630345) (lf 1630345)) (node (lf 7315742763) (lf 990900782491205702) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731907717) (lf 3522881) (lf 7453376416366379712562) (lf 9731907717)) (node (lf 127005338443943) (lf 774702705234247704) (lf 127005338443943) (lf 127005338443943)) (node (lf 8043744303020015894674) (lf 122606687084582) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577312605488510992464) (lf 107761266884616) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600842263877932630150) (lf 3375473) (lf 1062957271447371844) (lf 7600842263877932630150)) (node (lf 855780147877691534) (lf 117658213859356) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003542139083) (lf 909832138022010900) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130775) (lf 7305793435686459179020) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893319) (lf 878304193193394216) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998078634) (lf 94564442964012) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925315) (lf 16376389748) (lf 1925315) (lf 1925315)) (node (lf 1153060609606975724) (lf 7748515297854340235284) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 873778601320824964) (lf 3359007) (lf 655420) (lf 873778601320824964)) (node (lf 516111) (lf 6862963493724590800912) (lf 516111) (lf 516111)) (node (lf 1053962173398212802) (lf 1135043453861691456) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016824881924623630630956) (lf 990907373118521426) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5033517067) (lf 3244363) (lf 127555697705020) (lf 5033517067)) (node (lf 12416524455) (lf 131951596797976) (lf 12416524455) (lf 12416524455)) (node (lf 14832804051) (lf 882810539452432392) (lf 14832804051) (lf 14832804051)) (node (lf 7852679219) (lf 1062924286098374664) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662154376) (lf 3506553) (lf 9003002010946742485066) (lf 87970662154376)) (node (lf 1089973376620322962) (lf 9298239962830412316700) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725718605853) (lf 122607895887910) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712130805) (lf 8707908114877520871436) (lf 16712130805) (lf 16712130805))) (node (node (lf 10268893333) (lf 927848737836482614) (lf 10268893333) (lf 10268893333)) (node (lf 11658900734477227884572) (lf 102266258800686) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16443547845) (lf 107764958822468) (lf 16443547845) (lf 16443547845)) (node (lf 2105567) (lf 11140562982) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221666949) (lf 3391789) (lf 127556637229126) (lf 13221666949)) (node (lf 8191210140627507527822) (lf 113259361976336) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532684431) (lf 131955757547606) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135037413930598572) (lf 76974940848136) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9887652990688889487364) (lf 3424599) (lf 1098999267706437724) (lf 9887652990688889487364)) (node (lf 96218878664843) (lf 774704902110019612) (lf 96218878664843) (lf 96218878664843)) (node (lf 9003002017000365523092) (lf 1004393985764278284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867123) (lf 6567707499954620760076) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7748434236364146507923) (lf 107212852977692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 954855485616947240) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553297944732) (lf 1004418177033715754) (lf 138553297944732) (lf 138553297944732)) (node (lf 8255135803) (lf 107762072190996) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 136352529055808) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 116560447045686) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 108858027065404) (lf 16577781959) (lf 16577781959)) (node (lf 8658067521) (lf 97867943788586) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 129757136912476) (lf 13355901063)) (node (lf 319523) (lf 1116971880478933008) (lf 319523) (lf 319523)) (node (lf 63228026216531) (lf 8855392031758801862734) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040943823) (lf 8117233999950018412552) (lf 16040943823) (lf 16040943823))) (node (node (lf 774704907479523460) (lf 3539297) (lf 990907372917112892) (lf 774704907479523460)) (node (lf 11068532865973856059404) (lf 102265050841116) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1761493) (lf 1098983321835044876) (lf 1761493) (lf 1761493)) (node (lf 139104933028053) (lf 127552744914956) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537345173) (lf 963877532842246168) (lf 10537345173) (lf 10537345173)) (node (lf 16711622839) (lf 1134999473396383784) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 13288333382) (lf 843877) (lf 843877)) (node (lf 70926889558077) (lf 882806691967041556) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 51129237069845) (lf 1135020368882270286) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630279) (lf 1135009369000771642) (lf 1630279) (lf 1630279)) (node (lf 15638257833) (lf 107758515519556) (lf 15638257833) (lf 15638257833)) (node (lf 3260675) (lf 990885382684377130) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 548875) (lf 3227925) (lf 13154844740) (lf 548875)) (node (lf 990879889489084564) (lf 6862891436130552741904) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1908873) (lf 16912449600) (lf 1908873) (lf 1908873)) (node (lf 15906726091) (lf 1098987173548294214) (lf 15906726091) (lf 15906726091))) (node (node (lf 92919001391241) (lf 3227973) (lf 945853783786258482) (lf 92919001391241)) (node (lf 127005875364007) (lf 783709904489005080) (lf 127005875364007) (lf 127005875364007)) (node (lf 1744981) (lf 14965932095) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 129751499767816) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44532435656713) (lf 3506545) (lf 8707809066472044118084) (lf 44532435656713)) (node (lf 8781505959233624260750) (lf 136349911810076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003407855771) (lf 945860935041040404) (lf 138003407855771) (lf 138003407855771)) (node (lf 16577781975) (lf 8117450174931155845132) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159239) (lf 878304193461829676) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026797) (lf 113261241024556) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315726437) (lf 97862910705714) (lf 7315726437) (lf 7315726437)) (node (lf 1153060609204256988) (lf 9002893894868871446548) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 4630585349) (lf 3522847) (lf 15838576700) (lf 4630585349)) (node (lf 1319055) (lf 8855211853688846254096) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 13825212494) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314358828) (lf 1062972121699680338) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13624254603) (lf 3178833) (lf 945863686236028996) (lf 13624254603)) (node (lf 128105521160359) (lf 954846690329395224) (lf 128105521160359) (lf 128105521160359)) (node (lf 121510330785989) (lf 1004411577682149384) (lf 121510330785989) (lf 121510330785989)) (node (lf 7718199347) (lf 8117450172732132589576) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 3375485) (lf 9003074085033454960744) (lf 3422724115)) (node (lf 1466517) (lf 94569274638376) (lf 1466517) (lf 1466517)) (node (lf 68725718556701) (lf 122606687223846) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956283625) (lf 93468420816916) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88520954912905) (lf 1135014320695902262) (lf 88520954912905) (lf 88520954912905)) (node (lf 516155) (lf 113261375242286) (lf 516155) (lf 516155)) (node (lf 7449944167) (lf 111063493705802) (lf 7449944167) (lf 7449944167)) (node (lf 2056415) (lf 127554489745446) (lf 2056415) (lf 2056415)))) (node (node (node (lf 2617319431) (lf 3440943) (lf 127556905664586) (lf 2617319431)) (node (lf 4362346525) (lf 9664462864) (lf 4362346525) (lf 4362346525)) (node (lf 1071978770998018190) (lf 131956025983066) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211047) (lf 7231754255613330292744) (lf 7584211047) (lf 7584211047))) (node (node (lf 86321394720907) (lf 3440987) (lf 945863679390810172) (lf 86321394720907)) (node (lf 102816082649227) (lf 7895981168451274506268) (lf 102816082649227) (lf 102816082649227)) (node (lf 12618104422856248672326) (lf 105015709630476) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528306045013) (lf 7748299120674179547148) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10182728842672787832836) (lf 954870333050617872) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669463) (lf 116559507521576) (lf 135802102669463) (lf 135802102669463)) (node (lf 794719) (lf 12819251250) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 115458653700116) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 14631329882) (lf 10537361547) (lf 10537361547)) (node (lf 1630403) (lf 131953610063926) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 115455096930364) (lf 1908841) (lf 1908841)) (node (lf 8657969249) (lf 111062083518506) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13745036271623) (lf 3506491) (lf 134156257230956) (lf 13745036271623)) (node (lf 11611218053) (lf 6862891440528599253016) (lf 11611218053) (lf 11611218053)) (node (lf 102157552558725185994768402) (lf 1135020364117311566) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040714415) (lf 747672308961034248) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301723147) (lf 3309923) (lf 1062977062656868412) (lf 5301723147)) (node (lf 130303739125901) (lf 8855274910680699322396) (lf 130303739125901) (lf 130303739125901)) (node (lf 2040021) (lf 12819005460) (lf 2040021) (lf 2040021)) (node (lf 139104664461525) (lf 7305712370893166362636) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14295474325) (lf 878294296783290396) (lf 14295474325) (lf 14295474325)) (node (lf 16711622809) (lf 837764092986343468) (lf 16711622809) (lf 16711622809)) (node (lf 942187) (lf 1564752) (lf 942187) (lf 942187)) (node (lf 68726792364093) (lf 1044936278552674324) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537050976269) (lf 117660831187030) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504384708614) (lf 12483035194) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016101) (lf 1044942878508122180) (lf 16712016101) (lf 16712016101)) (node (lf 3326211) (lf 8117450191423830261802) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 14094368850) (lf 1204357)) (node (lf 270363) (lf 702640713149677584) (lf 270363) (lf 270363)) (node (lf 58829979607051) (lf 116554675683392) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846250187) (lf 1044946171204460618) (lf 16846250187) (lf 16846250187))) (node (node (lf 6198790635083801870468) (lf 3162439) (lf 8707809056576439468082) (lf 6198790635083801870468)) (node (lf 1035923583082487942) (lf 837753100017549336) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 64327135158341) (lf 1004384089891045384) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507124990184) (lf 801715505831755784) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10035389081661512728584) (lf 3277173) (lf 9003002007648207601732) (lf 10035389081661512728584)) (node (lf 12550856883) (lf 954848889352650780) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029609626) (lf 1044916484390510612) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2039929) (lf 7453376395475658784780) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 981891932693938220) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 131952938975276) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 909832140035276850) (lf 7315693637) (lf 7315693637)) (node (lf 1007735) (lf 8117513229723985657876) (lf 1007735) (lf 1007735)))) (node (node (node (lf 9463472261) (lf 3506473) (lf 13153992772) (lf 9463472261)) (node (lf 1269903) (lf 837748699823554576) (lf 1269903) (lf 1269903)) (node (lf 44535523106831) (lf 117661971955796) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091621) (lf 1062970465587028060) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624369291) (lf 3162451) (lf 111063023091786) (lf 13624369291)) (node (lf 15637749897) (lf 1116976278525444120) (lf 15637749897) (lf 15637749897)) (node (lf 16443482325) (lf 990866691188293640) (lf 16443482325) (lf 16443482325)) (node (lf 16443662515) (lf 8117513223126915891208) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (node (lf 2007225) (lf 9150359772062875484200) (lf 2007225) (lf 2007225)) (node (lf 12839492374438441811996) (lf 1062972118746890278) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17249018089) (lf 7453250299084138692628) (lf 17249018089) (lf 17249018089))) (node (node (lf 101715631349897) (lf 963877535123947578) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564855) (lf 136351119769646) (lf 1564855) (lf 1564855)) (node (lf 7986798663) (lf 127556168122472) (lf 7986798663) (lf 7986798663)) (node (lf 2023615) (lf 101166210318374) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4765048839) (lf 3227955) (lf 14764703824) (lf 4765048839)) (node (lf 6509830169) (lf 7822347307946563190800) (lf 6509830169) (lf 6509830169)) (node (lf 62127843434513) (lf 16643981408) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927759) (lf 8707493781512778776584) (lf 7449927759) (lf 7449927759))) (node (node (lf 95117487743109) (lf 3293533) (lf 909835981346619452) (lf 95117487743109)) (node (lf 1053937981860438154) (lf 95667980976156) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14430134471) (lf 1004410478438940684) (lf 14430134471) (lf 14430134471)) (node (lf 13724936101522781798484) (lf 93467883945996) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981046450943836164) (lf 1116999919636250640) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 136350717116456) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827035) (lf 1827000) (lf 1827035) (lf 1827035)) (node (lf 16846250171) (lf 134150351650836) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 16644595832) (lf 14698111123) (lf 14698111123)) (node (lf 1459221260487139394) (lf 981884780768084022) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13282196226605860044900) (lf 129749620613180) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249050865) (lf 127554758180906) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9740061023700435124228) (lf 3277117) (lf 990889780730888242) (lf 9740061023700435124228)) (node (lf 1876141) (lf 702645111196188696) (lf 1876141) (lf 1876141)) (node (lf 120410953392339) (lf 8855419056655101018196) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129856946257) (lf 7748398197666958622728) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731956871) (lf 3309929) (lf 7748524331441874059332) (lf 9731956871)) (node (lf 61026049777679) (lf 927827290380304412) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794139) (lf 122607895740436) (lf 1794139) (lf 1794139)) (node (lf 9298276040563618513108) (lf 101164465651724) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1677910035) (lf 13087506460) (lf 1677910035) (lf 1677910035)) (node (lf 33539064487963) (lf 837764095133827116) (lf 33539064487963) (lf 33539064487963)) (node (lf 1892581) (lf 14967079004) (lf 1892581) (lf 1892581)) (node (lf 139105067245805) (lf 909808493555843092) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127537679366701088780) (lf 1080983770423492698) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13893165191) (lf 8043735281518988918842) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803241) (lf 1062972120760156228) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326217) (lf 8707854088174666743850) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3293453) (lf 11946033202) (lf 90117)) (node (lf 121506572230797) (lf 138551552344160) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630405) (lf 13825065024) (lf 1630405) (lf 1630405)) (node (lf 7449976939) (lf 945864786217418822) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268778631) (lf 3440961) (lf 8117450195821876772914) (lf 10268778631)) (node (lf 88859811120682653817520134) (lf 9297915701458217795608) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120410953375891) (lf 1080983764853325914) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926084153425) (lf 97865662087176) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 11745222791) (lf 3342701) (lf 8560199085085080240196) (lf 11745222791)) (node (lf 131403384971431) (lf 1134992876326354972) (lf 131403384971431) (lf 131403384971431)) (node (lf 104576584825608357357895706) (lf 1004410478975811604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986667575) (lf 76971183144972) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838659591) (lf 107212853477404) (lf 5838659591) (lf 5838659591)) (node (lf 94905178124557991190806554) (lf 927836086473326636) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990887) (lf 15839518828) (lf 1990887) (lf 1990887)) (node (lf 141304224653533) (lf 7305793440084505690132) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1204363) (lf 3391773) (lf 13153894460) (lf 1204363)) (node (lf 221199) (lf 7822176171160722800656) (lf 221199) (lf 221199)) (node (lf 129207314800843) (lf 136347495694400) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722712109) (lf 122609640030288) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5033287691) (lf 3342663) (lf 12348686396) (lf 5033287691)) (node (lf 162730472685576) (lf 117657945423896) (lf 162730472685576) (lf 162730472685576)) (node (lf 64327672045589) (lf 860285394489851912) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986913395) (lf 101164197216264) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724123619464) (lf 3408249) (lf 9003002008747719229510) (lf 79724123619464)) (node (lf 16308920467) (lf 1116978477548699676) (lf 16308920467) (lf 16308920467)) (node (lf 53332555816989) (lf 12819152934) (lf 53332555816989) (lf 53332555816989)) (node (lf 1693423836756623464) (lf 9002956940865608237068) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 1261025489527685128) (lf 107214061436974) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 68723570745373) (lf 1080958476085887020) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443613413) (lf 1062972119552196658) (lf 16443613413) (lf 16443613413)) (node (lf 2105595) (lf 93469628776486) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1155205) (lf 3309867) (lf 134153572876356) (lf 1155205)) (node (lf 1826967) (lf 954842291477413904) (lf 1826967) (lf 1826967)) (node (lf 131405532717255) (lf 138552693194836) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298240007368016167084) (lf 1099008066416705644) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 24740957921293) (lf 3424597) (lf 1098993770148298834) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 7822176177757792567324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134705007206597) (lf 1098953083654496264) (lf 134705007206597) (lf 134705007206597)) (node (lf 16309182643) (lf 9003074032256896827400) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 3506559) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 837761896110571560) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 138553297944788) (lf 105015709876266) (lf 138553297944788) (lf 138553297944788)) (node (lf 2056315) (lf 97866467393556) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 113262784528448) (lf 1269787) (lf 1269787)) (node (lf 1441222253865320480) (lf 837769592691966006) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15638257831) (lf 134155385372788) (lf 15638257831) (lf 15638257831)) (node (lf 8658067577) (lf 7748515307749944885286) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 127557442535506) (lf 11208351879)) (node (lf 10805813393) (lf 9298113855443775946768) (lf 10805813393) (lf 10805813393)) (node (lf 1513271053890756624) (lf 7896161339924160348238) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194343) (lf 666607515668217864) (lf 16175194343) (lf 16175194343))) (node (node (lf 774698310208405636) (lf 3473761) (lf 120952453726268) (lf 774698310208405636)) (node (lf 59927477723179) (lf 7822239228152575868956) (lf 59927477723179) (lf 59927477723179)) (node (lf 135804116164807) (lf 990868890211549196) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549875) (lf 9395896332) (lf 16980549875) (lf 16980549875))) (node (node (lf 117108525670547) (lf 107212584779800) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 9298113868637915480104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 13154902084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727732084829) (lf 7748434233061047418900) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1286173) (lf 981897981551394894) (lf 1286173) (lf 1286173)) (node (lf 15369674949) (lf 102261024358458) (lf 15369674949) (lf 15369674949)) (node (lf 132506789404841) (lf 1004411581708681284) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195139) (lf 945857088226738218) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 90119) (lf 3522833) (lf 129754318340146) (lf 90119)) (node (lf 121506572181645) (lf 684626312492679184) (lf 121506572181645) (lf 121506572181645)) (node (lf 15637995657) (lf 786496) (lf 15637995657) (lf 15637995657)) (node (lf 7181262891) (lf 990900776048754758) (lf 7181262891) (lf 7181262891))) (node (node (lf 92919001325701) (lf 3547567) (lf 7748524321546269409330) (lf 92919001325701)) (node (lf 100616656707719) (lf 8855211858086892765208) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929188018558074372242) (lf 1826879) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577380161132323242064) (lf 9127460872) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1187857) (lf 3441009) (lf 1098986069003206724) (lf 1187857)) (node (lf 1071961176664260774) (lf 119857237147676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510733373595) (lf 909808494965243924) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130743) (lf 7453367388276404027404) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282175639) (lf 107213658521640) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372998078618) (lf 1080958476085624876) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990851) (lf 105015709941810) (lf 1990851) (lf 1990851)) (node (lf 1153060609606975708) (lf 8117450179329202356244) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1089541) (lf 3408159) (lf 14093533244) (lf 1089541)) (node (lf 86441664369572614215221262) (lf 774698305040252944) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 981897982089117834) (lf 116562057658446) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429734148749317144620) (lf 1004423677276291154) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9597722763) (lf 3293515) (lf 129754720993340) (lf 9597722763)) (node (lf 11342766217) (lf 136349643374616) (lf 11342766217) (lf 11342766217)) (node (lf 14295916741) (lf 882780300131205128) (lf 14295916741) (lf 14295916741)) (node (lf 7986896979) (lf 1098953083654209544) (lf 7986896979) (lf 7986896979))) (node (node (lf 1204243) (lf 3539321) (lf 9003002015344788996178) (lf 1204243)) (node (lf 1515699) (lf 9298275991627431346204) (lf 1515699) (lf 1515699)) (node (lf 68725987057749) (lf 1004410480183771174) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712130793) (lf 9003056020057410568204) (lf 16712130793) (lf 16712130793))) (node (node (lf 101715094462601) (lf 963877534855512118) (lf 101715094462601) (lf 101715094462601)) (node (lf 11658900736126696652828) (lf 837765194645454894) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 2007269) (lf 122608701341764) (lf 2007269) (lf 2007269)) (node (lf 2105535) (lf 107763280150566) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1613957) (lf 3457325) (lf 134153707094086) (lf 1613957)) (node (lf 1318945) (lf 116557896908816) (lf 1318945) (lf 1318945)) (node (lf 1071978770998051014) (lf 136353804124246) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135039063399366828) (lf 6567671468958578475016) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9887652997286160605194) (lf 3490135) (lf 1062977067757174888) (lf 9887652997286160605194)) (node (lf 129204361732267) (lf 94568469331996) (lf 129204361732267) (lf 129204361732267)) (node (lf 1761367) (lf 9396019212) (lf 1761367) (lf 1761367)) (node (lf 66528306159701) (lf 7231790286609372577804) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1220629) (lf 1597475) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 92365419708456) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135028616763703452) (lf 1044928579018416170) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599027) (lf 108861583835156) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644171) (lf 13826023502) (lf 3959644171) (lf 3959644171)) (node (lf 614467) (lf 117659958689846) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 122608834625596) (lf 16577781927) (lf 16577781927)) (node (lf 8658034801) (lf 12349423658) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 134155183489116) (lf 13356032135)) (node (lf 352291) (lf 1134986279256850448) (lf 352291) (lf 352291)) (node (lf 50033618214931) (lf 963883576398102606) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040943791) (lf 8707529810309797806088) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 3162467) (lf 1044956066809086012) (lf 1171471)) (node (lf 1351139265865949196) (lf 7600896313666168111132) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 2040023) (lf 1099000914021089292) (lf 2040023) (lf 2040023)) (node (lf 16980582645) (lf 129751768203276) (lf 16980582645) (lf 16980582645))) (node (node (lf 10268876933) (lf 981891931351760920) (lf 10268876933) (lf 10268876933)) (node (lf 101717107875993) (lf 7822203208151649861676) (lf 101717107875993) (lf 101717107875993)) (node (lf 876645) (lf 14966898758) (lf 876645) (lf 876645)) (node (lf 68727329366109) (lf 101165002522644) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537319477269) (lf 116561319559252) (lf 33537319477269) (lf 33537319477269)) (node (lf 12027736550504854511682) (lf 113262180548666) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803301) (lf 945863680263340100) (lf 136905372803301) (lf 136905372803301)) (node (lf 3285391) (lf 7305793452179133595690) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 13289062470) (lf 77978150488493595035746308)) (node (lf 990879889489084556) (lf 702640711002193936) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127556637982856) (lf 113256140750912) (lf 127556637982856) (lf 127556637982856)) (node (lf 15906726059) (lf 1099000917913403462) (lf 15906726059) (lf 15906726059))) (node (node (lf 10268844169) (lf 3260741) (lf 990889780731052082) (lf 10268844169)) (node (lf 127005875298439) (lf 819738701508034584) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132995625029) (lf 120959097626716) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419347177) (lf 134149546344456) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10035172900632860393480) (lf 3539313) (lf 9002956971651933814852) (lf 10035172900632860393480)) (node (lf 1466419) (lf 138548935098396) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 945837291984273428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781943) (lf 8560172032700990390284) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642887) (lf 11543085091) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 116559775957036) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 882810542271004722) (lf 7852597349) (lf 7852597349)) (node (lf 1056887) (lf 8117477200926966628372) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1409392645) (lf 3162407) (lf 16375513148) (lf 1409392645)) (node (lf 1564833) (lf 9297933711458680799248) (lf 1564833) (lf 1564833)) (node (lf 1695823) (lf 131955220676686) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 1098993770618060882) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476787339) (lf 3211601) (lf 990899682509815876) (lf 11476787339)) (node (lf 128104447402121) (lf 9298113859841822457880) (lf 128104447402121) (lf 128104447402121)) (node (lf 134705007206611) (lf 909801897895477256) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577896691) (lf 8707745983091911983112) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 3391869) (lf 5570207763) (lf 5570207763)) (node (lf 2007219) (lf 7600833269868454576168) (lf 2007219) (lf 2007219)) (node (lf 12839492374438441861204) (lf 1004418176765280294) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249018101) (lf 6567806583544469602324) (lf 17249018101) (lf 17249018101))) (node (node (lf 10805780629) (lf 12482723875) (lf 10805780629) (lf 10805780629)) (node (lf 516151) (lf 116559910174766) (lf 516151) (lf 516151)) (node (lf 7986815079) (lf 115461540216914) (lf 7986815079) (lf 7986815079)) (node (lf 2056383) (lf 129753513033766) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 129755928952906) (lf 4764803079)) (node (lf 6509830173) (lf 131951059927056) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092016033906830) (lf 136354072559706) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 7453115184498247565320) (lf 7584211023) (lf 7584211023))) (node (node (lf 95117487743115) (lf 3539291) (lf 990899676335603772) (lf 95117487743115)) (node (lf 129205167055019) (lf 774704904257503260) (lf 129205167055019) (lf 129205167055019)) (node (lf 12617996332616565440534) (lf 122607895674892) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 112434676557187077582389332) (lf 8559955859918876213260) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980732527781374738436) (lf 963877532305375248) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 117659019165736) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 14966734898) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 120956211920916) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 1597536) (lf 12550643867) (lf 12550643867)) (node (lf 1663171) (lf 7822347328837284118582) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 122609640030268) (lf 66528037642343) (lf 66528037642343)) (node (lf 8657969217) (lf 11409162282) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 22541666164741) (lf 3522875) (lf 882803388063383602) (lf 22541666164741)) (node (lf 1384581) (lf 702645109048705048) (lf 1384581) (lf 1384581)) (node (lf 102158438002440724053245970) (lf 9150666037728258162766) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8855513644349823500462) (lf 93467615510536) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301723143) (lf 3342691) (lf 1099005860212703292) (lf 5301723143)) (node (lf 15906218125) (lf 9150422815860589019164) (lf 15906218125) (lf 15906218125)) (node (lf 1745049) (lf 14966489108) (lf 1745049) (lf 1745049)) (node (lf 16980549861) (lf 801717704855011340) (lf 16980549861) (lf 16980549861))) (node (node (lf 14295408773) (lf 878297595318222876) (lf 14295408773) (lf 14295408773)) (node (lf 1116994424628641944) (lf 102266124582956) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 876611) (lf 778320) (lf 876611) (lf 876611)) (node (lf 114852675792889672658419804) (lf 1098979474081218580) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51129237020685) (lf 1080981571400237142) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768159698950) (lf 131953878499386) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899561) (lf 1044942872669577284) (lf 136904835899561) (lf 136904835899561)) (node (lf 3178761) (lf 8560172049193664806954) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 14765457500) (lf 1597573)) (node (lf 270359) (lf 9297861653864642740240) (lf 270359) (lf 270359)) (node (lf 12175328519692063694914) (lf 1135023662652096576) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 1062960569982378058) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3211591) (lf 8560280139982768406578) (lf 1138699)) (node (lf 1035927981128999046) (lf 10201071640) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 46734814781461) (lf 1004393985495842824) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753663541484) (lf 7748434226463977652232) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 79724190736521) (lf 3309941) (lf 8707908145663846449220) (lf 79724190736521)) (node (lf 12282388627) (lf 8855392004271011168284) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956382669815962) (lf 1062930883168428052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926621122665) (lf 9002902897670079692812) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13745439023113) (lf 1080971124496269356) (lf 13745439023113) (lf 13745439023113)) (node (lf 68723570860061) (lf 136350985551916) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 122607492530226) (lf 7852564549) (lf 7852564549)) (node (lf 1007711) (lf 9002956945263654748180) (lf 1007711) (lf 1007711)))) (node (node (node (lf 10000343173) (lf 3522857) (lf 115461874925636) (lf 10000343173)) (node (lf 1564827) (lf 102264245534736) (lf 1564827) (lf 1564827)) (node (lf 61028197556295) (lf 119860995244116) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057823917) (lf 1098999268176199772) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624500363) (lf 3195219) (lf 115461069619280) (lf 13624500363)) (node (lf 128105521160329) (lf 6346436651858344083484) (lf 128105521160329) (lf 128105521160329)) (node (lf 14832803989) (lf 1044909887320743944) (lf 14832803989) (lf 14832803989)) (node (lf 16577880275) (lf 9002956938666584981512) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 2007189) (lf 9297933724652820332584) (lf 2007189) (lf 2007189)) (node (lf 139103053766869) (lf 1099000915765919782) (lf 139103053766869) (lf 139103053766869)) (node (lf 141303956185273) (lf 765693305882492948) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10805780617) (lf 1116999922454822970) (lf 10805780617) (lf 10805780617)) (node (lf 1564847) (lf 138550143057966) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 127555697705055) (lf 6912794663) (lf 6912794663)) (node (lf 1958111) (lf 882796790993616934) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9597689991) (lf 3277107) (lf 15570108496) (lf 9597689991)) (node (lf 4362346513) (lf 9150512881256066826256) (lf 4362346513) (lf 4362346513)) (node (lf 62128917192721) (lf 16912449632) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449927727) (lf 9002641686692668473352) (lf 7449927727) (lf 7449927727))) (node (node (lf 95118293082253) (lf 3318163) (lf 945864778902454332) (lf 95118293082253)) (node (lf 1053944578930204810) (lf 7600842270470639566876) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16577650899) (lf 891789698409218060) (lf 16577650899) (lf 16577650899)) (node (lf 13724936103172250566740) (lf 7231889365801174908940) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10182981046451145187332) (lf 1135014318145765392) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 7010591510958326464662) (lf 138549740404776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 516156) (lf 1827031) (lf 1827031)) (node (lf 16846119099) (lf 7231925398996240449556) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 16913031292) (lf 12550627467) (lf 12550627467)) (node (lf 1459212463387459588) (lf 1135007169977778230) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 13282160193960349040680) (lf 134153237332028) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 17249018097) (lf 129753781469226) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9740061028098481635332) (lf 3326269) (lf 1044932977064640562) (lf 9740061028098481635332)) (node (lf 125355869667460) (lf 6346436649659320827928) (lf 125355869667460) (lf 125355869667460)) (node (lf 133605361361107) (lf 1080980466318442580) (lf 133605361361107) (lf 133605361361107)) (node (lf 62129856913489) (lf 8117333079141820743688) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745239183) (lf 3178861) (lf 8117459212916736180292) (lf 11745239183)) (node (lf 11142112669538808283150) (lf 954848888547180572) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51133398278219) (lf 81368088805396) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023543) (lf 945857086213472268) (lf 2023543) (lf 2023543))) (node (node (lf 1677910023) (lf 927848736091652124) (lf 1677910023) (lf 1677910023)) (node (lf 67624059232307) (lf 8855274919476792344620) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925349) (lf 15570821224) (lf 1925349) (lf 1925349)) (node (lf 139105067245789) (lf 81369229656084) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280084) (lf 1117012567442522202) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15503909063) (lf 9298113878533520130106) (lf 15503909063) (lf 15503909063)) (node (lf 16175145129) (lf 1098986074036666436) (lf 16175145129) (lf 16175145129)) (node (lf 3178765) (lf 8707908131370195288106) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 115460666966066) (lf 155653)) (node (lf 88521223348365) (lf 1117024662070427760) (lf 88521223348365) (lf 88521223348365)) (node (lf 15637995717) (lf 14227767360) (lf 15637995717) (lf 15637995717)) (node (lf 8255283307) (lf 945864779774967878) (lf 8255283307) (lf 8255283307))) (node (node (lf 11342520455) (lf 3473729) (lf 8560172053591711318066) (lf 11342520455)) (node (lf 100617059377319) (lf 774702703086764056) (lf 100617059377319) (lf 100617059377319)) (node (lf 133605361344659) (lf 1117012562409160794) (lf 133605361344659) (lf 133605361344659)) (node (lf 111225898279995991999184976) (lf 12349145096) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13892706439) (lf 3211631) (lf 8707773037675025088580) (lf 13892706439)) (node (lf 131403384971407) (lf 113260167282716) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439179) (lf 891817739512496148) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130803) (lf 990868890009960460) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838921751) (lf 1080971123422527516) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 954857684640202796) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 16376127604) (lf 1892547) (lf 1892547)) (node (lf 139104664527069) (lf 7453367392674450538516) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597579) (lf 3490077) (lf 13288128572) (lf 1597579)) (node (lf 188431) (lf 756683908678221840) (lf 188431) (lf 188431)) (node (lf 120410416439435) (lf 138546787385408) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930605) (lf 120959097602128) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2885902347) (lf 3162443) (lf 115461069619260) (lf 2885902347)) (node (lf 162734700568614) (lf 119856968712216) (lf 162734700568614) (lf 162734700568614)) (node (lf 64327135043605) (lf 105015709597704) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255348851) (lf 882780298319200264) (lf 8255348851) (lf 8255348851))) (node (node (lf 87970662170764) (lf 3424633) (lf 8117513259410799607882) (lf 87970662170764)) (node (lf 133602945163411) (lf 1134992876326617116) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725718605909) (lf 14966636582) (lf 68725718605909) (lf 68725718605909)) (node (lf 1693423836756607080) (lf 8560280119092047478796) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 1261025489527668744) (lf 1116999921649516590) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11658630518499585654812) (lf 9150666019036560490540) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 15906676933) (lf 1098983324385181746) (lf 15906676933) (lf 15906676933)) (node (lf 2105591) (lf 97867675353126) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221601413) (lf 3326251) (lf 115462009143366) (lf 13221601413)) (node (lf 1564815) (lf 79171280175120) (lf 1564815) (lf 1564815)) (node (lf 113813078204559) (lf 119861129461846) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080994218402152620) (lf 5460866824533992112136) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 1044956072177893468) (lf 80999653353768227677749252)) (node (lf 90068884532266470469812234) (lf 756690505747988508) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121510330671253) (lf 1099000913752653832) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 6272559594774731063308) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 3539327) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503480342) (lf 9297996775047603634216) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 121510666338460) (lf 122607895920682) (lf 121510666338460) (lf 121510666338460)) (node (lf 8389615707) (lf 12349243412) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378251) (lf 13087014976) (lf 1946378251) (lf 1946378251)) (node (lf 1597507) (lf 12214337590) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 107764957872188) (lf 16040911047) (lf 16040911047)) (node (lf 8658067569) (lf 8707745999584586399782) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 129756465823826) (lf 13355835527)) (node (lf 10805780625) (lf 981863890047156240) (lf 10805780625) (lf 10805780625)) (node (lf 1728595) (lf 8043735292514105196622) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 7231790284410349322248) (lf 16175194319) (lf 16175194319))) (node (node (lf 774704907479523466) (lf 3490145) (lf 129749620490300) (lf 774704907479523466)) (node (lf 59926403964941) (lf 819740900531290140) (lf 59926403964941) (lf 59926403964941)) (node (lf 135804116066455) (lf 1044912086343999500) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662549) (lf 115458116829196) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295408787) (lf 13087473688) (lf 14295408787) (lf 14295408787)) (node (lf 12416639145) (lf 981877084186689576) (lf 12416639145) (lf 12416639145)) (node (lf 106390194929471084095471648) (lf 13154115652) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 68727732084797) (lf 8117369114535909539860) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 15944730714125) (lf 113262784675918) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295801989) (lf 1080966172667019322) (lf 14295801989) (lf 14295801989)) (node (lf 16712016103) (lf 909834881834975295) (lf 16712016103) (lf 16712016103)) (node (lf 3219847) (lf 1098979475557613610) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155655) (lf 3178773) (lf 134152364916786) (lf 155655)) (node (lf 720662262378037388) (lf 83572547584016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1908933) (lf 16107044928) (lf 1908933) (lf 1908933)) (node (lf 16040960235) (lf 1044943972181205062) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268778629) (lf 3178821) (lf 8117459203021131530290) (lf 10268778629)) (node (lf 127005875314855) (lf 9297933715856727310360) (lf 127005875314855) (lf 127005875314855)) (node (lf 8929206032956583854226) (lf 14965792828) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13577380161132323209296) (lf 120955406614536) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 44531361898505) (lf 3457393) (lf 8117513256112264724548) (lf 44531361898505)) (node (lf 1071961176664260750) (lf 10469769244) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855819) (lf 81370236452884) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577880279) (lf 882782498147827724) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159251) (lf 13087604776) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998013082) (lf 1116987273641459756) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1089999768121016514) (lf 122607895986226) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1153060609606910172) (lf 8560172037099036901396) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 872488965) (lf 3440927) (lf 14764703804) (lf 872488965)) (node (lf 1319067) (lf 94567664025616) (lf 1319067) (lf 1319067)) (node (lf 1053955576127045770) (lf 117661569302606) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788193594314407980) (lf 1044950569250971730) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10403029131) (lf 3457359) (lf 134152767569980) (lf 10403029131)) (node (lf 15637749927) (lf 138548666662936) (lf 15637749927) (lf 15637749927)) (node (lf 16443416787) (lf 1004410478170505224) (lf 16443416787) (lf 16443416787)) (node (lf 8255332435) (lf 7453367386077380771848) (lf 8255332435) (lf 8255332435))) (node (node (lf 1543675923) (lf 3187075) (lf 8707908158857985982556) (lf 1543675923)) (node (lf 12416606357) (lf 6715389554328785485864) (lf 12416606357) (lf 12416606357)) (node (lf 53332555767837) (lf 1004411579695415334) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775456441) (lf 91269397528596) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268893321) (lf 107214598307894) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 11677466670) (lf 1564735) (lf 1564735)) (node (lf 1876165) (lf 108864470450246) (lf 1876165) (lf 1876165)) (node (lf 2056439) (lf 108862791794726) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3359023) (lf 13556645962) (lf 1105927)) (node (lf 2214830105) (lf 117657408552976) (lf 2214830105) (lf 2214830105)) (node (lf 999912930287337614) (lf 138552827412566) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1957999) (lf 828739306377019400) (lf 1957999) (lf 1957999))) (node (node (lf 9887652997285959254020) (lf 3359067) (lf 909834881834975292) (lf 9887652997285959254020)) (node (lf 102815948431499) (lf 7600833263271384809500) (lf 102815948431499) (lf 102815948431499)) (node (lf 65426781003847) (lf 14966423564) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867109) (lf 7453151215494289850380) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 15944596496389) (lf 878287698908119056) (lf 15944596496389) (lf 15944596496389)) (node (lf 101717107859607) (lf 1134999473396121640) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553297895580) (lf 1098983323848310826) (lf 138553297895580) (lf 138553297895580)) (node (lf 16980599019) (lf 111060607123476) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 14228676692) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 119858981978166) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 122609103093820) (lf 15503777959) (lf 15503777959)) (node (lf 8658034785) (lf 11408998442) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7305658333200028598407) (lf 3440955) (lf 129757942218856) (lf 7305658333200028598407)) (node (lf 417827) (lf 9150666003643397701648) (lf 417827) (lf 417827)) (node (lf 63227757748243) (lf 981897974907617358) (lf 63227757748243) (lf 63227757748243)) (node (lf 16040911055) (lf 9002677715489687502856) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 3195235) (lf 1062970465587003452) (lf 3154255887)) (node (lf 11611234445) (lf 7822257242551085383708) (lf 11611234445) (lf 11611234445)) (node (lf 1761433) (lf 860280997248581652) (lf 1761433) (lf 1761433)) (node (lf 16712114405) (lf 134149814779916) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537312389) (lf 107212585041944) (lf 10537312389) (lf 10537312389)) (node (lf 12416524441) (lf 7822239236948668891180) (lf 12416524441) (lf 12416524441)) (node (lf 876647) (lf 13557555274) (lf 876647) (lf 876647)) (node (lf 68727329366077) (lf 945857086750343188) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129505521685) (lf 1080980471888609364) (lf 51129505521685) (lf 51129505521685)) (node (lf 12027664488512300269574) (lf 116560715481146) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145189) (lf 1004418178778546244) (lf 16175145189) (lf 16175145189)) (node (lf 3293443) (lf 7453367404769078444074) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 13557497930) (lf 1106053)) (node (lf 990878240020267148) (lf 85771570872336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 1135020364117164096) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 945866978798223434) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342585993) (lf 3293509) (lf 1044932977064804402) (lf 11342585993)) (node (lf 819750800968704134) (lf 837753097870065688) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 64327672045651) (lf 630578720997998600) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011731837160) (lf 801715504489578504) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 82209907356971112272592904) (lf 3178869) (lf 8560280149878373056580) (lf 82209907356971112272592904)) (node (lf 11289920813158002606098) (lf 927827291588378652) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191345281055680184474) (lf 990896931314827284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577650871) (lf 8707745985290935238668) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429905047) (lf 11543273516) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311931) (lf 117659287601196) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 891817741525762098) (lf 7047258181) (lf 7047258181)) (node (lf 1056879) (lf 8560199058696801173524) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 108864805060676) (lf 4630618117)) (node (lf 1826977) (lf 95667175669776) (lf 1826977) (lf 1826977)) (node (lf 44535523139655) (lf 136353267253326) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057873069) (lf 1099000918718709842) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624270987) (lf 3244369) (lf 1098986073566904388) (lf 13624270987)) (node (lf 12416524425) (lf 981868288093667352) (lf 12416524425) (lf 12416524425)) (node (lf 121510330785941) (lf 945830694914506760) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846332147) (lf 9002893888271801679880) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 3416479) (lf 5570453523) (lf 5570453523)) (node (lf 16443138197) (lf 7822194198753371848744) (lf 16443138197) (lf 16443138197)) (node (lf 12839492374438441861148) (lf 1004423674323501094) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16712114409) (lf 7231889370199221420052) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268876937) (lf 12482797626) (lf 10268876937) (lf 10268876937)) (node (lf 516143) (lf 117659421818926) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 122609640865874) (lf 7047274567) (lf 7047274567)) (node (lf 2023663) (lf 134151559610406) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617368583) (lf 3162419) (lf 134153975529546) (lf 2617368583)) (node (lf 2214797329) (lf 136349106503696) (lf 2214797329) (lf 2214797329)) (node (lf 62128917192783) (lf 138553095848026) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 7748263089678137262088) (lf 7584210991) (lf 7584210991))) (node (node (lf 95118293049483) (lf 3244381) (lf 1044942872669356092) (lf 95118293049483)) (node (lf 837765199746654346) (lf 8855211860285916020764) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12618104422856248672278) (lf 882782497342480396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13724936103172250681444) (lf 9002677717688710758412) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182981046451145187346) (lf 981891930814890000) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 135801968418983) (lf 11275075624) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 1564856) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 127553281785876) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 16107724912) (lf 14698127515) (lf 14698127515)) (node (lf 1728707) (lf 954863183003811894) (lf 1728707) (lf 1728707)) (node (lf 66527500754985) (lf 120952655151164) (lf 66527500754985) (lf 66527500754985)) (node (lf 8657838145) (lf 115460130095146) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 22541666230281) (lf 3178813) (lf 891810587452342322) (lf 22541666230281)) (node (lf 1876137) (lf 85772107743256) (lf 1876137) (lf 1876137)) (node (lf 102158438020455122562727954) (lf 963886874932985940) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974385) (lf 7231889363602151653384) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 3178857) (lf 7453376426261984362564) (lf 5301985295)) (node (lf 129753983303820) (lf 9297996768450533867548) (lf 129753983303820) (lf 129753983303820)) (node (lf 2039961) (lf 860285395295158292) (lf 2039961) (lf 2039961)) (node (lf 16980549845) (lf 101164465487884) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822122132367603810436) (lf 878301993364799516) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1531963) (lf 7600896322462261133356) (lf 1531963) (lf 1531963)) (node (lf 876579) (lf 14966997074) (lf 876579) (lf 876579)) (node (lf 114852675792889672658288700) (lf 882786895388966932) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569877) (lf 1135024766928781398) (lf 51131384569877) (lf 51131384569877)) (node (lf 14430101703) (lf 136351925076026) (lf 14430101703) (lf 14430101703)) (node (lf 15638241449) (lf 1062957271447273535) (lf 15638241449) (lf 15638241449)) (node (lf 3211529) (lf 8707746001783609655338) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3473689) (lf 15570763880) (lf 1138823)) (node (lf 270351) (lf 6862945479326081286160) (lf 270351) (lf 270351)) (node (lf 12175256455500754599946) (lf 117654187327552) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 1098989372571549770) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 3227975) (lf 8707854092572713254962) (lf 2885787659)) (node (lf 1035927981531652230) (lf 83569326686232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 64327135158293) (lf 12818907144) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753663541480) (lf 8560090965708674318344) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 88520417976457) (lf 3342709) (lf 9003056050843736145988) (lf 88520417976457)) (node (lf 16308953267) (lf 9150539909450900865052) (lf 16308953267) (lf 16308953267)) (node (lf 1810525) (lf 1098983322371915796) (lf 1810525) (lf 1810525)) (node (lf 13872528070710259515496) (lf 8560199054298754662412) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 18143619751945) (lf 13087653934) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738221912093) (lf 138550008840236) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906709733) (lf 945860937054306354) (lf 15906709733) (lf 15906709733)) (node (lf 974959) (lf 8560280123490093989908) (lf 974959) (lf 974959)))) (node (node (node (lf 1122437) (lf 3162411) (lf 120959433146436) (lf 1122437)) (node (lf 1826971) (lf 837748701971038224) (lf 1826971) (lf 1826971)) (node (lf 43435743043599) (lf 14227865684) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091565) (lf 1099000919389798492) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7453250302387237781643) (lf 3277139) (lf 120958627840080) (lf 7453250302387237781643)) (node (lf 1044936279962468488) (lf 6862945485923151052828) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16443416773) (lf 1062924286098661384) (lf 16443416773) (lf 16443416773)) (node (lf 16577880243) (lf 8707854069482969071624) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 134152768077972) (lf 837761893963087912) (lf 134152768077972) (lf 134152768077972)) (node (lf 121510733455517) (lf 12819185706) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249018041) (lf 7748398204264028389396) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416458905) (lf 1135014320964337722) (lf 12416458905) (lf 12416458905)) (node (lf 1441187619047702560) (lf 9298113871936450363438) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 16040927463) (lf 129754720993375) (lf 16040927463) (lf 16040927463)) (node (lf 1958079) (lf 990883183661121574) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10134560903) (lf 3309875) (lf 15838576720) (lf 10134560903)) (node (lf 6509830161) (lf 8043735258429244735504) (lf 6509830161) (lf 6509830161)) (node (lf 1513271053890756686) (lf 136355548954736) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7449731119) (lf 6272559592575707807752) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293049477) (lf 3375457) (lf 990900775847247932) (lf 95118293049477)) (node (lf 1053944579064422538) (lf 7822203199355556839452) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14430134423) (lf 909804096918732812) (lf 14430134423) (lf 14430134423)) (node (lf 139104933028083) (lf 12349177868) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321931657363) (lf 878287699444989976) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 7822347321140702724136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 1564732) (lf 1827023) (lf 1827023)) (node (lf 9298289549712696230074) (lf 7305712375291212873748) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 954876376337989667) (lf 14698111115) (lf 14698111115)) (node (lf 1459221259480481796) (lf 12482773050) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196222757368004648) (lf 134155384815676) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 141304157634800) (lf 134151828045866) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 84122371432583) (lf 3350935) (lf 1062947375842558002) (lf 84122371432583)) (node (lf 1368103) (lf 6862945483724127797272) (lf 1368103) (lf 1368103)) (node (lf 120410819158163) (lf 1117009263874277460) (lf 120410819158163) (lf 120410819158163)) (node (lf 70926084186217) (lf 8560054936911655288840) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892722831) (lf 3244397) (lf 8707755023276515573828) (lf 13892722831)) (node (lf 11142328850567594852366) (lf 85768349941788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 67626206978131) (lf 105013293056020) (lf 67626206978131) (lf 67626206978131)) (node (lf 8121147479) (lf 1044936278015803404) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 954870333855924252) (lf 3691192343) (lf 3691192343)) (node (lf 94902964506261946789871642) (lf 9150422824656682041388) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990885) (lf 15570108511) (lf 1990885) (lf 1990885)) (node (lf 139105067180253) (lf 945837291111677972) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663781805736280076) (lf 1135026965952036954) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14430036103) (lf 1135009369001033786) (lf 14430036103) (lf 14430036103)) (node (lf 16712016041) (lf 1099000917779185732) (lf 16712016041) (lf 16712016041)) (node (lf 3195149) (lf 12349489202) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286725) (lf 3457297) (lf 120958225186866) (lf 286725)) (node (lf 121506840682645) (lf 1135039060579942512) (lf 121506840682645) (lf 121506840682645)) (node (lf 1908935) (lf 14362001472) (lf 1908935) (lf 1908935)) (node (lf 7315742795) (lf 1004418178912763974) (lf 7315742795) (lf 7315742795))) (node (node (lf 84122371432581) (lf 3506497) (lf 8707746006181656166450) (lf 84122371432581)) (node (lf 96218610196615) (lf 94568200896536) (lf 96218610196615) (lf 96218610196615)) (node (lf 8929206034056162730178) (lf 1117024657037197408) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13577380161132323242088) (lf 9127297032) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892968591) (lf 3285391) (lf 9002920942854914785348) (lf 13892968591)) (node (lf 131403384938639) (lf 116558702215196) (lf 131403384938639) (lf 131403384938639)) (node (lf 138003542139091) (lf 891794096455729172) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130791) (lf 1062926485121630220) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893331) (lf 1135014318951071772) (lf 10268893331) (lf 10268893331)) (node (lf 855786745484361882) (lf 963864884029161516) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990891) (lf 16375513183) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345131228) (lf 882786896194338836) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597587) (lf 3522845) (lf 13556596796) (lf 1597587)) (node (lf 778263) (lf 9297915697060171284496) (lf 778263) (lf 778263)) (node (lf 129206509461643) (lf 1135039055815114816) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788193594314408036) (lf 134155384815696) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033385995) (lf 3195211) (lf 120958627840060) (lf 5033385995)) (node (lf 1333122667058085896) (lf 10201333784) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 12544308438262509879316) (lf 122604673794056) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852679251) (lf 990866690986704904) (lf 7852679251) (lf 7852679251))) (node (node (lf 87970662170760) (lf 3449251) (lf 9002956974950468698186) (lf 87970662170760)) (node (lf 133603213598867) (lf 9150666010240467468316) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398294557) (lf 1004400584578973734) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905775554793) (lf 8707854071681992327180) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84122774184073) (lf 13087719478) (lf 84122774184073) (lf 84122774184073)) (node (lf 11658900736126696767516) (lf 9298276000423524368428) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1941733) (lf 12819300412) (lf 1941733) (lf 1941733)) (node (lf 2105583) (lf 12349390886) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1220741) (lf 3375405) (lf 120959567364166) (lf 1220741)) (node (lf 1826959) (lf 1134986279256588304) (lf 1826959) (lf 1826959)) (node (lf 131405532717199) (lf 14362083414) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399415980) (lf 6272523563778688778248) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 9887580933094851559428) (lf 3408215) (lf 1062970470687408220) (lf 9887580933094851559428)) (node (lf 102816082665643) (lf 9297915703657241051164) (lf 102816082665643) (lf 102816082665643)) (node (lf 134704470204565) (lf 666609717040283660) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 81373255860236) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 107212047671312) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957927) (lf 11274813480) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135028616763703452) (lf 882810541734133802) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8389615675) (lf 9932603412) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 131954482479168) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 113261912113206) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 122608700391484) (lf 16040911015) (lf 16040911015)) (node (lf 8658067553) (lf 891803991053746214) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208417415) (lf 3522871) (lf 134154512400466) (lf 11208417415)) (node (lf 88521156264080) (lf 1080943082923098128) (lf 88521156264080) (lf 88521156264080)) (node (lf 50033618231379) (lf 954876377143345230) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194287) (lf 7748299118475156291592) (lf 16175194287) (lf 16175194287))) (node (node (lf 774704907278172292) (lf 3514795) (lf 134148203872316) (lf 774704907278172292)) (node (lf 59927477723149) (lf 837755296893321244) (lf 59927477723149) (lf 59927477723149)) (node (lf 9076798001593970114710) (lf 1062926485121916940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028069) (lf 120955675049996) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86321931657349) (lf 927848735823216664) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639129) (lf 1116985074618466344) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450596896) (lf 14966882372) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 70926889558125) (lf 8560090972305744085012) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 33537051025429) (lf 1080977167783411747) (lf 33537051025429) (lf 33537051025429)) (node (lf 1026937276495052932) (lf 1116994970222854202) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835915945) (lf 909834889686761540) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227907) (lf 882798990016872490) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155659) (lf 3195157) (lf 1507388) (lf 155659)) (node (lf 8117288054694580748428) (lf 684626314640162832) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613961) (lf 16643981376) (lf 1613961) (lf 1613961)) (node (lf 16846266603) (lf 1062958370959122502) (lf 16846266603) (lf 16846266603))) (node (node (lf 11342520453) (lf 3195205) (lf 909824986633027634) (lf 11342520453)) (node (lf 100617059360903) (lf 95667712540696) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056095482002) (lf 122608834625599) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132188991568) (lf 127552476479496) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 44531361882121) (lf 3482023) (lf 8560235113882099269700) (lf 44531361882121)) (node (lf 1071961176664227982) (lf 131951865233436) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410684874907) (lf 122605479264276) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577880247) (lf 7748515293456293724172) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642899) (lf 107213658783784) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 1135001672419377196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 97860763222066) (lf 1876069) (lf 1876069)) (node (lf 1139548161054703836) (lf 8707745989688981749780) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 15570108476) (lf 1409359877)) (node (lf 1319063) (lf 774698307187736592) (lf 1319063) (lf 1319063)) (node (lf 1053962173196812426) (lf 119860592590926) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788191944845590572) (lf 1062964968028889170) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476770955) (lf 3539279) (lf 107764488208452) (lf 11476770955)) (node (lf 101716168335497) (lf 927825092565123096) (lf 101716168335497) (lf 101716168335497)) (node (lf 14295916693) (lf 891787499385962504) (lf 14295916693) (lf 14295916693)) (node (lf 8255332403) (lf 7748515291257270468616) (lf 8255332403) (lf 8255332403))) (node (node (lf 1812111379) (lf 3219847) (lf 9003056064037875679324) (lf 1812111379)) (node (lf 16443187379) (lf 774711499179786280) (lf 16443187379) (lf 16443187379)) (node (lf 68725987057693) (lf 1004413778718703654) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712130745) (lf 747678906030800916) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416393367) (lf 1080971125167358006) (lf 12416393367) (lf 12416393367)) (node (lf 532543) (lf 95663954591790) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 122608835559494) (lf 1892455) (lf 1892455)) (node (lf 2056431) (lf 11140726822) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1006706695) (lf 3408175) (lf 120959835799626) (lf 1006706695)) (node (lf 2214830097) (lf 119856431841296) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998050958) (lf 14630518874) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211051) (lf 630578718649188360) (lf 7584211051) (lf 7584211051))) (node (node (lf 9887652997286160605188) (lf 3391835) (lf 107757508788284) (lf 9887652997286160605188)) (node (lf 129205167038635) (lf 7822194192156302082076) (lf 129205167038635) (lf 129205167038635)) (node (lf 47834326425623) (lf 801717703714160652) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867093) (lf 666609716033650700) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190542357) (lf 13087408144) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 113260972589096) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 1099000916034355242) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 9932767252) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 14362894422) (lf 10537361555) (lf 10537361555)) (node (lf 1614019) (lf 12214599734) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 6375997500) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658034753) (lf 107763548586026) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1122313) (lf 3473723) (lf 134155988795496) (lf 1122313)) (node (lf 1417385) (lf 6346382606463792283672) (lf 1417385) (lf 1417385)) (node (lf 102158438020456222141603906) (lf 1117005965339394126) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911023) (lf 91268592222216) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 3260771) (lf 1098999263142838332) (lf 5301739535)) (node (lf 15906218155) (lf 837755299040804892) (lf 15906218155) (lf 15906218155)) (node (lf 16711868569) (lf 765693306889125908) (lf 16711868569) (lf 16711868569)) (node (lf 16712114389) (lf 828760197366693900) (lf 16712114389) (lf 16712114389))) (node (node (lf 117108525670533) (lf 1080971123154092056) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622825) (lf 7896026213243641315372) (lf 16711622825) (lf 16711622825)) (node (lf 942183) (lf 14966931530) (lf 942183) (lf 942183)) (node (lf 68727329235005) (lf 990893083024130068) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537319477261) (lf 981902379597906006) (lf 33537319477261) (lf 33537319477261)) (node (lf 12027736546106338197510) (lf 117660227125306) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789388457) (lf 990899676537126980) (lf 132506789388457) (lf 132506789388457)) (node (lf 3318163) (lf 7748515309948968140842) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 1507408) (lf 1138821)) (node (lf 990879889489035404) (lf 7822122127965194256400) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 58829174300683) (lf 981901273039798336) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943787) (lf 990902975072010314) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342651529) (lf 3342661) (lf 8560235103986494619698) (lf 11342651529)) (node (lf 1035927981531660455) (lf 102264782405656) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 51132995624981) (lf 860268901815189512) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011731837160) (lf 7231925392399170682888) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10035389081661512728588) (lf 3228021) (lf 8707854102468317904964) (lf 10035389081661512728588)) (node (lf 11289920815357025861650) (lf 7896161312436369653788) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029675162) (lf 990873288258060308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9150697582724241866934) (lf 9002893890470824935436) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7896026202252887867526) (lf 13087637548) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064438813) (lf 11543511084) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 1004411580500721714) (lf 7852630117) (lf 7852630117)) (node (lf 1056863) (lf 990873288056635412) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 111063828348996) (lf 4630683653)) (node (lf 1269911) (lf 100065222246416) (lf 1269911) (lf 1269911)) (node (lf 61028331806791) (lf 138552290541646) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127639725) (lf 1044956066809110620) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476885643) (lf 3260753) (lf 108863999836230) (lf 11476885643)) (node (lf 15637881001) (lf 1080947480969609240) (lf 15637881001) (lf 15637881001)) (node (lf 14832804037) (lf 1004418174752014344) (lf 14832804037) (lf 14832804037)) (node (lf 16443662547) (lf 9002920909869565952008) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (node (lf 1515669) (lf 774711501327269928) (lf 1515669) (lf 1515669)) (node (lf 12839492372788973043740) (lf 1044957720237375526) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16712114361) (lf 7305676346494193844244) (lf 16712114361) (lf 16712114361))) (node (node (lf 12416393365) (lf 13087752250) (lf 12416393365) (lf 12416393365)) (node (lf 1564859) (lf 11677728814) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 120959098355804) (lf 7047274535) (lf 7047274535)) (node (lf 2023647) (lf 801731997163995174) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4764852231) (lf 3195187) (lf 14093533264) (lf 4764852231)) (node (lf 4362346521) (lf 138548129792016) (lf 4362346521) (lf 4362346521)) (node (lf 53331750412305) (lf 16107044960) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449960495) (lf 8117197971152999383048) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321394720901) (lf 3277149) (lf 1062957271447273532) (lf 86321394720901)) (node (lf 1053944579064430763) (lf 9150359765465805717532) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12618104422856248573974) (lf 882782499154460684) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13724918087124272316500) (lf 7231871351402665394188) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182981044251920580612) (lf 107212048171024) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135801968418967) (lf 131952670539816) (lf 135801968418967) (lf 135801968418967)) (node (lf 778319) (lf 1507423) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 129752305074196) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 16643981379) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 963870382258569270) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 129749620351036) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249050873) (lf 120957688315946) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9739988966106397196292) (lf 3244349) (lf 97861904072754) (lf 9739988966106397196292)) (node (lf 1417349) (lf 7822122132363240767512) (lf 1417349) (lf 1417349)) (node (lf 102158438020456222074355730) (lf 981901273442500692) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129856946281) (lf 765686708812726280) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956875) (lf 3211625) (lf 891820483728162884) (lf 9731956875)) (node (lf 1433647) (lf 10469507100) (lf 1433647) (lf 1433647)) (node (lf 136353804877976) (lf 105015709696020) (lf 136353804877976) (lf 136353804877976)) (node (lf 16443547861) (lf 882806691430170636) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237015) (lf 878304192388087836) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 7822257251347178405932) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 14765514844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852675792889672121417788) (lf 891794094777925652) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569869) (lf 119859854442586) (lf 51131384569869) (lf 51131384569869)) (node (lf 15503843527) (lf 138550948364346) (lf 15503843527) (lf 15503843527)) (node (lf 16712081641) (lf 1062957271447494724) (lf 16712081641) (lf 16712081641)) (node (lf 3293449) (lf 8707809052178392956970) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 15839199340) (lf 1204359)) (node (lf 778273) (lf 756683906530738192) (lf 778273) (lf 778273)) (node (lf 12175328513094792527882) (lf 119853210615872) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234301610) (lf 1099000918181838922) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033271307) (lf 3260743) (lf 8707908135768241799218) (lf 5033271307)) (node (lf 1384489) (lf 113259898847256) (lf 1384489) (lf 1384489)) (node (lf 64327672045637) (lf 9127583752) (lf 64327672045637) (lf 64327672045637)) (node (lf 140753663525096) (lf 8707664918298619166728) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 720655664502898824) (lf 3252619) (lf 9003074065242245660740) (lf 720655664502898824)) (node (lf 12550824083) (lf 9298113862040845713436) (lf 12550824083) (lf 12550824083)) (node (lf 53332555817045) (lf 1099000914557960212) (lf 53332555817045) (lf 53332555817045)) (node (lf 1693423836756623476) (lf 990868890010124300) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1261025489527685140) (lf 927848737299611694) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 68723839311917) (lf 8855364991469339918380) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443580645) (lf 1004418177570586674) (lf 16443580645) (lf 16443580645)) (node (lf 974943) (lf 9003001981259928535060) (lf 974943) (lf 974943)))) (node (node (node (lf 13221568645) (lf 3244331) (lf 127556503011396) (lf 13221568645)) (node (lf 1237135) (lf 9297996761853464100880) (lf 1237135) (lf 1237135)) (node (lf 61028197523471) (lf 131955623329876) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590573) (lf 1062977062656868447) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 3293523) (lf 134152767570000) (lf 1155085)) (node (lf 1400875) (lf 756690503600504860) (lf 1400875) (lf 1400875)) (node (lf 14295802005) (lf 1098953083654234120) (lf 14295802005) (lf 14295802005)) (node (lf 16846315731) (lf 9003001974662858768392) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 102265856147496) (lf 1499191) (lf 1499191)) (node (lf 139103053766813) (lf 14966669354) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712016057) (lf 8117333085738890510356) (lf 16712016057) (lf 16712016057))) (node (node (lf 12416393353) (lf 548928) (lf 12416393353) (lf 12416393353)) (node (lf 11806492703664705601568) (lf 1135002771931267118) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577798375) (lf 129757338861676) (lf 16577798375) (lf 16577798375)) (node (lf 9445859000902036996286) (lf 1098969576328626214) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208302727) (lf 3326259) (lf 16375513168) (lf 11208302727)) (node (lf 6510092321) (lf 954842292282884112) (lf 6510092321) (lf 6510092321)) (node (lf 1513262256791076880) (lf 138554572243056) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 110620845065368920025317422) (lf 81372987424776) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6346382602072256233604) (lf 3408225) (lf 111056043720764) (lf 6346382602072256233604)) (node (lf 1417261) (lf 783712103512260636) (lf 1417261) (lf 1417261)) (node (lf 16577650887) (lf 945832893937762316) (lf 16577650887) (lf 16577650887)) (node (lf 16712114419) (lf 9395732492) (lf 16712114419) (lf 16712114419))) (node (node (lf 10268876947) (lf 878297595049787416) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 954855486422417448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695248) (lf 1826876) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2072701) (lf 7453286327881157722132) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 954876383787122766) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910645915652) (lf 927843783054721082) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136905372803303) (lf 891820491177246788) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162371) (lf 882806693443436586) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9731907719) (lf 3375425) (lf 882803388868755506) (lf 9731907719)) (node (lf 30239724216359) (lf 756688304577249304) (lf 30239724216359) (lf 30239724216359)) (node (lf 133604958691475) (lf 981902372954128470) (lf 133604958691475) (lf 133604958691475)) (node (lf 62129722695761) (lf 8707628889501600137224) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222795) (lf 3260781) (lf 9002902928456405270596) (lf 11745222795)) (node (lf 11142328850567594819598) (lf 1080949679992602652) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133398278171) (lf 882810540257738772) (lf 51133398278171) (lf 51133398278171)) (node (lf 8121147447) (lf 1098979473544347660) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 963877533110681628) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 9297996777246626889772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 15571083368) (lf 1876163) (lf 1876163)) (node (lf 141304224719085) (lf 990873288056471572) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86322065875085) (lf 131954482479200) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023109831) (lf 9298239979323086733370) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063144) (lf 909835982755938374) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244301) (lf 11945869362) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p34148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a0e1ce852d17194a061dd80fb22fd49fe01e924124fb15e413d527b8b8647b400a829aa4f31274886510f894a1274887527783ba03dc12452758f9a15549388467119a233c49e893511ba231c2b1821b09a949ce3e6852d1cd2094c47481fb104f222c4134b8d84be2e32938c1cd0e92119c280526f84ca0702936c751071149ae16983888acf15442b352698cc619842c6526784a614b42a887cd0ac61c74932c8e1124b249c4924e698aa2094c29685629313036c10a497192e2262c4c7898907262e32727ce4f1cd207d40fb8e449cd339a40f88e56a4c7170c2ff4e4f9cc6393c0f98ea6a41316b4904526190aa223288ccf9f2232126c895525f878e00dc0ab920b07bd122e361848a96fb2df45808af307222b5a92ec1d101aa083292dc7d90c7a1e2268fcd1f1c6a126c6fe5259a0863d6424d90668917051c24552398a5a31625c6c5510faa158c8dd914896fb48e45c6839316f92d9e02182f304f52ae655c8b6700ea29a21c5c3b70715495e11682370381495601e805f0131211643e8844a4a708d412181c0a4a3012c1f3524fa476098411b8210a49b04f4246524b8036008404c5249a47a4902923c01f013149162ad84f6a487076c1c6524180be0a6a91fc5590ab6121a91ec5cb0b8e1efa18ac26d062948ee13081c0a4730e5c1ce8be6a46f0f5409e848aa46b1d441c55233981e2c441c98bf4842f1f6410b523187aa122a47cc5a704f618dc2c647f791f2236c3fb510ba096415421a905ea1ff43fc8838435221548be2e18296921303b41d986550fa2116c8e3868d109b2424426522d81da0bfa1c6c3b7071948ae1db8751071948a60e98212a44f187405d82daa44b098c06d8124861f0eec18752239db23b7c1718eeaa44316542ee521f86164876337866b0b190f6e1e383daa43709ac04e82c4a41f0b9490752198b2a0f7a90bc2a906be0a7290ace85021e3b72628cc5118be148462b47ef8796182c3f79210a42700d41f0521184d602a416243e18b320f82907c5990c120f1c135809d006a0b1441e83e0912b236c44a481591b62052906c3c703e6463c8d7920b912e205e43e8816a413012c13d514d8b9a4532903c59d0b86473a902c655076a03b417e43c18f8e0ebc12f839f07810efe3e483bea40715443e8845b0ac948061e3859907b947fe0878a50a3fb165c3b6862ea3f7215440651f9a39e1f5c3df473b87a215742ad84008e5b1cb439d87bea3ef02a41614855925a2152094cb970c4a316a091c1290462048a8fac0fd024147ce0a3848e86870ecc1a151f180620f7403b91ef8fea223a8f6c5a104f546de1d791b6a3d700c41ee51e987a201940838400a3cf0d1c8a651e58052455c192835ea3c716848f0c2ed23bf010c13d51dd816210aa8edc1d503a210aa8ecc45b08aa29228ebc3af0fa246e48e391d590fe474e49e884ca3a3237c411c9351045473e3a6874b0b1903a630a867281cb039400b80e8a39b02c421651cb8e9e14fc3c651c98caa1a328e3c65504fe0bfa227c55d020e113a8e2c0b1085d470e3a9847b0a2d470629f878ea37f16743088644a37b154412f91b70aca46ee44388e591ce23928dcc3b3236f097c1e151b5876609fc32a82ff044a0d128d9c04122e200a28d8c3b70eb2085e33087be842b08541168216a33f15dc8cf862ea35f12940988158a35b16ec02c83f08feb24bc3fa51ab8cce1a6a8d4c7d90f0d469e3b5862ea34b00b408780c8a3471f8444651a18aee467e47d892d11d5467630482e50c55466e1ee91998c5e465e44888fd923e23f28c9c76d0db120f68c9883c8fd71fac48c86d8a32b1c540ca835e914b22948c9c92d111946460f980cca31f166c01b84a507c1463634986910f7d462e24e813302b14626129822b0ac620a449e88dc9027241c40947278e4e1cc43df518783e6033a8c2c17f0dfa068c3919183903e239c49451818cca1a6a8bfc667061d45f61d9817d0dfe0d148bdc72310c224f449051798e9e145a39cc72b0e721efa8b9c3d322e545de2e182b10d3f0d34318c067053518b6318856b0c591a6634c87a70d3d45d6303862ea2e7187405d842ca2df45bc770516d8eb20e22003c007000a45b28b8c139026e092247ac855125a2452419c8f5106545be1799040889f19c4227515d87760c323c8c55d0ce2114a3c7c78f0f461e42004c009000645728b6c6a9062945ae0c58367038145a62ae844e9143236c45048ab915620f2484c93d1211226649688a48fc31f8444c515f800e00148af5167913223d649688f4898f0f3c2635165925a20f28b1c89b114d22f63f588bca2c3002400088f78b6a0fba3f2c7e511ed457e1bb86a9062d216e3f5885a91371f9444d515d8c0e107a3f7c41f0fde210a8adc62f114a22ae49688fa898f16a426383e686130eec18447ef8fde22aa8acc92d106520fe42c8807923e20fa325c8e30327243c403418f831e064c01446478c9615ec32351578322063401451558312061c01451538e9e075428b515181da04628a7c69b0b3a1a728a6c06b053508a611482230e8e0e043bb914b90d224f44985149875e0f028a3c1d103aa10ba8a2c2310472084a8a1c49f0926430a8a0c9d108ce273a89fc7ab0f46074c1c5513da06219fc817513ba01619fc80451398f561ea489bc06300ce092289ac04507cd44ce17382e31db1) (ReplayFast.packedGroup 6 0xd7a977c65325dd4c960769320a64701040705321a292202408b438f8eaa0e3a98fc0f9024d0e3e0eb8327071d4c76163915c92731ddc413c82712714c6e2fd920ca633025409153178bf61a6298ac0fd024d4c4e0e6874907014c460c58360a61f024c952530d80be0a628d1d1a307dd102e07e84510d3a102c093530b8b860a62984c17f03454c1e0ea8518a60b08e40904503839214a43a28502a5cf10240934821a5ce1a2a114c7470eee08a449891d305f91e560ef875b0a311a3e41088d28d131a3c3ca8688a607094497d5301a5ea4bfe44392fd91ca159a97dc7d3229120264048886a5f303ec8ae52f7a2920bac4258884a5eb1f548a451d1a3a207f2979c0fb25c14bc63ea914923761592977c0ef08814bb6486868ca5d700e4974c0b101cd244e43e8912a5cf24442b352e5903e221a971c6530d1924464728910a5c3199c8ae52df8ce2457296ec65d05fd202e08c880b0d194b6e45e8892a5b31d1428052d79232237a96ac64b02314b4e0bf91b8a5a3221c4729288a59f225441752cd908a20c2907d01f1f9640449078edca5971fc446e52c98802104a963c05b00ba0922962c7ed105d4b0e2ce85fea4ef08ac4795275822e1a2c405c80b122549c63328450a4d7007404c522d8b364a8290fc59d24c548663328694a42f03bc08c520d8cca1a728fbc7c723e314bc96051eb89323d228f2c667061546f643988e8a373206c0d151af817e048a8d3c7750b2e1dda183c3bb060d466e90b8298a3130ee48f251878aa246228a8c3c72335251637e927492870eec90f4941878e47c22b1c7cd0ac524fe0199186927b165c8d3493b875e46f249ac55924ed24ce2a99270925f0eec935492d8062486210bc74d042d1fbe05487ee87cf0f4c1f34927876a48b21dfc3af077d0f861e383e0923f0f1c8f5490f806e483247bc60b23ed239e1e488f691b71f548dc488b806e46ba1e1c3af07850bf61da82fc858b09ac16242c384d60b0a444c25b22a115962a8856487d70f241f543f187920fc21a2c3b306890a0e1348282850309a414042ff876a0bfa17dc3b505f5107e1e5841e862f09b418b43bd875e0ef21eec3c707b90f661e383d888e70f3423943ed87920fb21f7c3c907dd0fce1e483f288df0f342374477879a11da238c3cd08e1140e2a985028883155c220482d911620b243ec88b111121ce445887290cf222c433483b911620ea410c88b1041202e445880a8457239c115482591ce2092404c8e71011207e473881e802721f4009487b90fa21ea402c87d10091fe643e87f890bf21f442f47ed91b61fb246cc8db11b1200e46d8802917f236c45f490d921e2432456c90f1159214e48788529097243c42548c3924e230a464c9271191246649a8932919f24d4467486b926a21aa424c935109123be49e88ee8fe324f43f848cd927a2332462c93d118921a649e886890c324f44304907920e246246bc90711ad21e6483887891ab247c46a48b5923e22d2454c91f115121de48f88768fff247c3ff465f925e197a459c92f116523ae49688ea8fbf24b43ef48b9925a22e23d0c9450f41241649f87a091e7250c3d048f192821e82477c93b0f41197e482865e8aef23bc2bb48ed91da15da475c8eb0aed20c64798576905f23c42bb422b905e08aa416c831045520a6416822a8fe320a411540138fe2004a3f6c7ed00251fa63f480128fcf1f9c00947e38fc6004a3efc7df0025131602484c525790e0e1d8838286fb0ec41be437f87620dfa1c0c3b1070114062a9850089a3155426844d58aaa1352269c55509a5135e2aa84d6883b0f2c20e44218796108220dc3cb083511d61e68474a58315442b1455f8aa2157a2b0c5510ac14a4e1e79292a513097c944527f855649fa93dc2ad24f549b61db926ca2f315648bc52558556495289ac3cf226949461e79250a46b0edc91a524d87aa49328f3c5cd23cd480e12e9202a36f1f548db52118c1648428edc3d323b547761e991dca3e71b0c8f951c587a647128c7c3c7231d47361e991cca35b0f248d651c38ab2470a8bfc3bb22fd45b61db916ca2a714fc8a9430b87760c2a188c3bb0621114e2ae8452a57f0f4c89a45138ab2144a95ec3cf07cd10c61e9843088570f4c215442987a610a2226c55d0899112e2ae844a88a31574228435d87720d721b0c3b906c10d8e1dc8362890f0f54243438f876e0e3a1c4c3b707110e1e1db8386891f0f54247448987aa1222273c55b09cd0d6e1dc835a86bf0ee41af440187a21002216c3d3085910be1e9842e891b0f54246451b8ab2146a28bc5590a2d14562ac85148a33156428c514787a6451a947c3d1251d2d9e2d38b66a47f0f5491f519587724652263c049098d4aee333869ca57304c418a91fb02b14ade093806305314ad60cf92b391c2206e493881a861b0a5414d85c706194ac6184810301f60262415c82b04554abe01b83dea55b0564955d20b07bd20de4938836a5532194465c8e71195218e4938862a54f018c12452a584ca049a951c1d304194a8636b929f87be4a7644a891aa53704c492f5299902a246a94bc063251a0a6294ac5cb0b861d02949c5a507cd4a4631986390b190c1e3df830704914a3e03585cd08014a3608180ff00510f7e1e383dea51716140108298a51315443ea8562a50f3d4c816928583e23b9a245c3d50915)) (q (ReplayFast.packedGroup 6 0x4bf421653f7876e0ee41dd93bf852a0a5c00f943aa5fb10cc1f740c9813a0322712c7e50bb538863f08e09911a0f72701c89507b935b62a1850509cd32760cc871909ed2f3630e80bb05b909062d682409797182447542418482103c64e4bc7902a05625dac60b083d0906691942d0f7a09141dc83bb08a20904a14942f257a005400b829d0b0210b2120c24124a2348ca1683b9095612dc279942f09e235b45da8e091c0613ec5528c53179a05fc9eb86fd27ed2ed6691942d048a1ef422883b9176a30245528c4f18a630bc5e687cf04ae4f5c21a92fd10c92ed6691942d048a1ef42288bc7086a2ed25e3c3b9180630c45e38c35153e09643e693d710c24efa5dace2509f638821d6c4fb1615090669183ad00de090411983b9077613cc95e801500920a541b681c0875b4944691942d04821ee425584e715460ee41208d23285a1ee425584e7179605f46038257076e2fbca178c45039a0eec5da87bd048a0eb42788451189630b4a1a93d6a877160c19454398c024732a1bc8bd113d50d643294338aae03d4115543191361f8aa17c7b3047612ac25b8516a85b0ee41dd942b8b9a01ac14e542987720eec214842b284f160400e829ca84b007407054238b6a0faaa10c5052389469604f91a4a83f16d447544c38b52130aa0ec4b72525506e0db8372a8331adc37c44c3898644d2a0bc1470d860ca2a0ac6110c81504e0018005058a20fc18b5411876e0eeca02540f813a0332a06c59922a1502e1bb8609243550261bb8316a5534aa49f154078b4a00faa02c0af05a9500e2da940180a60fc29ffc4d9246d4ff6358813508e54fee2d484bd007f00fc95e53f98d521b5a9fbd2a909ad4fd61dc83bb27e7017c14a53f187621d1c47753218fa6096c99046c18fb617e434b46bd8d821af29f7c7470eed4e7e014928d273d4fb63d287b50d2d4fae37e817f09ad4fa60ef875b0a2d219e3e38866a7cf03dc07c8028810f021c03e8028901320241e153e58e260d8a89cc7a722720c3a9bac25d08ae4dd29f1c703030a0d129f0c17f0dfa13520fec39b03f94f7e8ab802906360d7a9eec31f07154f6e1898382a36702bc8d953d9815e039a8e8d1d125814f5e0be86ff068904a60948c56a5c7175c97153d5832a139a9e9c25903454f4637e871e96df05f40bf8b6ea79f073c10641458a562c4a0a0c145028209229e6caad0a5e29d2914c2132452074416d53cb8f9a4cfe12c933ea793005400e80e6a6f70edc0e98248a29f0414332937a98e7074c1c64bf58f461d543ac914f0b192ee63e886250e8a14843bb4a6997ea31645348a6d88aa30d2534cbb918b9296e52d8c8714da115c6394a5b94b6116c22c8c6e94b729a422a8a5aa78b19c40838450a68f4a74369531387220b049895343870245244358880a5eb02bc4254bf597724f0413191a69097184c16c48478caa0e4416082e9108e212c8e9888505fa087497d4bb98fb24c6c9e282630fb24d0c9a393170c664f249b48bf518b230d45dc8c0f1736097c32e80f505820e4497a91d505f94f2616c80b3015e04929e3c25f25e94f163ec8c5914aa115c98d8c34a68f4df49a393c1a78229529e1c1d324694f0662c845b18b94efe43f83c2822f192c08b52758fa2097493a53bd82060a3c187533b84ba4cec08c52cb8aa205fc96585668507014414153b18ce24ec29ddc7450eed4ee662c852f162122b645688e290cf4b0496b87748f43219c3d053b7891e1322114c2c104514ed6946830ea7670f541e98514a763041c18753af83a608429d6c44f244e4b7a9d1d3a3034522be41688aea757076412453a98f461e9c9d3c519274b08e48b4493984fa249a0fec1c70e8e24e40fe53a3903620a29d0c59507b94b1602885b725894e7e164915ca73b08e428c4843902a210a9cdc2c725bf041c96f539981924e5e4028896a72b1f944475393842a45141098121007601fc9b65391808a4a4a9adc3b726b54e3e01d92c700514e361fa844aa7174b1c04c5389a5ae4b029c3c239024d4e1640d888307854e0e31e869aa7030fe4226536784a6053c9b38e68a5e3097c978537f81ee04929bec63d262d4dee1fc845083f3053c0fc537984c2084a9bbd14903fa2094443537581de045a93ac65301de49d29b9c7d90c7a46aa9b8c14b033d4d2e0e3934aa6df01bc0d1536d839e0744014534b87364d2a9b5c17d03454da60e9922aa6cf4acc0d253658f4a1eb43c65363900a240a9b0c5fb0d2d4d7e1608fcca6bb1c343df535b8eaa0e2c35ec6bd0f7d4d6632e82fca69f074c9a75357806a03329aac0ed0caa49d298ec2c7263a08e491542c387360b0a9a9c0ed022d4d4629787c70ac94d3e163931d0f5e0e329a6c1c726971d1c1c053498c260b5a9a1c66701f61a749a18126a68f036c98c534582ce05740145343856645fa9a0c28506c208fc8bf533f8ace4acc0d1533d86120c3c33582daa677192c2b3532b812209949959339847e070299bc2cb0c3d4cd68a492e503454cce8ab8360a6631d6c28d532f8cce4cb62fd869ca34f025498a47018c76163232dc0d901a600a21bfc703030a135a161c747038e0ec429787c704a6154446e88df10d2208c48c838106fe07ec0fe87770eea469c04e86090d5204c431588fb22ca215447582c3062a1c0432d88eea6570244132811ea653116c97853278316) (ReplayFast.packedGroup 6 0x1b6436b824d03921abc18b83150a5214041cd817d11a2234c4318873105a4f5c02a934ca927156c2a785590aba31fc636818527c203c4a48c8c91051523e25d92448e77018439d548d80a21f7aa45c7b10f5215643c485428fd71fac4494e418af23902a44c59b24bd521e2d284c4a8c708d411e855928c552162ac8542a90715642ae94818176187421844cd8ebe152221dc4cf099a10f421d927682a74aac0a9547f89721e22a3ec5590aba10ac21480170af64af2079c455155103c607880f30fbd51ee4928722a8f3156c2ac945ea8ef055c94cd2990db151d60b88210a8e70d7c1b0831d28e30a342c6546f81ea4d62976d2ed078551b63e8845b240651ae488868ca8d31ffc3f352eda5da2212a33c55b0ab25182a32c6b7247d518e1068544a8c304f42444dc58d5204c41ef888d112e224c42a88171b89517e1ea91f2a8bb15642ae945b8c2210a2a2cc75b03be0e3254ac3a107362a52a2bc6071a23166468846af8d5e1d1c18b54558aa214ac367856324ca1c7a8fdd1fb062d514e9ca85da992f050464b5305845a4c1267fc09f19fd51462b88474a89f05644098800a3af22fc42e51a1a342475aa26c1f12315512e3a78512a89313ec61d54338c261912a16c6110859504e2c08298a813187421753f7821e033a0dec1bd035e09229eac54303aa15329bbc5430a9a4bf60ea851aa59b1e841a2527d8c0e475e33f862aa2c7027c8b151938b6a014c1f751638c0e107a8b0cd0503e2246c40a918aa2b711d4a1b88e6a2a31824172921a9c7716dc1414e338f5a1e9470ec6f30f11384638a93d49bf7027c303915b083d379e16681db070d377e01180e69bb714149264dc5920e0c5c445839b0db137063b087671b7323bc49087229b6f008c0714db384a24dda6d8c1350d6211d2479d43311e536b600783169b5318443244da78c1218ba6d2c87d125520c618b885f1061367618b887590aa21d26cac599006e45426c9c7cf1b171c7c495887d078535363e783c296ff0e845bf405584d2028402a80129a8f15ec2c386f897832b845e283931781350e3ef880c9a8322548c74d238c1218aa68ec01d01c5345600c802301c134461ef91970c55342639f83729a0b127435391928d1f1a3c0d14cff89f6108267ec5b50cfe176a3fbc0790fee176a67bc7e107dd33b61bb9412801310d4004916322c133a62da85da99a3458c20f4cc181ea475a654c4350fdd328e35b92308483348c1dc83bb19460902652c3b90776328e156922e88db00c41ef91ef00f109061208d23289611b264bc4ad246111b693e8d7b1b725124a1683b907760a5414b93f7009a007400f85810b0616bc2368ca9194a328c19b8339192e330401b8131094a33b4422c19924bd11b61db83bb07720a5c2c08295003a0b742d7804d27ee49f416f8db9285a11b46ef8da91b26351c1e48337067209b467f8dfb1b8a04c435483771b2a0c5c6f392fd10b911b61db83bb07720a5c2c08295003a0b742d78583003e01349fb927d05be35ec6dc942d006211b46828d8b19da33f42b886b119d236b46a18cf71b66369c1bb8d0911461f84422888d243648441ef8cd11b6212846a091c499d30edc1dd83b9052e160414a801d05ba16bc2c1801f009a50b419c8d1d1c2235346ed8e3306ee342445187e1108a223490d921107be33a470e84a1238a141471d4d098f6608ec1f783f10866132c216944c99fb09b41e383b707760ee414b8581052a007416e85af009a50b467e83df111a1f8442a88eb1a120ce468e8d4d1bb604c4a044d09876e0eec16e8dad1a860fbc3058433085a36c267ec26d078e0edc1dd83b9052e160414a801d05ba16bc2c1801f009a50b42488cfd1b5a350c67b84a1093636dc6d99231091a14142658db107e2182c417c8a1105d33f6248826d078e0edc1dd83b9052e160414a801d05ba16bc2c1801f067234746a68ddb0942126c1bb8e3b1c66365424685051c3933b616f8d8b04da0f1c1db83bb05ba0ee43548d9d06e61c649508491094a127c24c8cfd1a2a344424685051a1233b41bb8d949b3b1b1c19e4d8b84da0f1c1db83bb05ba0cdc19d8dad1a8637046d386a906ee36546d8842d085e10cc47388a30fc2217c446831707be04d424f8db31a8314146db4d0585be35540cc942d07760ee414b8295003e0074026833706723504682929b1c2135061368031078e0edc2c083bb05ba16bc6a08ced19fa34741bb86a91b1604d46888d951a1210b4217850508663454473849f0ede36663f5889e9b2b182c96692109b170edc1dd82dd19da09b418b885d11421fb41f780a9086610b46844d418332160c098925f0922126c2528e3309da48c2236c031285a0f1c1db83bb07720a5c2c08295003a0b742d78583003e01349fb8db90f6608ec6ca8d8b1a820cdc19c826b19ea369425283df111a1f841f783f10866132c2168d990c1602a447587df08da3674a26d231091e12a428c527da4fa512e1548d54a4fb0ee41dd8295002a0ee41dd927d052d509e44b83dc9c8316043244df1876e0ee41dd82d7284e0b526dcd44b1be2166c72083391b72512e2ca8d62a8930aac9fa544790c620a2a22c5810c81510e26584f6a883168c37c85870c8150fe0bf93d1287b460c0cf543b8c224732a1ac5a30f0a1be2a17c505090d4a6e252929aa8534e5ca0752fd9142))) (q (q (ReplayFast.packedGroup 6 0x9ac47b51b58dfe46d26a7c03d1a9d468617892f4a2a703f49384d378ab2454a02ac0551a6d4646116823902493e7600d92689c7b165448f4e35808a4ba2715cb4f08ae2d5270fc505085d384e99e82d49c0f098c9c94de38b7a16fc3df43438dfe0d0a6d7c5a10579365e05780ab22b9353e15c91ec9a77075428b4d398f6a1ebc36292689a6b18342ce858c9a6701941244d3185160d82493c3bd23aa249a697c26301f20922696c49f094a3e72695c5b70501349e2ae80fd0491348612b819e9a3f0f442e691ce99ff148c960496992d21632504c25104b6095c5044cc98c3a02ec29f842e993b19a42c6411781da116c08b920292771f5449d4c9b8d721be2647c0af05b532262ac93aa98d3194ca364c6384c24cac04880d701a245540e04c538f9a4f42617c43518652d7670f94831a9d0c56354831494c3148455646d785e2038a266cb5d16be11545b04471918a248220cc3391ab107a66348c7b08ae298202ad4bd00aa34cc0f486b11a4e13341998d3a83d3133469d847103d210646958c8f0b2a0f7c44b8817111a22e402a8d331a3e156423a925f02b206640f186d7248a34d437585468daf11c40f485231879133623881e9083234ac647859507be224c48380551a66347c353925f0dae0664696447183d210646958c8f0b2a0f7c4498907112e205c02a8d3308e234d425c8d3b0d4e1332238c1e91a4a10646958c8f0b2a0f7c44b8805111a22e444c80551a66347c64485590aba11c46979483085651748ee8d21013634e466482e5232111c62a785590aba13ec2388c4f08ea30bc2b886ad09e613c42108aa518a6029c12c87cd08752f4e27d945119fd106602a8d33083212f469d86a70b2612dc69a8d2507921d942ac855d1a622f4c697948329363484664826b085251743008d3905ca46825e9c5590aba277621a84fb185d106602a8d331a3e07a40a58d250ab215745e993fb193634c4017947d1a5e10d420c8c650b2213ec69c8d352722518a20cc05307921d942ad85590aba10d44ee8c6318ca464c23488a31136004c20c88ec97a7015469981e91a4a0f243b2855d1a76164c3538d3128fa34bc21a89dd081e326c5e991930c0220ba5e9c02f1a4a014c02a8d330d4e164c68f81e907921d942ac855d13ba464c63288a31136004c476809b083210c4697405583d23494121855b0f6e15642ae83d508ca47cc1b180551a5612ac698923f0912161c01184311a5e10d46318bd30e06061495484d480ab156c68f81e91a4a0f242ca8c8f00aa519491f8d3b0d424a8464e925e80ab0f7c4498907112e205c44688550ab615641ea91f31a4e09b42328d1f1912153c25484ad1a6a34ec35480549a3f156c2ac8133026234cca2f8d26991f00dca5e41e99b2e17446f18e070922052c2ad855903d236bc2528d1f191e34ea6d7c4910ab615646958ded191f0aa4244923f003e160c64741e98922052c121855b0f6e15646d78d2b03d237b26d7c4910296090c2ad87b70ab2129468f8d3b03d30f548f9923f03d20d7c2c18dae9c0f378c2489465067236d26f1cd97093612746fe83391b55365e6cb84910afa48fc2d48de30b4a522a6f1cde31c7a12747154de38946125c71a4d97892249420f6c20d0f12151a0f4c7a90ab61edc929874109ed015644592a124be1b6418a81e903da015429794929a5b1c649224d258ab615746b5928f1a4934a63538595006e126c9504cb189360f7a3b2c5b50eca378c2018d6a991f0a6c1b3836909ed23c60fa876f29291d962da85b7297a1d9424884a50936384ca328e068ecb52f42da85b71a5216cc2b4856f0ab615743b28e130e6e23c494784091962323c1978d2691e352f401b85691a5216d42db87651c261cdc1ef888d10aa16cc2b785af1a5a23c4a648cb1191e0cbc6cb4c8f806e0f7c44688b910aa156c098925f062a06640cd834509ee219425688cb1c0e135c23948f1867e0d1c6cb813106291d96a5e80370b6a16dc69485b30b6215a42b792a10e36349401b83df1126241c36c92a1191e156c2a7855d251e1d9447888631b960cac6cb4dcb806e0f7c446885502620c549eb925e8ecb15742ad928f0eca372a647c55b0aba323c9478c88a997224447e86269c0f156c2ae8d33251e381a694c5b70b6a34a26d7c2ab248132c62ad855d19624a3c64d4d298ab615746d7928f1a5153261579240a98f161c2be8648a98b02bc16c544989265122a61c4bb0a89530620994bfa51e0af2a47c1b5291d2f2e1358591179552f667994bb866e3562a5cc4ad28c92fe627d8bf8a96f0b840fb80cca72b12cca325221a72a4882a5ad15d233552ce44b8805019152c62d69250a95f04d418b54ad886a525aa55c5b700a20a8414054a98dfe23baa33c61305b54b4625a9466915f097c3ea92d1078511064578440a93b115c077933a9bc7156c2ae85b70b6a34ac9478de291a70f2ca4e813511a5384e2ad855d1a764a3c70954a780924a4a704c8991c11527e2ac8527293d529601a80cd284f2014a1354a38c26190aa50c9110d15527e2968c4ea93b13ec6d8540fa81e4e5c1f0549b8ab215748ee5499924a23c2a4bc0590b760fbaa4ac6a72532462a9a6c045096e4a4ca4548d3917a1fa2468c2590f9a4b04439d2650e4513362ac918b0db2078c26646af80ae1f7a02ac6a9102e166c1e3888b0262) (ReplayFast.packedGroup 6 0x832af1c1610419209e3d787b5104d57863e18c24a71314bc9c455df8632379aaeec5a30c81576e3de87bb027e540aaecc0b72b6d575e3e79148ab830f44ae055d595fa2f8c1cd8c24aba7148c60455cfab9e2c4cae8c39515d1573ea8c839317ed4ee69dc8c60ab9b04f40ba55cb8b4a104aae4c4132b8f171420055c5889a146c28c83f5095213daae1c7af0f4e0ce43c455c187a655b4adfc0fd089930863e687cf184153863e794e0ab7b1ebc1c595b6a8af00c424d9456ab77019cacf55b984be094c12c8a729a6334c49ef51bda37a0e0aadbc61705b9536613180db023d309e11794d88ce715e43394be5984e2bfc1cd8be4a337466c15e55b58dc6496aab8c22f2ae156ce54e824d15f956c61798122ab5f30346058455180519ce2bd8672ab5b14a462755ab8b3247baab6c5852ad9567e3de87af0f761e9cacf55a98c2a10b2ad3c7bd0f76569605680ab049138ae7158a20ab47005400b8108aa9302b4aa455a1882613b4200559fa47a0a72abfd1552afe00a2aa7d54f243956762de85c70579493e130816906da493c108808b01024db2acdc1ff01cd562e1e885fb0cc61ef43da84d907fa138493480290646466cac58d38a70f08b49c35599863248d411b835eab2f1bd433186650f5e1e9c2748401082612dc3c555958082039cac9c02302e9564625c84a91a7155be117956ea297452c9f751878a4607248c3558f81ee039a465c8cb110d4cf600e8103267956363339556a87b50f4391558b86720af2aa7c6e30f11535619094d4a4e714f4aa748738dc61b12432c14f24e5218637a8788903f54a437e887286870d0c432886111ca207c4908563033e128c38f558989ee561eac38e1107a24872ac3c3d52439561613f93e2ab0705ac07355818f0a1922abfc15f038155161b39544aafb097422b856698c751642a2482586da05a463143bf8822048a110c14f04ae0e8429883bf1106221c40d8825044155ee0be86ff2a55545637a951490eb21d41d455798f5e1e9c3c55577a3be09ec01e8122aaeb0d7c1ae81910531502e1c4940b071555ce0ed82d8a9f353e44145571847e049aab7c23f024907ee29881faaadb1624339556b8f5e31ccab0820caad34acc96053ab84b24eaaab3c60d0c8555960e983190715556637a9558aac7025415e55618c2e5312932d2650e4155663d787a72ab10886110819eaabf233c482555d8b7a17faaadc7bd0f7608040b693e7049155663c495578c1a191264ec66d19395556190838aaaa71f0c367871eaaa3006c01280e6aa9f11ec69d5183a3063482aa6c7af0f4e1e22aa5c7a70f6a0dbc36f8740aa93080c0735547863a0d7aaa2c31d264d550e2eb95408f2709640a792b51cd114063a481cd0a011c9624085448e431c943c98720aa831bf4391553f82120922a9ec093024554ee05982d8904f146c11b84e683f71dd441381faaa7305fc99a5537802a007413180e6aa6b13a49475533873e0efaa98c06f07d2104a9c4d38927dd54be254851aaa5b17b434c52b7a61a4ada983c53f260d54aea1e871e97632edc22b8bb0aa531f342b35527832a0d8aa92c51b2a4712a42a6550581265412a90c18509a952aea55933caa3f018422647a187661c0c3d093e2aa3b1f1c29592c0aa37098c69355198a5e545e1d08b8caa2b15043c5550788aa0964a835513863248d2a88c17d0685543e28c851303b248c2a86c7d10acd542e3e8855e868b218c1a25509882613ac94755078fa21a142b3550581fa4a9299fc7d5267d540e0a18248aa03077c0eb848ca9ff1f34a7ec1a323061c7aa7dc19506c145ee3d787a70f1938768bd93e284371ebc3d38e1c834b1c94494881f0343069410d81a0844308840fd54f990c60d0aa7bd28f23d20c22a7ac7cf2669289622a8a24a66b095c99a54f38162038aa78cc3f0c4a310aa77c06b053153b63128b5aa9bf01448f754ab81fe537a419c5b7295620cc2ed4fa18dfe4eaa7c6cf8d1a5a3e82a75c6ff02fa49daa74c05f00ba0d8aa73c7cd04b2159aa72c0f11229538e490892b10c221f41a2821b229153868a4947ba8f6220aa6fc0af0611537695a8566a9b716dc2ed530184be4c02a6cc23f023d4c063ea9300819f1bfc39140cb819e000c06551ef806247ba967d2cf231d2e7e22b8b9ea3df01e48f7891ea9af49942b354d583a60e2aa69c6ff1b71242e492890aa9a303ec184468591c6243434254cf81f653361318126a99302bc07154b9973a2dcc1ca8b809a87350c0ac54b784c60832a4ac037094a524e354922ca9171aa40988316a8a7514c1ee547d8c0e5032a32c32b071551560ac800f01995146131811ea89b04c418a540b816e0b629ffc1cf0291234e13688d2a7f71274a4a4c97a972325a5fac7af17e94b2e12c92caa313162c8c4492784b6249a478c49711e14fde04e94b6996300dc65853ab8f8651528b0c59722c14e4e01693f6a4eb116493a532584b64c92924d3f524914d4e2cc83d89a6b16f469a4cff84a633fa08bc25d022d4abe2ca92aea6a300cca26534d806a0f7a67ec59119f94cae2cc9174a4fb164493e532985c6502a89cc10322714bd612d9352a553097499445638aa2158a8e3c3b5238d34c60c88d30a5430e74981525389864d3271dc2a11c75494625793fea427094c9a8492f8eb224ba8f9c3c7242524b61e3892c91ef)) (q (ReplayFast.packedGroup 6 0x4644204808900fe06fc31080910f5e1eec3d3864d0f6a492486183692a2619c4183958904c656cc31f878b0a3a55b4254955b12e2258c45789d2aadb13dcab685450902561aad9c5a704f556aead58f59093e3d22ad5c4a30942410aac4c6f30dc61bd4ac4559d8bae2c42989c39317e127262e382969227244ca8a49c784c64c4c10949639392258c2eb89c695df1f44577556b8dea0cbcab55583896252c2345c68b2a291a1618c926c8acb1f443428564aadb0dcc70884f6aad70dcca9384f6976b2ed45ab556189564af2aacce85203a0a847d3554f8b425572a96cb4712762d525dacb5508aa2d3a569c4d9029117d656985f49227244c3434b858d164bea339c6732aad1a2e489868a96ef02a45da4acf970a2b3c1c98b76a8af169caab51a7832a13da261c4c30245263e2d295568f1b30fc61e84551855130e3d787a7131e19d43308665234e0b7c31e925b0f1a47342618339067657cc1ea90191d0a404480f901528ae3d127b6cf691ee612647b651a7931e3f6c048952d23bd263e04887b5234e556406c95610dea1bac95e955d1fb60ce4199954e931704cc24d925e92e325c44c7825f13155586afb9558aab71ebc3da85c70536430caf4921caa9f553c2095559a34e02448ef555181f64ada861c5c705313abe25795cc843718fc10d4e9b9d36129424d90c29d3742d424e90b09cdb1a9c3548e9a9ccf3abc7328e67093239b2757ceaf094a126c75d4eaf9d6a127475740778cfe3a42006c00d00ed553e085957106be45347d38e85203a407c8088051054256aa8f5c4e709ed469e7ed821aa267010425a95cc9fb702445b34fc7a4b21274252903a9bbf00646ef4b7b96f630327d6c6a70db136ce2eb95a697fb1f443c94b798de62de25c4c7af0f4e1e2410d8b798dc649a2544c3931b6529a633491c52b7d21be01b84a52459209602980511f591b0e36195f08beb2e2457e40e980a601447e34091812247ac98b409181d202442fa80fb254917d6074950501220db4132956d104a048cab8826f2b0503a6137809516f203a407d94cd0f4e03a4338866b23d61ebc09193872aa24f248e6886f0bea553a437c67122f621bc27484b72b9121be3d784f70a8a146c240821b243903a604a8b7901d121967e682e52061218617091331fb5214e5fe95b281d303a413191eb234e55b43d387af0f1a1474aa686c723961ef43dd87b502464e1cab880d701a2082c06d8d2f2ad62184ae18d312b3e0af42e8885290c356bc437485390a629a4ad3872104be095c4908869151103a6137938702465704b0f87a723d61ebc430878d0ce6556428e959d01d219ccab0955b0f5e1e9c27b8545226a146c26c84130ba21e2436395ff10c92186ab89387024647ac3d787a701fa2184b10878690c31ebc3d388610cd21ebc3da84f70a8a0fd4b0b95c4ac3f0ce4b0f55ff97fa569caff56218de61b8c64e561fa3d65532b0ec7d128d52e265f183971711586e2918c3a9b67071c6d955b984e600a2aadc7af0f4e51643c4878d0dea1512989c20d02c2556a432cc0f17022bdc6058bdd072e21924e2c14f049a55ea432ca9b180a2bdc5ee81c710c921be6078c0d0f96302c2af88dd23a62e045d68c03138a2f72429c93b172e313c5f88c31176e4c4c160886f10a651baad9d5b92b65581e1c9839d16e557fe5be8b8d18b1569e3e796070785565e1cb8bdcab17050424454e184ae1bf4a704b7b96f62b541c88af0938b0b04a3749c39f3212647c549639386258c4e39507138921ce3d787b510e547ae30691eb0cce5862a8ac7d307851a2e3e9868aa3d7528431c86910cca198c3de87bb23d6098ca8a8095270e55c40918d2f2b4e035c9c884132b161002a8ac7af0f4e54528f5d4a10c7218f434886650cc618343d787a70f6a0254ab8812304e65544073926928e60074371959f057a0cac3c58d392b2e4af42a295ff082524468f58f508d13542c488868896f317f45bc52ffa5fe46dab0cc27504de1912b0bd42109cd5286137860d04ea19125bcc7a70f6a0dbc6c548218fa22082577d4a10ac107e612681f895a72de4577839115a51a1e3e98686ac2b1e9c3da8d8b8dd61d025bdc39d07262dea5bcc39d07262de254cd5cd0d892a463e786ff1b152a265488a89156a4c4c54c547386ca51caa38c365032a53ecaa39470aae749b4ab99234ab070704ad3958289a31bf42684bfdab72095c1288a78964b2c941ca83a115dd2c965fe8393164957d6163832124d92cae3378b2b0dc657d2600c13d0d892cae3d787a70f12086c371921c94db29b462e4af396560e541d08af296572cac1c98c00ac2711ec2a6561189e652c2b07c4b72961535e3e694d718a5291e51c8a46ac1b025c15e560b8f7a1eec30b82dd2bb202cc12448678d9e14ac4335609890213dab03cda50e4158060cd87f0a69705c410a51f18f8647c251cd60114260e6c51c514ba2964d2ab02c3f509cd57863e795e0ac0700e40705601872a0e8450855ff89021002afecda527a157ee3068640aa530974a9455f9a722104aafbc7af0f4e0bcc3c455f58c1a576e31f858cab77576c01452a78f7a1eecadd92a7053957ce3d795b50c7a086c934481f8f9a207aaf8c147091957be0b4923aabdb1bfca7055eb88b63032af4c31d0d89509600a9424a95f1aa4a5755e783ee286aaf2c2130976) (q (ReplayFast.packedGroup 6 0x163c2ab85530aa222743f088b51152223422e83dd0cfe000c20e96589a9715f42ab85511a96117433f8e2f1a3649447074d4b8afa15ec2c785570aa622c44598899111e38f41ee8003083a352cb2e8e1524a237fab2ec57b28423814b28c409196938fe2be858f0aae15442d38ce70cfe117445888b30fc2223c663d423231e0f6424c8cc69c33155c2a996509a97342ca108d12998f337c663925119b533962ab85530aa2141470c891f111a223c44c88b32ca6107422f845d1c7e027c054810b0cea33946a582f101ca14fc323565b896a49326edc4b51bb514ce2a985510a654b6e24c83df25b611bab2cce3919ce386ca108e2e88df154c2aa86a708dd35f62d08d7cacaf02c401445338ed614ca683c49f094a382c6839655836a44cab25c10f2c95594e2ab85530c0e106aa11c5570aaa508ab28c09f0839593e25f94a6ac9b0bbc425564b805a01e2b24c52f07424aa2a7cc76d0b2e18a2096c12f025a04c4a7c5647979a45a241dc27f019e0a9441d892a8e0318d4380518584aa01d48c256458c261922a04c0bb2811590e38487409b6f00646db5137a26e0a72b20c66722fe0b6e16d830a8207040c14d563fa2e658c4216563d8d7e1aec3df563181fe457216dc0ff05b557f62e1829aa5cb22d444846b38d6a1acc3df52dd84b61f3cafe83c2a2b705840b6928c8d5b0e2c0a4875b0eaa121a33dc0f525b913f63ea825f0786220c49286fd0e46221c47285672c6205fc97286fd0faa097c2a883af08aa19ec45783c3110621fc40d88c911de34849f593e10d5a13f4099805322b533a64418887119223949f5957d19d2459c473563b8c7a1a62b1cc7070e0a1632b1bc7d504ba4e140cf55db8c6e576ab1ac7db25221c1436e87409013096c4048118ac6701d4972d3d325ca46dab18c17f0dfa1f3c1e18883103623244928d2127c2127438f562fa5ca54528e4c5e5239158a63e89628a39317c48e751c787ea4f12426c5d70f9603b48e4884d238d58b63e5845b2c5223844718925121a1c74b15c79d0d1958a612e845b0acd235631693630195102e33287d904c6102a242c4850a3514de251918f11aa14dab13c59b11161aa494c56258b921efab11d01b203e1dac810562182ce05741dd928d049207449a2561f80524a3402f830ea293096c8a4561d82d2085249cd1d31271585e0c581c0ac2b096cad356078d6e121aaffd5ab207a41ac2528f52abef128481d42198e8e0862af1c5790b02190a990c45926415786831903f09363d52a3dd47b0785575681e906109363d4a9a1c2310472036ca5b95e302da4f9a97fc5410f1d4bee3d787a30d2d178e3d787a30bc61a5a427c5e10bda473a2f7d13d205117ae3e782fd84be4bfa160c7af0f461a6a111c5eb0bbe473a10ec51d0ac508661c882c10fa6195410c82fd043a088c9a14219909e474c435887f0702086497d45e38bc617bc8e7415b8bf21f6c34e415582b600140aa472d8b3a1604307872d0bfd42060998131210156d61ca8abcab0f4f54a5b854ca7bb07cc0fb8f46982b02ec5e693dd00512d3657c8bdf0736305259ecabf169a0e6c59e4b29872a2ca2aa3cb252ba90c0e1818fc69a0b165c6825161806645824a2c51f1289490e1669242a267082c89955458f9a5782610c7cb184153ee3a595b4a9df1c3caa354d58e1e5512939c75324e54fde3aa94d4a60f1d3c98349c78e2a53ea418c5cd29dd10ee2ab843a8883155c22044c384da20c2183d61d2a1902469fb86f30986271c208840f060e0224048875f04f60b7c19d901f202e40748088f450cfe00dc316919724014fde3d787a70f12271e04884c3012657fc03f8785138e0c1c37a95f709ee132c20480892b0e18fc95e901b201e40448098fa7235a2d9c17788a31dba3f2c402803527ed57feac382ef01222d9c31e84c3060e57dc31f955d05be042c2079021203a3f2c8088edd0b2652ce01a94b307b957de2089614ab8700f4ad94307860e57dc31e95c2abef561c18384c32beb104434c55f1915e2e02af4cb91172e11545cc55c9854e20dc44155c1ab822b02ae2cc0d17e60e4c58755c1967e0e4c5a3558993e627e423389ecaadb1854214556b9702581c56549c78dd61ebc3dd87a7138e4922183c3070f5e1e9cab586eb0f1155ae26180932ada02442618fc7060e1ebc3d387b52ad61e22ab6c7af0f4e0c1c261809301220dccac48788a927387c3c5529fabea487292cc59d0c89430e926853f2b993f6e0d192e507793f1e02f90c29dcb1ebc3da84e7046e145a46ac8d5112134a624e8f0e995330141ce8b06938f5624861497183e6056400780c6860f130c0df80910f6a0c1c4b886eb2ad525c61958fdb2b0e130c8c8956f2ada57044e3897109e21c642048411081e1ebc3d3878b0a8a1d7c19b82ef0a3a0b7cae28d290a0a3b947e390351e623d2c7a18f4f19523d3281ac59b006e129494f86da9f8f3f74806905522160ddc3f74ee585be40e47e79035200240dc654c377195134a64888ee51a523b1c7ac8f491e8600d4a494d2983e234a47764ee595f622bc58c4d299dc23ba46948ee492233f1c4889258ab8b3ffc76f90331e8e408c35484a5006648b2ac3c4c301120244ad9556d860e130c04481bf01224ac4aadc2ef2b6525c618384c31fb655bc0df80910f6a0dcc4b1c32b06c50c1e2618fdb2ade) (ReplayFast.packedGroup 6 0x15a422584c507aa163c45e8d4a8ad315a40158d87080e100c2048df31976166c24f8ce51c6d2abe225844d0f5e4e7244fc5130a2a1ebc9d244c58ad2361c2ab85550aa231ac2628c710d9e13ac637482783be4cc2262c02b000215a42a88557260e2c542aa8c6b09da15542a8855718d62abc0a784eb098a31ba2b4c0010b1e15a42ab85530aa213a46338c7713d60fd444f8827117b120464e45698aaa15442b48c74913f112c8b484d907fe08e428d85358ea61d5c2c640498cca45a2000cd4b000200ac6c385510a6a38dc0248df3093e2f52024c001005614d471b858f1b0e154444f8e2d095630f495e84a30092346244fc551000200ac29a8e371a96361c24a8bd48a6b10342c783d31a9615440008d871aca22f429a889e97ab13a461e45358aae15446188553189e10946a5800107a6163c6c3854f09b2120c2878479090230f464e8535093e114468b8c9319c608c407e91ff271e32e245ec5570aa230c42a98c4f117a13642418479090230f464f8535093e010468b48bd8aa2227e2748c3d0932127c7144569805613c464085550aa230743cf821f0f2e51ea29ac4a5094637ba262c79f043e089c3cb943c88df1e7c10f87970e463694a8a43eb81fa1142000cd870b1e00ac29a8505098a10442068c7d0aae15540008deb196a38142cd803100a638841f640019b0e00ac29a850518fa163c2628411081a0fac000889f117a11bc24c8d6487d737845ea8cae8003155c2aa83eb07da15a4000805325b632aa262cc7d0aae15547068e2d098a103c6f9859b09324b6c2378001192913167168c7d1c1a155c2aa841319761314029846f192b50dc1f64c7d880610242038cbb1be638b45eac0310e1b166c96d4535883a1c3429a48b7817210ba45ac7b50886139a458c2f30c911c36274889d084a361c2c7802b11621c3428288a7094a12646898e2d116a22da45dc0fd244922de66f83d3116e2f541fa841111752f562a891ff082232d245ac20b0082153407080fd07ea024422848a3802e564a386c89d0e1a361c2c7802b0a0a22d426288b107a6109445144c5898a1034716849d1a31228e1fa84eb0056163c6c385570aaa37cc6f58de1082212746558d0100a60fb445187f9116e139c11f818f08a20104aae8cd7053e592a45dcc2709cd1c36458858f113a14141e983f524e208fc273870d0e22163245ac50509d222d245bc5bf0e1a163245ac4eb0aae1544633802b1b0e1e5c63e84ed07ea2ac47088bd522fa52c42aa8deb1bc211bca1b91ac916314d4211889d8aae154461845358aa61544627445d8fb21e2220dc4d90952141470f8587090d00ae22e8d87083600ac6b2445d8806361c20d802b0cfe155c2a8845d113a378222ec41b0cfe594c45a8d870b1e155c2a985511176117445888b70fc2235ca118e0b1bfe1dac95f853519b607dc6e448bb883619fc6c385570aa2124425588bb1162117245acd87083600ac45a960f1bc122d620d867f0aae154444ed423113a22d422e4c45808a02c4070402b8cfe164cb2c9653116222cc3f0888f2846463c1ec9201123e127c24c802b006a325465983d90932247c65e965101620f4c1ec849f123e463c26c8c451a2e32e409e8061005131162a985550a0a311265ec4991c0a341c657441d8aa615542a88c7e81bf010c06f441b883a106a64fcc9d089611440588105005122ee3f088b9284611bc70248a98c22163220ec41d08bf1244a58441d8b1e15542a8841d257a13a4623441d87ca229a20dcd870b26154c2aa8d65083622a401a841d25b60f7470d8e2f111a117c3f08e392846141470784d9188922a66b2841b1b0e164c454849925b611bc01888bb197a226ca1184091c1d22a66738e2f08be38e425488a7094a346c89981b71b79229e2a88c3c88bf164c24f8e3f07b1106e20d845f006a0bcc665445f9b0e164c2ab855107ba223444787e11166508c22f82f3199635a40878409193d107601a8e091c31106e2c78d870aae15542a888a92cc6107422f845d021619d432295570c02161c30888a701ca106c0618b05271a2c22453c5530aa24c1c627441b8b26155c2a98cdd0836229c44c889b111a331a20ec5930aae154c45888b30fc22264447942307ba247c8c783d90056000c01a849f0932107492886451966325497480b1239a102c0714c9599b6102464a4cb399ba385c70a8cb32caa342a928c5870c2238546ff92511a15598e6c385930b1e155c2a985510c92191c30085870c2219d422e88b111661f8444c888f2846106c8c783d91bfe342c24c92511c2959862ab85530aaa154463f83f518d9597e2c086448b1f16b42c756538aae1544b29845d2cbb22cc4534d7d803e05d2454c551172d163e6b28d870b1e35f445485a72cba00dcb2f849f07b2223471f88b908dd597e2be858f1c72345cb2c88b111661f84447942307b2382c24c92511c5159762d3858f25b60f7471fc88d111e1f8445994232cb238bc71f8e0eacb3155c2a8867f08b938fe26c8d4b8aaa154462348a99afa361c2be858f0aae1544454803525b60f74446888f0fc2226445994231c32117433f85a71c5e383c70d850509b212a424348a99b0e163c454849908de22f444983d89153169c6c38d7d1c7e14742ab85550aa222a4a118d4b094a463c44788b308ba19fc7178e0f09b212a461c48a98af6))))) (q (q (q (ReplayFast.packedGroup 6 0x177c60f5447839e058410854458d7e121a269c17f10362324690849709a54e969d28b54a87b45349d854378a622c32433c39510cd509e3df850d27b9508e3c1877d0f7d504e1cd914aa5cb4b9423053ddac7a12329d2cac12a322d6a9cec7d91c814e661ca93eea71f03f4092475d8a0e1d729c6c60d0c1e1efa9c2c17d27a54d76ad2953ea69b15e4a2253318cce3db2990d21d0b1a184c8ae4bffa6da098c124812501a2455a5f2c5050a8d2e7e306861325f12ca659b8b2f1576546459d4af197ca2ca457883a117fd2ca61c98b28946328c45cf8ba2a5b74ec4ad4917306154aee35b848c884f040421352ab8dba1b9c2c6529fa76245ca928c2d905aa186c1c55221806a0f728ffc7db088d38de3098e369c13161c70451f5806e0f728e8c03d04de02628c1c0fd01ee10b28bec6a9062d44c601a90ef8b2a16dca294f6d8fb21a72772c0d5114538fe17694c483cf079c09781589c731e943da869c9b5b0ddc6d682c49c6f519c16b80b3061d109e21391689c5f20c48a692df232a4a3a716c7852bb938a633295c69c4303ec1874e1b81fa012270cc61305e2323a70bc7db0bee4aea318c18b0c613856955815490c321849114e0f8e2a549a706d2211c79382e1fa83ea9c130b2c4a14e058b5609ea6ffc42f1be6504a284c6190a1210ba6f9d40925be10aa6f7c29b245e018c8ae4475917211d26f5c50509193786142830e9b9343bc25290d29b7b05f4a23951091570b8c31788ab2421369624f934c9b0f161c2464d698ab64d726b2c6bd0651352e2be86409a3711645c2421b84364a7a1bec1c706f934662d492bc9a2f3f2c7fe8377201d344e13182109a171f2c4418885124a2434b158722905b0ecc0be882c9a0f2a9c079c0f3153d340611b838a99d303bc9904ce78e1e0c741b14ce5a412104a671c7552aa9337e0288cdd8b2a11b266dc9c9245e1a72665c6550fa258a422d946a998f141c2434cbd9d363db265dc6c31c2125964b28028854f175c1534cb9834232d612b938499671ed47e38360995f18442174cab8bce17cc2c64c9f993e2e741ca8b72993f0e7c1c88bf6992b16642ca859b2261324e2ce8c830c813216a1380ca990716042bd85fe98ff0ee40c6950318fb1c2c1af4c7786360d6a638c7af071531b63e7817f23065502635d36d0419307e9348696978b09fc5e24bd9806607c40664b65920647f255ac39b17b9283e12b825b141d2a4644189251192206c12f866f0f9a4fac0bf954118a658cc9e9859300a633a2532d5db0f11248e13f8fa6919f4f7476381f51dbd22f65838c430a5e30f2453c04723d9227e135809d0fbd227644888fd1a451e7e9cc891e8f2f12649a6929d1f591dce35384748def1694a0a466fac5246eca8a4569919e231a285c3bb0cde1efa237c26301b6084a223d2690d39108e12991d087ff4d0c91241dd83ba22f2113c0392cad087e199838a825314d445485188003227400081290e661dcc2b487a70f461e94363821f0aaa154462389d318b20ffc22384d90896108c11386f90fb2302c62b8a9108de2f3c2eb947116a9089e09487a70aaa1544623844709b21dcc225842300021ccc62c89d30ad21e7c10f82270f2e15e428544478aa2000409487a50f461e9c2b487730e66155462383ff09da11e21ffc9d3095a1314223842307fe1bdc2c6447988f213da3b9c77300021b1c3cf8553043e1e5c2a8871f125621f41e18c1e8ee704a400085530aa21ccc64245698aaa15442b48c46898b112c26291688ad304a400086b70f4e1e9423cc3f5088f15a422841298252000422384b9114d111e2a98551088e352c09484e918ed111e6a58447113e136455744479a9611e411c84470ee61eb426d851688f3352c23c87af116b0fd422844798252154461e8d4b0a9e11e428b8237047622d43df84df08a11e6e29a858d08461462271c6b50d6e34ea224c1df0eb60e2a094c5550aa2311c22481290aa615442758c84825315442a9812908920fd407e8a6509da124400086c70f3e154c10f82270f2e154455a84e317b22a4460f44e38d8e3844361919506ca53f403a8b64889304a4224877309b61124094877309c6112c21183d30e221c243d682450a9e000435980fd0472124428b943509da163400086c70f3e087c11387970aa216a42cf869508264f0403794fd154d138e3d684e309891dce122823f0a9e1efc1fa84e70a1a112a224c4eb0f6a04a411f844909ce000435b83d501fa1994334866d00021e7c10f82270f2e15449e0850b89da1b1c2858aa682530004363879f0f36087c11387970aa231b463584ed09d60fd4226927108a20f4c2118425154e316409486b70a1731c42c641298f6a0f4c7088ee509ce2f3c28e850b045e063cabd871f0296053c4918b0d123234dc62d8773025203741064c75845e0832638c5a90b3e104c03794fc98df167c37c4c6d8cda0ffc2284c6b80021b1c3cf8553043e1e5c2a884eb07ea32149388c830e3e24ac43e9515183d22a61e985a311512f562fb869c917b076401444c58472111428d402b84c647d2000c02b0aae154c2aa85510002131463f8c6d117a13642258665190613ac642846f183d22f600085570aa615442628c6d0aaa31fcb30858f889611343da8569847e139a262c0010056361c262856918fa112c22687af0472146a2b4c4c50002) (ReplayFast.packedGroup 6 0x251428f84550e92273ca8581cd9c222374a5489a68397024471040eb93b213a44e784f301d5070e2a084c881d703ac0e541158f9a33fa075c11501d620d44e840eb93a6045437a817f0e860f3c1ea825901d659540e1819f0296132428e89890ac5070e12c87cd02fe155440c881b118a23849f093eb0ac6539c67f84ff2cde25ec21c8828829b4acc2b140eb8e86045412c87cd02fe03ac0a594dd029a1aac4a6414d84b21f340bf92b519fd03ae12c87cd0dea05fc2aa83cf07aa132428e856311c223249f581c3029a08741e883d301d610e422689ca8387238443188dd129a59bc0e187f101de03b44bd957b12e5070e0e181cd12ee48d4a8983132a2225d20a6c259079e1bd41ea84c90a3a158c47088c927c211ac23487cd02fe053410ed66f230d053612c83cf0dea0f54264851d0ac6238446493eb0ebe12444a4894700ae09640bf86fd09220f1410e94d7103e05342c988f329ca1b624a4c2590ac6238446493eb00ae1d7c07794d7103e23ce2c98d9911cd20d629d89828e8704542a083cf07aa1bd4ac9421d879e0f543e682592a56067c363881b0992238410e46ab88b6115c4c28a0312f5045627981148caf259c0bf89e0822b04544e9443781de03b4b3a411593b60454a8c89c085030f441ea89a91c2227820e5c0270042009400d8964822b009c0108025003625944ec825913b61f1c08a8551079e0f441e983d50396206440d88c511c2539c960851d099205c43a1897d104e4ecc2898aaf12ee08dc3d6897b27e2139c21b93eb12fd072e4ed8115079e0f441ea81cb1c220a040b884c90a3a09643e38998850309643e383cf07a20f543a1897f02fe4f4c0cf806f0296132428e92c111c2249439185d10825072e12c87c7079e0f5414084c90a3a4b04470892503964e144d34281829605c40cf817d12e9072e12c87c70aa20f141e783d510c6072c14089a702fa1bfca8880cf27ae067c38f826d0262164c15085b700a2052c017918b0992203428e915910aa23ac9608d2b106a237432b93f085031aac364871e8397218c464825927c2072c0cf817d11e5072e12c87c70aa212441e783d5029600bc264851d258223744748281025e05644068855039626740e688f3106b1bfca88917d0e3d072e1e283d307aa209c29e8977129225d40e5948d27ad0a06466851d005e12441e983d525b22674413853d12ee1d0c4ba93f10e46544441693d705f216c4098804f05420a040ac88151069267627489ee93334b044c4c8e910fa46dc4e0496b8b264fea4aec8271379045608a89da92b31f341e883d50e3e314c37f899e822b04544e0951912f123ce27489aa8e870f441ea86fd0dfe512a21dc65d11e5045621d86c70972540c4ae8115132e1d0c3bad28913811d0e3e388df11d2246443e874304b254cc4e04743aa0625ac3a287430ee904560138021004a006c4b2814b0f8e096496088e111d2249443e811512b2074c4ec84e91382575c9e8967c92b326241e883d3042208c422684e913b24f44b3c41158f8e096496088e910fa238c0c988df12322384492814b042a02fc4c49503022a08444cc8231138227ec4ac967125ea0e544d2934f1375266612c8215017e2624aaa87c707a20f5410882311382575ca6b871f072a1bec27389b912a64d3c97a89a0822b1f1c12c92c111c6064c46e814b042a02fc4c485510386074c4db894f07622674b008114887712e421d817113323dfca81895c93331d0c199950319f6266429083391edd33ee10a950307a60f544ae8f991f263d9417686b122c63cfa4aec52113a11d0e1cf89c0887713043e383d107a60f54b398f791eee33ec7be8f7f0a5e25f44ae93b30a2609640e1823704721eb43a187af09ce114c4bf843b12f559ceb3989871ea559ce1e983d5104e59cc4bb83a11381346e3298d1aacfb0e544dc567b8d62458ab3cc95308ae2782b3bc0fd08a51a363e9868caceb2794abd89a2933b03bc076899c8acb11543298564ace70e544e056718e8a1f243ba566f875e2702b36c23d0f7d59ae385835cacd30da49315163826a20fe1bb8317107e4842452c435244222948b146af83a60e1a051c0a30d5d152e413854aaccf024497c5665855a0a6a680c31906ba0d6c3d68d00acc716d470656618b32247ab2cc6550ca626764ce957b1395595e19d821493eb1eb43c449b18ba21a5a444c25d0faa595c2b388e3032622224cfc9b11c2227d2444d65704ba0f441e785fb082601bc4448a032cb24cc490b899eacb3485c4f4565788ae280c4e549558a3a14bc2908954acab0f441e995be94070f441e9952684530e64114498792fa280c4c35653812a104a405c7cb01de116432985d7101559463da830aac97078c2a4464b8c96480ab15c3d107aa05f40bf89ad1c2227c22afc7cd0abd2816296851f12ab2534a818954940358ac50087d1140958ae3e587cd13fd395e07191449407395c501544b92ea38444bf4e578a4627f2729ce571caa13ec72949f78f96175c8c2498387a60f54a25498180ea393a4bec97d0a5214bc4fb497d930614844c0453192fa14c429789ea92fb25f42958982ab2705c4264411984ba04640c988e32c5155ee33883d107a6041c2295555846e08bc108553f8bee104aa93c6650895540e0ea93b28f23041c3c854fd84c205a4108546b8b361e5a2efc5790b06)) (q (ReplayFast.packedGroup 6 0x15b4a654153806e054a1eac45b14590f4e38385ce87a308c411c8210879f19943ed873f0d390f167368ea10d623aea1a1c60900625032127c8cf250d060678190e303e63dea089c25304a2093c52240c18a3614543a7854c80431f4c976401b93820f1406084f106860604037801b13a609640cc8021079e0f441ea80eb236e044c22a88832caa104c40d89df0cae1cd474d8d20878b03040c0806f079e0f4439f84128303270400d89d304b2008407591b70cde1154441834325a606021dec2572c5e3482089c021115e19bc28e811285fb166c1ef41cd80a633720c0c9e12caa254a012c25d08b64d52010c0c1004213c41b7802513d60f3c1ea90112032126c24c8f4506764082012c0c1004213d42788343030200941e989af13e627b44b7818513821f5445787930a56147c4c28a07260e27e20c0c9c1030203042fe83cf07a222bc28e841300de0734089ca0512a100864c68113004a0bf44e083430042161414d83d1078a454c94084ff086e26b44d1827f077910de12f91b71106206c431843713564c244b044378b1615fc2c4858526d625a4ac2895e878b03042fb83cf07a213fc9258412877b03041e883d513ca19ec428881b10c64f8c4f884ef0e12139c4b6817704ae068a17ec025135e044c1a184ff13e625bc4ff818527a6206c44188db1381044e03783c513a900960608369004903ae3ea82fc804b275401284ff01821c2c3ed80eb022631f42fb83330e81044e11f824301821f6c38583b90afe16242c281130f7e17dc3a086970ef2192419982ef25c255d2089d24b0cce4a2c7d383d1202616ec74283cf2022030438c85f7203a0a8470640eb8182009470b85f725161a640758b672add00964e084ff004a11a4089818183020302089c0c10e16129c0898957018222bc28e8955140a256c37489508227030438593410bf20f3c1e8841304b6030403784f1140607344b6843713462794b1581a31032207440d91d30326220ca37811305c20ef20e6ca0304b61f5444481cd115e14ac4ef4469938213fc1e883d51c2225bc4f9825702fe14c41e783d108d2104a298c06f0346206c4ff8883236d0096012826f1335009627f80250a62152c04a85308a9700848e84531879e404406085f9053e030438c83d11d0a4074b319012804b03043859341094e00942c482d906660d7c11b83871a2e2642234c5fd0181009e3818468803703040138021004a006c27a896489ff13d406044a78fb617e43a043c581820f3c1e8953e868713ac06042818fae362a10ec5fd05790736077845725aa55f20c0c5f9043903ae385836081831aac4bc80eb139a060414093c3062603044e989d9039a060414087512aca269a0e6c2590f9a1bfc0be8342830307344db40c1839a27640758027004200941e283cf00360f4c1ea89b7139a252c4e9858f12ca209c27f84ed139e14c437e854b129e09742b188e11192230c2a884d512f215140708181030644347908035018603043f387df0ffe223487483dd17b2166c253454b8042006c013802512ca13b44e780eb13a6163c27f854b0aa223843ba4551839a26dc0e9828113b21bf4075858f139a23242349513134d152e010801b004e00944b280930216276427689cf0dfa14c407589d30b1e13fc3e683d507a607344db8827079e0f444bc8545022a44848868eb911c2014c4a089250b36165438e453181d614c44e6428193a603ac1e883d50a963844140894506ce13da140c9d911e60a042a8852b0abe23844929552928b0f441ea8e11039a276407586fb0dfa26e418c932709ed152e4ec82810aa223cc295855f11c224942a589a691e723cc4ec82810aa20f541e981cd137a209c4fe851f0abe2384492895891e727644b985508b1f07341e983d5136e209c4e8454b8dfe554a298c94d2281119e36686c9259d0a0607589cd0502152c4ec89730502162c2bf80eb0df214c41ea8467225514c60e680eb07a60f544c3853112b9119e4a4858b0afe03ac37c849311e50a064e9894513b625d4a8189470b1615fc07586f913b20f441e983d50a56448c89584350502280cadf858f2b12116c4a742818502119c4f14945929a2512140c9e913ca0a044f0897709da259a4a4c1cd07a60f544a489d912e6162c2bf80eb0df20f3c1e883d307aa43fc88989d108ce272c2c789ce8a97073407583d307aa152c4db49478b1615fc07586f913b20f3c1e9894712e6441a4a3c1cd07a60f544a4858b0afe03ac37c83d312ea0f5489384930a86251a4bbc6ff275525d64ec89738d9e276a4a6c1cd07a60f544a4c827136d251e1e783d307aa4404892849922511c7e37f871e928b03ac2a148f3879e0f548359061093240f2433c7ad0f1520d6048869a8e874e6496b9288839b03ac4ec81cd139a274c4e0874704be219a0e6c9db039a0f5469b89790d5727642a889d30f9a26247344553a4b658622a8c0eb139911ae12b9514839b27440e689d3138203ac27f87490aa61f641d889d907a20f544e68945139e38444d386ff08d62e3431e8391132d13fe28f89cc88d71f3494488e111ba249447780cf0c9a26c2234c4672a4108761e783d12ca5073650083b113b203ac1e883d5043a27344e989d52cb227444a789450aa2147c3a49203039a273a10ed6551396155c50083b113b203ac1e883d5139a274c4ea965913a2) (q (ReplayFast.packedGroup 6 0x52146bc41ed949e35e43d887a9046a08f42ac81ec887f091ca5e8d7f066e293c6bc854f0ab21574310945b16ce354c64c8ccd19e60f1c2ca8da3092212e42548ca7193a24b44468897113222e440b8cb1191a37346ee8dd3013e1a9c099879723161dcc5fa948910de1f7c3e18745049a07949dd819b0dfa15d41348937126223bc20f8d25087e08aa658c1f1198e0562653cca7198a32dc9a8920b1961368e19b8b67149e518c6bc4d5380965072679c235047a08346bf8c99199a371c0f88a4f1af21564a318549097212a43af8dfd12d637b2123c40d06560ce42d0833719e6010c5b391e323be1ea43d88789149e35e43dd8247048608d411e87b70ab215748ee85490a86187c92e84a90d8a05246d14d0382620f6a679c235066e08f4106873f06560ce42d08da5033233ca66ccdc71a0633646fc91611bd933ce6798d671b12354c6e7c59b253536965278d790f761ec412187a90f6e1564922837309520d8c36285c324c6163434d86330a91368e502858c9b3f293cb078d78996316546584d8d85ca503a656d4791b192f4e44c88b917a53266656803700623262656cd03005e32b26ccc5c32cc9362e01b8e149ae704cc1edc03702b2482c1ed4d398e7e506a69ac10f0f3d34ce2ad85591b46517c7184d318db215c48fe4c7b89e213cc1b94c6798f6319a685c6a10d4e1aa491f8d9e990311646334c55986e115c52b4a4f8a3a1ec43d48c550f161bd45278c8098ab147411a823d1a1651d462a4d1baba62bda527c51d046a08f4a5d82108a43295c2908a4e9a1b30242908c1098ab1564292cc3b189e316c2928c3c987730ec295851f18a930ee6218521187529865308aa49a171564294cb0b18b6313c2948b0c9617148c58985211615148e291852f18a932062ac8c8119ff33fc296961a99ff2c2c28f8b0699f7161c2be8644998f04cc6ba4cab8b4a191264ec05100a6349264bc0151a393206586949f187903be0779358952b1f649c14a73952a29c41ca8a728e071c0ca904c7b88ae116463d4c7d80724e2a63bd2b72a6e0a62376c6ed0dbe163260fc7d9183d31ae0ad85f92a96260a60fc63d135e1a6a60ac6a90b2e1db430486d9122a459442a8dac97ff0adc9044bf58266126c2394bd58b36127c3b587eb07c12e260be896c96f31f6c5ea406980d234ca595c0bb0c3a0b62591c39126012abe1309257041929b6082802894d3075429f94fc859f27c41678e330b19299606880d712ed063e06e80d5031d289622c8a248daf02bc36b4a0f8cfe40a2503c0b1008a038c71a85a50c2219242058644905f20bc1f74a058b861704036802894071d3c3c448db9646236c5724a01990257b45eb48db8f9e236c37f94e293ff02b4acd45c58f6a1e9c3a044b5896a48da043c15d010d15a62e29624804f15a4013401b803647fa4fec01b182927ee00d932093f3006c5ff49f380364aaa4f8c01b2bb5177e00d85de93df006c9da49ed80362caa4f5c01b1c1127a600d8caa8253006c09442278036089a4f2c01b14c91e6e00d879a8a6b006c29a49e38036307a0eec01b03b9278600d8c6a888f006c22349df8036587a2f1c01b0bc5276e00d936c93b3006c9a149d580364722111c01b0445274e00d963493a3006cb1c49cf8036456a4e6c01b2c41272e00d9332909f006c427470180361c024e0c01b2b7526f600d8b789377006c5c449b9803651ca4dbc01b28e126c600d95b8935f006caf949ad803634c24d5c01b2afd26a600d924e934f006c64e49a5803656424d1c01b1a71268600d8e06933f006c69a499d80364e7a4cdc01b27cd266600d93de932f006c9a24991803646ca4c6c01b2439262600d8bf48cb7006c32d498780364a5a4c2c01b2521260e00d92689287006c4a148f9803623e24bfc01b240d25f600d91f892f7006c8e749798036455a4bbc01b22a9063e00d818e8053006c014458d803616324bad1731be655b4b184973a32202f249fc17f267d24f63b5862c920724fc3b58801100a241c48186d90ae224f2493c65d124d15fe3ed857e92e3175c68549418b3225024b7c1310d52130a4b6c2571fb525a63d7869c847708ecb3647438f921d0a4a6c2531299259e12d83c28b0b1f242c2468d8caa1a32452c599114919be12f866e92cb02bcade49618d7e331a4afc6671bc125762cd8da492b7097c507495984b65452242c18d18ed07660ec8484884f19a42134001800234324abc0011ae525560008de892a7006c9464951876653aa4a7c03312e125363e39388929712d4861494994d20faa3d0c5550f41251e3299506928b1adc64b49338e1e4622479c5c7254d236e3e780ce91874b7ca7b48898b32189a428c0fd22d120760bf93a2804b1f4401242ffa78e475417f48098002373a3f3c49109191dd60bf87c70dfa53fc9e9876f2ad11c763e385668d571bd43c74657a0060ddc7e9458f81de20222c5c25f08aa2bba2c4c25b1a3516161ca91488ad315a449941a180ea06822bfc5f72431021e00d826502ce4d149f380d1024101f600d82650afe01f4043865b26fd15fe00d8123254a03e432d40218bae00822afc25323e1086e00d821a8aa3006c98280d726d9152e3e680ce87ff006c1ff453194da316227fc5c305664902277c38b070e186ca62402184be11543298020894f550423893ea88d31ca439987be886f) (ReplayFast.packedGroup 6 0x54ba6e1c0c10a8936fe018888a9b6b1bac6d5c7d70f110b4e169824784ea091a6d2c29b13b625e41244da38b324b9448f4d9f846208426cdc7ad0f461d026c4c209040609226c1c4e9276d35fe6bf839f073a2c7a6bfcc1b07462bea6bcc4d9251d35d618f80289adf295452586cf14ad35ae2d195809acf16d46a24d6593a2140a6afc04501c53566157930c9a9300bc4784d458b2a514a0dcc1b903561e5a69fc4eb08011fde02885b70fed34d60d681bb049126264c4838c9a67156414e4d2f8f2e038a695c9db0491349609d80289a1f1dac3b890329a17016ca8f4cfd8fae1e1e4bd878699f30edc18f8797005128065008c1c99e741a48298eeb17a64192675c1dd0a2d3386048850299b308cc122812499a714d42894ccd8f4a1ed434d4cc780662054401945491db0f241e690448ff7180447640c98192227c3fd4cc58066513c06545118a2208ea455c609115532deae483c2996314d428c4bd3826607cc0198bd3101a0562656c1db194f075c0144ca18e764f2264ec27504de192264cc18d0291324613f8e1c991b266c0904c8b84624ce263fd4e7237646da63ed4590d8530d60af816b12a520ae13280fb04911dde1b395ee8cd3019c031824883cb08e48ed91470cd2114202bc59b006a1aa41e48131094a463c6e7888b111a224c126922d03ca2154483944d062e1b640be87470f861ddc8a58919113e015c4154bf58d4e2fd25aec0311a69293e4e3848a940f00f4702488b894a222c90582fc9387270c5038f9b093e3e22503c493092a3e424e1c9c31f3d27e63a8878a93cf2c2c45749cd820e49c24d6c0b7049126461b289ac80d310b421586190a2d015602a8068931701549c5497d80aa31f22b4c0550ad111a602a8468926301549ae48cd80aa4e32422c055284d206602a93dc8fe30154a1147bf80aa27e239cc0550e7106f602a81bc8f7701546b2450b80aa142a3dbc05518fd1ec602a958a8f5301544e6479780aa56923b2c0552c791ace02a86b28e8b015489b472d80aa1cb239dc0551a5d1c9e02a8de28d7b015435e469580aa4dea347c0551321050602a81408abb01549ad455b80aa4b1a10bc055042d156602a923c8a9f0154924450380aa25f2267c0550e4d11ce02a918c88cf01548d8443f80aa45c221ec0550f7d092602a82488833075429f9378848702c4503942c847b12fca584055a97a090c02a41c98ae21b6202ac43f006e35fc9d0889111fa08f420a948328ba526c0e484a500a9072621f85950392106421e82351c860ce46df443d99a60ce4675441996ba0ce46a242358cfe467202ac23d29365174a41843f006e35fc9d0889111fa08d402a841908ce10f40cc81bf1b9e32b46da4467847a51740e4843f006e35fc9d0888f0fca16543b285d910de19fc3548d32887b10fc2ca8a4f1af21c642eb9245095233846a4919d1c61106611e8415087e00dc6bf93a11126241c44b8817111a22e42ca805500de04cc353918b0ee63eb44c58bf5049a140c0bf868e847b35bc11e8055007a1eec3d481c90d2a10fc01b8d7f2742224447e888f0fca16543b28235053e0f1c2ae8d830cfe49f430386270bb20b7c13d85790b561cec6c48d6b08ce10d44f3423d887e00dc6bf93a1112e201411a829f00aa35bc5b395c3199a0b7c04f8bd91abd08d621f8037046a090c9d08d7e846b090c44787e5046a35ac0e48d7f19fa223444c8d8300aa00f40e485590aba516c6b78d59086a0ad45bb955b1a7d08d62048054839310fc5278d7903921c6427882351c464e5496894791c4e08f46874235846a1064713423583921c6421f86a710de52f20e4c43f00aa10446bf859508123804648806f149e35e42ad854f291e343c01b8235033213dc24884b909520f7c7138e23111a225c44986a702661f8445c8817120e11cc3b981591f5a133c0e4824d0346206446687f10a06015c21e88e68567017c159930a8bbb30d452a845718b115d62dd88ea8487104402a423d9a1621ba11aca4f1af2262c711939528f2389c6e78d9a83db1ac418b41c5867e0dca096c57d0bfd015602a812d149e12a46bc405580aa36d45278d790ab2106402a8dc3025a124435384b71b56166c25d8c9905fa224c48386d90ebe1e5c67c412d80aa090c2ad8235038a04b40e084f6825b07145278d790ab204b492241c5838a0cc43d48055149e35e496887b708321ec43628741008e15642fe85e523da27942a141c588321edc02a87a90e82293c6bc87b10bfa08f43c48b6728c504b60b4854480ab07b414f82b7297a0aa402a843f1afe165401b83c704d21d945278d790a9e32846458c9d0aea362425282fd08da223444b8893111e456445c88170ff2241c3f28d2b1c7601ec2ee85db0caa03b437f8199033a066c38c871b025a49143ef8159095207146ba92771f5a1d143b94575949e35e49ca84b90e6e35d492281330936211221fcd9f1acd091e671858c83db0ce41238575087e0cdc5278d7903da12dc2548cd91bf9091e2ba843f048e52f46bf8337149e35e43d887a924a60ce464c8df91b8e1e246fe85910eda293c6bc85590a92150c0f184a927f637b22bac247297a10fc19c87a90f621e2411e8a4f1af212a46638d7f0b2a52f401b87a90f620ce43c4823d09220f7c44b8817149e35e42ac85748f2f04cc44b88170aeb592c0ac423d949e)))) (q (q (ReplayFast.packedGroup 6 0xd8c18d899a96e3456c99c928102464e1c34c8969234244dc131838d15931a6431082ff172e4b945c78ac916e24cfe1cd894ca26f4ce40918e9b2ae24e1c98a81270f2e03e489b832b13620cdc0a4869902464e1c0218e4101ce344cac1841309b2100289bc12701f24c5434c812306e61f6c89b869ca673025499053338a0a1512990c2ff25a62cc298fc5c325e92b9e13e824104ca4e1c57352f584ca554498752ed8d6e05225b6cc4f08252dae33389c892472db44918b6a993319a414c4b878bda16325bec4a909763262542c0d101ae00a23bac8530ee929be96c86988eeb551c5be8a6f150a2e3c3ba8b86a5cb2e74a8c8acaa5b32d9c09152d787761ce2797cf2f0d314b4e14f92d325ab17b4abb52d3853e4acc34c52d187362dc2967c83108252dfe1c98b7ea58f1d4422e4b6f96de067a5d3c7071c0110ee0e3843a95a305840b68028951b1f3c3e48ba694df29bc8db8883103622bc3ea8cb915a24f4a537ca8d074229ba568c17f03ea2b42642c03519094ad60b5815f0051274e38a84f6838307045328c268e0f274c38382808ddb198433186ed0b892776120855885ff0b7c4ee82ff2567169cabb47f78b261fda955cea505423eea953c40d20454a6e7e690291f524094305902697a7125c5e95299846e02f44bc45518aa20842574c391073a2ba294bc5a30df12f5e1dc8979005209240a1836283b300a4a1681d89713077445b4a93804650b24b6cb89152625b45eb4fab9e5a3eac4378fb4a5231f6c71c801b0b461d02946cc3d115e3012945cc05260230f2893c319224d313e27993908a4f33fc6278c3d0a4e2c32544c7cf15114a1e20985692b4149f600e84008e231acc37c43fb8e220fea93bc5190a3612a4918496d82fe25b2937c17f29e93f1e3338fc6938327040148141134549a69d28b46a1e7310c6028b072a3230f27c0cee32072417c7a79003121e4162755c31b1931398e7e590171f4e4054305901285ff0bfc34c4dbf9cc63aac1508dbe9d574354879907b292a3e02731ceab1d4a398ca4a8e94a4a700bc3fb496392c60d82668c31906c52fa64bc897706e51fde15087f69283014c4a04b038af2160c37c4431817207742184af5a5ca4802230c43508c259745bb4ae790564ada17fc3bf05be27748e440f581ea197417f460b8c1602a421a8cd129590e665f48af515ce0e64581524f85c63b6a02bc90f00ad492e5aa9301168d492638a819506c20cac707524595022d545ac8c7f168d48fe8178e8705423ea291ed5ef22d5488e7e5901f05c6403a432cedd203e0b9c807486190c221949114d81802a4c2a4d5c265135649ba57ac391073e2bd24eed3170b4e02549c389dd05be17ec8ad86491c82184c4c48c9f85be327c5ee839918212fa61ce83a3072e2fa269ecd3d05c636028a9cee905c23f624eec10b0cea17ec04a931713ba100c743902f053e408c01885950fee403c1548fa893bb4e1c09189692052454c812841328764e446a984ab204e40b428c89dd205548b6319863912f6450241ac7d9106948763ec8639088d48662ca85912081482e4cd945085cb3f2c80f82e51db9481e61e893b180947fe09881332009463682f9003231a415a8fccf9f06bd47c67cf9326a3d3167432451db894a5222861c6b32185475e30f858ca3ab584c2a451cf80fe4c7a8e4c5a123bd46ee3e58722a36702c422951b1835245aa4d5c16b13554406466864493ff01044ff4467876e10f42339100a33b0594014518da95e475c9fe51898f5a46227b5cf6b21763be485c8bd32179462630f8f9ea30f505c26451718fb21a5a8b5c79701cd3dee00e8f7aa2c71d94918513789e24e4489b411f8466091408f515b8fb2024434e49698f4625a28abd1df0af255d28aac7450579452e3348294a29312aca584df19be208c4a9d85810e8930d61188c3522d545067cf843c9b4b035c6d25137882613acae3512b8e160da414045cb877610f41878f9f0b960a6a894c66707761f6c4e8843ca24f0d9c99351258ab20a6a891c43d0ab23e7c14d51218942270a88bc9c3094a4462886c1490051441e30791018eaa163287fcd690e221632874ca171486297ca8c8a6287f70fec2e750d988ae300a505c2591415430e3b284c8a0cb13a4461841294b3296422a8a5e8847071c211505380865322791c49b094a3c8a822c7651dab05049184ed19d963b5424c8ed09fb74f14a404fbf9f7e128425190b49f7f42cc25290c89edf127c7b74fb78b4e50ca7cfc7130e1e16327cdc53503ba146230cc61908793e662bd8c8e9f27129425191169f23132427b4f899c6e0c2a7bec6130b193dee01181969ef305244a94ad3847208fc4a98ad323d13dde397873d08793d9671f857b23bd3cbe2d38b9f0c913c862d386489e0725ec6da4eb98122559a74dc233048a049a738c261041939b63d587bd0d2d390e94c81589c7719243a5858c9c6b27443a04e31835206cc1244dbf9ce23eec7db8f2f1b7e3efa713c4e10825388e9c38d129c3b1c5c3f84e15a60a52da704c4131c0f136427b4247871a1d641234e019b6a1eb41404dfd815e13bc16a4df9817250b26f6d26d22da32726f4c3c9079643626f1c7d9109e1e22360c5c50d8137862d394a29bbb1f644dd86969ba713c4a584dcd9aca190a1aac27d04821af41aa88cd0b19371e2a4854d0a6a) (ReplayFast.packedGroup 6 0x2f5a157c14501ea1c2c3ed82b3157e1a74ab78fc706c5088634c81fb8bee03d60a280f50316068c15782b3157e01f400f81fb0c6a18ec1788f9f25e60d8c418930b01262db20fdc0f5028a062c1598abf0d32333499383630b8606fc57340f5957e0abc5b3814503460abc06c80d312f20acc66683630d32178455f83bf270e0b041108299229e10ec60f827d0716036c05f8339066e279c20682c10716174440481fb09d203d41a383b483f7214c2ac81fa8443068c15782ed25e507ee2a68b290442309461187c303f50d1e62c8347188d0ed66128c230f860ed21a3d4e1154d07ee5f18c2518462bf460c8747038e053c36781fa81eb156427480f5171a108a07ac51d279a0d1c232852f278e220c46480f52a3231349f08c6081eb03d4582452f982214bc57b45598bf229ec211c4232a8a1f1c614443b92f20d7a1dfc2af157e2d9cafa42af82460abc0d183bf0c7618d40a282b3037e47c21dfc2af028a0efc15993ed037e4c9a157c3bf056605141dc81a30d324644ab78e392c7625a4177835f06c60ffc9798d590ab21f041c5862100de0abc274843b12da157a564c029133625ca21dd54715c90abe59c85f9115e0aba1dac853153a30745d78c2317c6304c57e8c250dfa05fc1da843a929b125c890911285670acc0d180db028a0cac60f83191401108e5c68af708462f7207ac0f515b10d1e2068f9085670cac1a38145034655bc0918ccd0d320d84159805f25e60b240448998868f2b240d1814506320d1c1ff900f034618f44f3455f8abe304457b894d17b9157e5c6855f27992b966238c0b2a722a9a2afd3c7266a221c0bf88e5189a312c2af8b08868f05140d183b9068e1a4434986bd16e10d1e0a283470692068c31d86351f3e339c38089830b9e10240914abfa6322b2498b4a8998162c345f88a8918b1262628d84b5196107668cb8628828b068c60f81a3157e076417680db028a17842089387201e26244f34adf8286092255fcabf02452b1e09a80c8957f10440ecc69903b22afc56381a305e225a463b4ac783461a64178896907120e340a1807f0cb52afe0ec8abf0d312b163ed8740957f068c177896923220e324ecc9d929b107660ec81451403403c4f3d54712db573c4f348db92da236a0a2c145183e068a4b6cb3d07420e4c5a248db958e56d455f4145989e4c5c66d81a312da05145978d390e7e0dcc17692f3065606bc2e880db09e613b49c3807d0d5a551c60588db04a2280462d8bcf16aa2edc62c86fd0f92324246dcae5158a2b7c13f88da99b7313c34c4c77a70e0e32627c1a305e625b25b8c5e10e012cee18f838696732a9c1108c0a966f0c841c44b2f837e0aec684496daa7a4c644b6422198b62c341108c3c965b088462d496d86e61cfc3ed869d0cc6048c03781a30d3213c4207919109d61cdc0a281d90e0215346719547066e302c4b68b29abfe2ac221dc7470875280e3c78a030a89270629a86c4828b05144e0931695930bcc0d149c183460bcc4e04a7394e62ab2546c98323ad29ee2fc8b8c938327040914a6f84b22a6a4e0c095028b068c60f8144906b088c22e4145906a05140d1953d012617849c380db09e615342fc82ed131240b44e089e797ba2bdc1cd8c10938317e44574935a232445c93c89c2906b29bc0df8145828a0dca366d5250a911b060a088188bf322f4295852d162505162fb8a6f00de051427881d9055f304454d8af7180a1f1c9b341d987fe068a0a2c5f70e6e29bc2fb84f109d6068c34c863b00de01fc04481d9045a098c00d87d5028a2e3467195ce828b4f3445e9367028907663ed869d034618ec15786650f7a25a41ff844713ce24d40ec42af8f7a08fc7bd89c083470abc0d182650126177e98791cf2ae203dc4d541a3834617ec96a81a289ff18e43ec898512f635a20d1d15b03450bfe2fc87070fb239b49f685df0d82085c4f941a383464a0496982ff09fe0a1459844ff83461b3494084ff03464b4c17f85fb299e2ca2366cf2f0347313c3668e39034609f412082af106a0254146828b2ae2048c8cd831b06322a1456448358d32068c41a81231c8231da41ac6990346390498646cd83461a6413e82410d9a0254ab88123270e3904650829c8d9b390414b41a3855e558c41a92d305fe2cbc53d8b3b16722a3417f82af25a62cbc12b8e390cea042c7d383c3203a220c40d89250d9a0d840d18b2c8d9b05dc9b795708347095c0be871f0346067c3669252906b17dc15786990e8b531c948440b8fb61bb434e42b1a1fe10f2157cb3704fa090441a826516e2102c15782b106d64a949c3869912d203ec699939d0e89102e59b8835263e2cdc41a869925ea102c7204b7184fa090402f93870cd120d659b82a916e2456c41a8d0896e32cdc1548b3716e209f412092d305fe0dcc5948263239e336c07d94cf01121efa66dcb3726164adc720869896e31f6c1b4836f1c2e336a59bcb3716e2102c627c5fb2641102e0498e9b04ca473ca9e840b0fb21a644b48c4f250d102e70d938f262a102c9754b37a26e2dc496982ff06ce0db45968b3b25a60bfc59c8b2f16e22cdc12f8fa109e62cd289bc4f516e120d61dc80910fb21784916883496e30bfc969913716e217ec6844b71a2b62dc289bc36516612dc65b8913725a60bfc1b28b28a26f4ce45b88263024655c471c812701ae)) (q (ReplayFast.packedGroup 6 0xa45da8b7d049e35a2181c40900de13a4924830307d62ed46838ad71a3a053c6b445598eea0cdc19c832b1e5e104475c840914f615648e887b500b6277e2288c4c8eeb02244ef84110812281c19b832b1e5e3ae41b9803d04f615e46ac92490af60cac19b8a7b00de28948c8956f296e340c1b182d71c6621843ba9031141e296a512c03d04f615ec53d83bf0ab2026416c87b500b621842288a2493bf0dcc1dc808914f6104420493c5007a281c19b832b1e5e277c75c810b00fe03ec3df8a8b15761474541913d0cfe3bac8208b291ead2a2e53d8861176a14c4ad791731ad2175c1ce9027185e4092541cb8b115e2e8a52dcb8b174a2a2c9378ba0944b289452d49df989e0efc04c89df0f6a53a2096c583025929f61ca8b4292e729f41ca8a82915340847a284a52021182e5a08b49072a2d8a044c60b01121bac53d88a919b20a8e3948733119a5772044c8a919b2022403f84090822182c27895c3054629ec6cd85c50b4e0bbc1ff897307a62f442c387051aca2b241988a9895930cf41919415159125ce151860b0822570c17788a90b4e022403f8a7b061a1c2c895941512e522a6204840f0822182c27584f12b860a8c53d8c4f17ca168c36f923105de495419d88a907a6269c6408cc1a0223d1424d90189903405c808900f1e8a406464081f51ae522a636f88a91cc52f9620484110c160a8c2e28be5198249541e94be588220a8c30584092b8629ec2be870505022f92660c4092b860a8c53d89f10b4e2f961779255282a398a4b9c30d12e626625e8c2ef0b1a18447314b4d987a292c22d8c3e927f1e3449f42a386720a8c30595c30e3229ec19b832b05de13c4275840f08122dc466c919107fe3cbc1c38a37122257fcad589611eee0244578954717ca22bc22a95bf16992dc681190331e8e52547ff4a37a51a233c58342a388220efc30583692b8629ec0378a370dd618dc31f87d7081e102492a803d23a20cdc19582ef2562016c7978eb90546342c22887af134e524c4394b1f95da2c7c1ca8afa946f29ec5b8860b2b8629ec8e8833900c2103c6ad42a3ab5e0a8c3ea868318ad0a8e5da95af12b60f0c4418837054628dc5d8827f17a247645e74a37946e294c5248a35198229426adc32b066e169c3108d5b0e5e1cf47c04c8183d2297c22d8c8094bf290c4578a5e9f031904afd860f22da233411d89e71ecb08cc106472d8e5a4962797cdf120512ca60f88b289d7340bc7748f5503e239b681f900920de222c7aa4e69934e1142599c98d061d28c677080331e91289651885d7144a2cca70bcb571442116c5aa4d5b92ae015e76f8d5b204a3d1c8198fff00ae408a6f8cee31e9e07c456a4c4da78238ac62685d71866115c62b460b9be2570c16f803d2ab6182c0858edd1f96103c2089011203a1654a594df1ab8600f4aad832b0c160dcc19b83390b4e29ec6f883b9081e10248c883ff070e385c048863707d63e7c3f8824f1f02386e5878b0508aa2c3270bc641282a279c2c0930d253537c65cf92f9012219026f0d3bd133936f688e84a3222936365878c0d18ae546462f4d69ab3a2c3a681c319071633463d68cd095af14c4ad78d07184232e23a3c5a30efe4402305c60b0812103c20883bf007a556c92a8099009a398c80e90111f4e3b74809942d0b2a48842db84332345182e204840f082229ec01e955b0b4e0ce419b832b0e8e495404c861122da342c94d860b1896078c10a851d1a062b5681c900320be222c7a74abb842a093c56a8ad70bae2aea6a5c48b122134766208b510bae30fa684ce0f09ed340e9e08abf176a22bc2eb8c5699b71534aff4c918af2597a186d3f500be4fcc07d830c990b0a442c6460ba0923ec4305905a98ef161c6a5460b9fb2182c8284c4f8032491a626ca530bae2952625d2332b8a175cae04c25906217344614c2397322cc42eb8b9a927f301461e8c39127e2a8260ec1f11a0530662c9896e98270c641c442358b2208d24b9c0f712e5028e1e480a28f5309843d44be3860237c25ebc0f51d71222e01b888a8e3f1f3c38f49eb8af627aa5e2c4a52c4d2cde01a8d8c936f1c544db47558eaa2cda5d7c2ed20a5094e12991f697130bb47b24b7185de3782415c3bb10551dde0c5877696db1f347344b4588b24bba047c505096215ec21780230afa1232042c08f010a00a24eec27d13b91e7e018879e967b0ecc6de46ad83ae1ab22c5c6530b152cbe3e592e296531654642472d8c1a1cb2419c2a110652bf6256941895cf113c4184abf948243646054a7babea108cae149fd98b6302c1ca8bf08abf0824101897c8847108c17995f48847157c211873701ea102420783bf0fb617dc34e86652bea56a47e3863b0c6a25a4894801b0d421c6431e82ef066e0da459b929b1f56279c10a851d12da22bc5e78b5504fe2eda4b6cbad178a2d1a3a3c3731f3e15622afc0f50846104471c855986e60efc01e925517d2258a211d5f50c6a03d41df840905de49548e8914f085a398a1dfc01724d50ed60848248868f00e468e8098856730f4157cc2b08ae292a110c61d171227f20fdcedd202e4044809901f114a40520d1c3672621051635c92ec81eb051407a870b05662afc0fd82211c2e068c091957106c613c441895f8834703d43ed81fb0d3a051438582b3157e068ca748089055e3f1c069811d0236) (q (ReplayFast.packedGroup 6 0xedc69e8911159d0d1e0738f7b22d5026602680610112046c08e807f0072034404c8a07150a0d1c3a0813f13bd0d1e04c81e3065613c4a23830d0a3a0504488928c813305840144061868e108c02684f1011200e404c805b00c2313c2af8175113a1ef422886db1ae1157e026855f068e13ac278840f0846313c49f8ca319822d3480b493f811200e404c805b00c2171422889c28abf01341a384f1081e022401c8099284a1cdc211808903c60cac56a830d0abe57fc5a6430d9ac633c46c2888b1aa1017e02680890072017c04c811b023a348c32d840f09e213ac204893f0f6e0c3249fc0890072017c04c811d02364fd432d80db00de1cdc49f830d85da0c3249fc141087e03d41a68c890a8a252449a893e9a470134044803900be026408d811d01ea4fd4037840f09e213ac2048d231bd64fcc92093c51aca160c76a8cc1127d37ae69180890072017c04c811b023a4fd438587b7005202bc3cb8353140e455c2e292f89a470da493f404d881e0132685c7b5231132ee21994968f7f32ec27b404d809a01fc3df8d0b1a46022408d811d1aaa10fc32d4d23809a01fc3df8d0b1a45359608d811d07761a3c6b24d238112047408d8d550d1e407407a8c2316ce488a685c3370f7d2b7e01b92ac827f04fc56f47bf8112013408d811d00fe1efc16f8d231aaa196c0a08f45203a404480b8cc1006e16541ef889116ce0bb447e901f1a163f2a691c04d01121efc06980db05be046c08e807f01ea00e4037837307722fa432d82491912050418d81d71c1e3ae41768deb1a46312c80490511fb259ec8314eb996ce02226f5d1dd081225223dfc04d00fe022407a87bf1bd62d9c044803901ce02bc80e922318451d1e3a386469cdb19fc80f4deb809a01fc3df8089023a03d46f54e0f881238426f5c3730772022401c806f01ce45ac05680af069206541c38b671a4655ac625906d05c63f62691d029227a31746068aa924de31223dfc0890236047401c80d10f7e355401489db049204fc4efca0706791efe1b983b90f7d0fee1fd897a809b013404480390132348c6aa89de9a470134044803901320dcc1dc89dfa84a227601c81ff040a262a026c04d01120d1c16f90171e8a40748088595006e2d9c176901f1f960f7433f889c93871b6c80b494da49213da026c089009a00e404c806104ce078c02e805f06e6016c1a384230672258c19587b515aa277c73648e79e8e408c819888b1ffd013602688e7011200e404c805f00c23e9c7a2901d2026404401b859507ba22343f094432359239e04480390132016c02e83730772092402684f700be01847078e110d860754a124347868e0222026c4e9129a124404480390132016c02f805d00c2013480b8fa71aaa3d1480e9013202209249578595111a22443f088fd11ce52b421990152876407c33f89c305be0bb46918fca93870efc01c80df140e09ec2be8c4f0abe37aa4a6c0890072026402e837300be339c2749425011200e404c805b00ba0ee41248c4f0abe07542478339099124d649a89c3094625323a0c7b90f561d026f5c1d5276d190e2d188cd0ef2190a214c619085136f67a484931ea135ce70f85871bd5359618694d09ab718642174b37966e3f2a6acc7d70e8130767c68c1d1b79186630a861898672c6c50b845b16311b6e61986da9a5b34b4aff4325864a0d8a481c4a3120534b62828910891314142444a31946200dc01a8ec69a1719fc6914c33a3b2294c22b8c329a07098c9514cd9889a112c9e28231047e582a663d43312853216641925899032834554845b154d31361dc870b11990ffe1ff8b2a985f18fc71a4c1d9f1a34b4250912e97cb1f5c71a4bd18fae1e2a5d2c3b922812e8e8718f1f03e23e5a5d0d2db14b52e2e2249408965350f49e24af58c6e3e7c5644ad7a4c25132564c0910fe10c0e29f821485970b2c64242358e1626620fdc7132619022618180890822103c2048ac90216407c76e9011202e40740fd8035240219fc4488af511fa08d2564c303011210242078411203e3b748089017203a07ec8098035240216d401e888d112202643f088fd009a0fbc11ac235086645cc7e548d58ee207dc46a4a7ba03e28de80b85598cfe40721ffd3c522e50c0e1818089146e09e419c833714f61564248803f2bfe0ffc4884abb8122173c78143ff89d625841ff8db50a991566181873f066e0ce451b808906560b7c2ac4a999dd23d548379009207e07c43b68bc48ab31c64207855894f70c0c39f83370672022451b832b05be1c6453d8c4f23a213c4275840f0812016c79785592b5657fc48884890a0a113455f88af0db72944618845918ad15665b88eb90ab2486436d4a8b9e9e128c82f4a37881e28da541c771127528de1818089007a281c19b832b04f63cbc27884eb15064644a5b8a372bfe24442a689611b692a0e2be8a7b189e48c44888b4c87ab2e641ea8b9694b750242248bcc944b2e6c5438b8118fe2e5a181c40f06051dd63da87af0d8a269a36dc77512361b6c9fc876d20151dd644a83d91dc23d240f88cc68ab33bb47ac900d183a410a181c775066e0ce4195837308223ae479783030ab1283e8198f47119f1294811430387fe01fc2048089007a0bd453d830309ee0ffc8c88a0f119e0facadf87af0441233e5da85312b5e35a42eb88cf115e315a507c2c9278a) (ReplayFast.packedGroup 6 0x2d845118b492c922b0a8fbc95322b902d605a942c864b250c184823f064a254a485c90b2375114e41882951392018c22951d9915e475eaf58a40a24f166c893482181d62bfc49f882094db2b1c1b14101820229b2221c44328b5474689095c5115e116c52051b388a2040465751ada4c64b3a02fcac1142a2c245878a7500be2c423ddc13f0f75468e5288c57154e311c4fb8c58963b2c7456048678f4a219a8ced3e506e52826504868a9527121c9188a932a1d466e4ee89f0a32315349ea9189836e39c2531c2fd0b364d1a3aec2070402092235fc77d0d7e1d72521ca4314c60e8450b4af5877218fc57a5185a69a5054768515b8e4e4b0a8abc0eb15ed45064bd878a8a3f302c28f8c08a26f25e41b14f7789b23dda893c09d16b90fee3d783fa96d31d9491b4b4b988630141ca8bec94fb2da453e8b4a9eff51643618389070e1afca804dc99b923dfa88cc1d50a293426684837297f71d541c3898d17f5332e6658c3c9afb00546be4ccb987e30ce602866f14952136619884c98fb00d4a144b1d9ad22b6450a8b0f19962c32370c6e10ef215a44f847b98f5a1ed43dc82b0916f184445b4b1b86ce0132571cc7d282d213658e8b1b15c62b7450b884d15851f1e6018a411536304403a87c6851f0a3c88c4bb78632449c3d68388924f302c5db8a51124e30c2890cc0b26262c32609c759182544660c587a92475445e13e82410412080c3348f22a22b265c91d5113840a34ba791c209040624c278bd0530c553b4629a851a9d733ae45574d299da23c8c6948f1695d32ba4acb8af694270974509510194a2030c5864fbf8bf250dc62d4f6f9f7e3dba3c4c97b0f1126ee3ec89bb0d3543fe76f9029021e3a1a865cd4525353efe0b48eb89ee73e7c9884f6f82d22aba75cc0dd01aa38de4bb923a935b14b445740b3816626b2643cc3b1879289e26f8c86943f109c93e484589b6211250eca27143e0e5450e4ba1a06640c43b5902c958f08fc13b9298947b02ac8d9488991120f8246ac10f1e9d076e51e8a44805b076c46a95590cea40447428fa7203a3b7401690ee91ab076c15e8ba083b7235434886930bc2076c71b8eb905be2b1c3804eb99c6e17840ed80f51d723b747e582e1201d38de2fd8ba196ce23520edc8d50d26167434886130b1a0bbc0ed455d81762e820edce370aba08e40ed917f1095235634c8f6f1aee432c16f80f50cea403c5208a51203e3b7446a88ae9edf432c16f8675080e43fa7b4cfbf1ed23dbc7b950ffa0223a147d3901f202e404c2cc8031104a48042dd888d11221f8447e83ef295a18ac21994392029432e86580f51aee219451650cb8bf64722831d0111f4e44c480e4d118c123442829d19707b941465aa8b5b15824cfc59f5049847e4a627e3c0b504911af635e86b306793e8619d878e9f2312ec2a64f8d89ee08bcaf24b91972e2e4422b8a2c9c4f389c27b4d45993e52e221bc3dd086e3512233c4670f5a31ca444d19711113e2e2cc94cb24012b1e8088d551d0a3e9c80b8edd1f960f1c3b286bd0062014490a9019158e3ff26bad2431aea0e22378c6e10de2163253fc79701c125ce4b98a7e9f032c1c602839317d93dde3b2848698df1acc6374f518cce37820ecc59903b20f7a78fca2116aa2d647158b5304ba207a21fc109087d3bae02395b283c3007c0f04eb9a02e48545164e6d960e030c5254e0f841603926f7cbaf244537ae466871508010b0e16182529aff1144082930a9aef485480b4d658e4e16326a8c59929bd0c463388107062134f62e18dee9a4701d45284c87887a15a438b41e1803a07843344c759f3e0d72627d04120460b9c7704c298b56477a610c7810879306e2ca859921952fee11c831097cf04fc194480b80ea09544054ae795ce4a3a5f0c04704f505ce0b9919c97b7269c4284bc381f654ea5dfd4ed16ad2ec64d3844a95e712e42a64af187120e2c1688ca68cb7236c5788af30bae196a5d5d51507863084643465b8cb62f9c1cd8c2896e3577c653838696872fdc6088393162529ae5358b1f18360e6c5f0427f915e2d0c1ca8bdb16d209fc5df4b4396862f0c13f8baa95e7236c57885d715e52b6e7158b4701d62d523e3c7c729392aee15f808894d72c7c1d0839317f528f65358395147902264ad808888b3290422c8c02946b2ec451a49df88aa30b24a4c59d0bca373249fc6550ca62b6a44ec78d240d157e2af8f1103ea3b2a32dcaf31601157e0fb81f11f1505063ee88cc823b502422740ef944a301461e8b2317d9026611b8c7481130f0c457887f23a629445db80ef186101fe736901c809b1044026406183ba146a02fc7cb23090136207808900c2046c08e804d0072026406d805f09e2157c0308089013201fc026805f09e2036c08d811d16ce196c700854d21e633040a08d6319e21d062508d7680bf0cdc03080890132036c026805f09e2102439b872f16ce09e455d84238a9a0d1eaff90f281330224030811b023a013401c8099084613c41a3855f82ea355421f4347809a108c278809900c2022408d811d00be00e42758409140e09ec3a085c50afa38841f58ed5122209ec2bd94c5068e4734b35912b06324a6c6bf8ace88470264044804d084613c4aca4423809a0da404c80610112047438c803916ce281c13d832b0afa2dc427884eb01ce377c1a380af2462)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25ae0a38910860b0c14a9d48b7916e3f1c657480b8a82360a11dd01120324084a358edc82070504405810304c23dbc0b4803d01060bcc4f041039016040c0b68171294e08ec31f826f05de0cc402689f104de25ac09685830476202c1779369009a040c1988a47052e345caac8b3e948f160c387957492d7040c19882ef05e6202c11d875f02e2529c0f182df12d64c1c76e902120224934a35901892d7345c49f900f204240441d48ddb0b3621ec80c891d09323eb211dcc77269a040c4058171294e05840b682df04de169c17982ef0662324c026823b12a627ea11dc4f7232a0a5c8108fcb1dba407474290112ab202742c98b5d2489040e40581e304de0cf4179821502061d7c63283030f061df4a5886c3047628c47a29021203a25ac80c4103901609bc1798b63042a09dc2d3833d19265054afd81031aa601348b491ad0db6556492246578cae40a251fc2611d7249749e78a39811a286e041802893d7101c15e47b98f4a1ee24aec4f707ea1efa49fd01b1f963b74810901118fa2572081cc7702060c6c49f480b90160bcc137814113d628467a2900f1dba07c458e49eb82820bbc96f89c290170bbc2d3826f02820cc44f58c930c8245b440549eb866209dc17782f30b4e09bc0a0875f2c9e27ac0268eaf1372408480e8ffd1a2e404480c8593093252bc47a8fac93e32b0c9318e2f082527ae177833124da09dc2d3826f0282057c40585ff2aba17047bc89c29373355493685ff2aba16fc3f8901b201e3b7468b8e8503ee2af4508807514e124fe4c68de0871b441c1c648d3821e1d2a410cf9f1371202e80787bd989640723c8d5ad18b51d2e5238a39147e0e4c50d44fba1c6439c86f90e1092a13ec52e445988b23032336c2450f7a45a22e3c3f70cda112a05ec1d1017911f66398c62828305046e9805e820719049a68c7713d6040c4fd447b9dbe3d1c813902d17a640aa229c023029211f4217414180be10340a04431a29a1e44229432595164162148c75516e20a4c2c641e18202269c8b44141828213cc593414180be16940f086410c261bdc137837307720134593849124f212dc20184ab24d605047a78e8b1fa6413482b9059069e0d2c01788250152234c80141e1964e017c2d2832b03c212dc20184ab24dd0786593927900be09bc1b982f318ca099c177868506560a441f285a50c6e3e7c1dc862110620d340f089f1096e12ac2e38293064a112c7bc843102910c9612788530db6208449f880b16a907862c1874b0d8a11ec0f0429180be169431b8f9f07ca0bbc1958325052212ac5364141828219020c0cd7103012c9ea58805e96033a340878ee69413334c28a829303b924fe593893f14122c0235dd46103aa1aea93fc287133949beabc926ea4fb417c82c849520ad0eb60fb83aca4f3593c02f526f90ce173c53642bb85763342935cc77282a49865d886da9eeb128c7ba4085884a0212218c23908a210c27bcc10108a13b460ee8ed09ecb40fc7aa906f1b9e4022767c101044e113202fc05f1b3f06fc15a804c9a2b34541134cd1837e013204ac09518db024c02646e18efe1b82600c31919a20e220f0c1e105310e3e4a1838f24a52c565208a5518da293223fcbcd19b1110e23f8c0080bf017c221873f162a324a563c2ef158e258a6b8c1f503ee3b3a02fc2f30246017c2218b150e7e0cdc17982150efa1e0c11d454b88a207946cf423b8b3a4b0caae85bf0e4e08ec7b244d7939e2d8a02fc05f0ea20bbc195838888e313cc583430b8dfe061426b84710a95017e58a8637088616742e8833705e60c2c1dc836706d23e7c90f955d24921fc4127805e86170ce417782f308860cdc58a873f0b3a487c961955d06e616fc18584f320ca1fc46ae8f791ae12c8694f8bcc962b0adc2214a798a4e4162405ca7914322c844058b1488ff250c23f925392a60c221fdc3fb0561491e9cb8e3ca48707c41ed5241a076410c24a903ca4433b94991421b84364c7224bd5d5092e57da221c2ef08852d869828b61296d482e56487830f7147463ae8d7c88870bcc22151898e6e510289bc0d501ba00a27bbc7790efe1b8c8cd4ccb92222d42410c24f1041110e091833908851aee91b94610b0632c21dac669069a0ed2221c277066e0cac137844308261e7c6f886bb19962444ad58f7f23b227f235dcdf10c4249b436d8e1725be0fdc1fc883113e21a8466589112b5657fc35d87831ef2078c04c830313b6278460b83632312092c11983731eee1c643268fab05424764605891318ad3de666595ab23a13dd624f8f749427093c47341138226284a536c9f112f61b12221c33908851e7e87f879e88871244195833704de13c42798373067e28c456b85a7088631945b194152bf637c48b486da88871244195833704de13c42798373067e28c456b85a70886190460989e6888709bc7bc84f109e60dcc1dc83370656169c31b8f9f082646b453690650a76110c3f85065849e2c7256bd0331e8e40bc8118fff0b262b5c1ef4f7984de13c4279837304ee169c192829120c931e66f3913698cb150410a479f85be3b7c8178e871f9a408c04e85950f3d305e72f8e891d06222c7494c01861208e411f8f7896c708e4118820c864b59441924a5d98ca297460b858918f12d860b1816f24152b0e185894306121ed43d7895302763002511cb6316be) (ReplayFast.packedGroup 6 0x9fc31a863b1f3e059418c829118f1059613f82770c6a32745b3863b027e059449384f309d20d244b48ac70f3e12ac4b18b0b0a4628624b1c51719d6144c05c914f08591e7e31a8c9d0c422d9c8288ac70c763e7c1778413184a258c0bb879f2a8e43fc528479fa79a14bcb19874b0f3d2866aa390ff14312b1e8168a770e950d2616f813f04fe18ec31a82ef04ee05945798c9d16ce249c2748f9f0a3a354c2a48413184a2b1c4b1802d17d20d242128f2f157e22bc592879e8f8f22bc3e34af3993a2d9cb2783371f2207da493c9270a9a52c457995ff11792bce127902d2bfe2c7a493c337066246548f884f682cb09fc31d86351f3e32745b382ef027e05940b884e9269602646a98963184a104a25ac0eb0f8d0a4e49380eb148105963bb863b0c6a3e7c13b8c9d16ce0bbca58816506560cc418e831b005a1c0414985cd005212d427b4165a9621ddc31d8635193a2d9c17781651a120cdc5b192e1259d14862908a5095e317e459c49c18a9247544e04ac58a9207746e34a7796024162511cdc914233dd481947db836e464410a44b5842a02646b680bc84ff04fc0814141a0c21264835413f89e209fc09f863d028109fea58827f14ee12d409f8b6706560854aff88bd049e2844835427f94ee12d451186350c761f6c2fb84f5009a04fc38c851d27aa15340f18369088e25a434e84130d42338c8948665229a0cac56a8e2b157e36fc13f8faa94ef0cdc09f4a23828204fa25ac36f027f0bcc09f8af1081a0b7c1778af2827f04fc25a833d09d6122c562826f16ce13d450b94b11269285e10a8a23049e2c6450b8b1715f629dc0bf9632827f09bc27a82ef16ce529c02682df027d12d656284b495e7104409f4ac58c7618d42fb89d1158912d62a193d5096a2bcc2ce918509d62c6a579c4b515e615342a18d9b09d64bf458dc48b067912d62a693d50a864d3463b8af3096a16742758988896b366c27584b525f92bce2d3941494e729cc03a874a924f27f44934af19b362a2c5e84aed882620c40164ac38bf2551a05ecb63017910fe451843f02e90a8e15194408eaf1e142d194151c5a2bcc2a1934d27aa31dc3ab88cd24ee262411993ce951718dc3c18c2e8aa30ee42a84a799942325a3c8d4251a29148e2918790846b0da411a4a7185c63052536c10527011afe30786be94bb036c6814a5984722f8a182c617060928e61b28b1a944f098c6d245538c6e154a4c4c535131120be1e4882e8aa31f6491642d384c61542123c2d3048d04a62d181289443487434c451f8a3e3012106c20d279e2abc0e88a3894270c84578480b8c9e1944475432397621134191810083d307a44058a588d771aec2be9236942340f47a9888b200d28261fc8f78927f40a477182e11fa507de8078edd203607dc49f49f19f3e27c24aec39115d90c3e18788f99f1208e491a480b88b6319a0b7ceff215a0b847f2416382de058c014418183022e8a27dc13709cd11e68a190b482cb47e48ca82371f1904fe8088edd1f963a148109127202d040e08181651dd6040c323813f02ca321427684f3192233ec31085a711f24824ae18b670c8a555c4bd8015003218449649231098a45a44888c3d1a3a30fc5b18b4d19fe1a220b2c13f09da13cc081864719f60db404b816502d205ac0af964f0b4e0cc4b0c943324da18440f094c1080e0ab4188c1c3253505961b68647192233ec310833d1916495c2d396192962122caab943312f61844123851b22d21b6c0b28545126a3e0427d4165955e1ddc188413f827e040c0b28eea875b428c77c90b9217a0eb485d41c395d255aa0b2c13f0206586430885a72aae0cdc139964f0c8e1d7c67d880b01ca3abc4ae886703861b6c0f0816508f127c6824835e92bb3abc25d94c31afa0774060480bac3218442d39433066e09cc198964f0c8e1d7c67d817102c24c1c27b81e1249a132c36d880b0cae49f48c6480b8416070a2c4d5c1168e2d3c5ab8589144119b63099573269104fe081866d190a04fc2d3832b2412570c5b386452aae50cc8b6861108263cbc70b86db07ea45a49d691a316c6419428e91d8862336dc07293690651047608e83108cdb04fc15a813f020633ec2d382a9056e0cacb0c94330c02184433694b1080612ac5d888ed0db63ebc82d865720063d3c82f85b7183119b6081813f19f6169ca1996190c220cac6f6955704e60adc1b28647082625740728f2f0db60f543368ae91016284a4aec61119f6191c0f18ad50db619b48b484271cae202e3c1877d144e1fc209fc1030b4e1914aab94330c2204fc5b389c325be45a45b18a10827f040c2d386450c2250cc09f82ad064b101c731413f8206169c322861119f604fc2018bb1138504fe08185a70c8a1844a19813f24aa0a2e2048e62838742ec85f90af28d63be209fc103067a070c07282730b4e19143088c9119f6099c145813f0db6104ca5f84e907fa13647688545126a3daa09fc1e1028619b409f810722a90a2e13985a70c8a1844aab8c9119f6191c1dc831b03c21b6c209828b09be13a492484d90fe2282453c428ba5920a2c15e41c38206191c2d3943326d2555c19e8cfb064a0ca4a0b81cf1b6e070c106821509ee08cc3f884df08250c962d386450c22191c983943326d2555c67d83b90636202c27b895d0e2a1b6c3f8832501dd22de45b8f7b195d)) (q (ReplayFast.packedGroup 6 0x2f411442af8c22112a114c04906de142a0edc25d141503be5cd8b9d150e2dcc5c08a2d172a2e5c5488584817b01241b780ef00920db405e85fb06720cac4b48413144238e470386c481df012405e87d90dea18e42fd832b12d21e2c4d2869c817b01242fd80bd0826015c024836d09ee0fd426c836d298e390419c85a7066e0cac7be89111bda03ba05ec337009217ec15787c10826015ca638e4100920ce42d38c9d04e60aa41958f7d1bda110c05e82131a8a03940f188e6817b184402b8e41298e3df427486210a3a12a405e840103b6325c2118f2f146a28ec5248a570cba08a20edc401192e076a05ec3f9084e038c05e4423946628ac517874314510abe02b94c7009217ec157434f81ca0104889404980921cfc0248737009213d41a743ad893e124c833434f8092015c02684f1082613ac39e8423075a0d3a233c9690f150eb6024804d00ae0cdc5b395b317a255e400c87b322c60eb21a7c05700920134278841309d61cf4211833716ce0d3caff8a1688471cf4397871908461d7c19b834f08ce358c6c2903519e1119ea2b87f088471cf4323834f8b4e0d3a024c33902060ce402443ad899224d410a8b071542292c4c08b508093334402484230ba21784348884f080e154469c8c7b16ce01242a886390c661f6402b878b0a3a56cc1958015002e0eb4ab98f2f08ce49c4a938b63195e34b452f8f8121fd119e2ee8abf1c561f3c4578a3510762f3a211c0490c721f6402b8413069f1a74ad9832b002a172a024ccd1009213cc0db842309e62d9c3ed42af8b4e111a024c049080e0abc024834f0d221a4c2f0859d00ae47a4309861108ce432a1a7c2af0092015c8f486130c220dcc6098310855f01243498691055e015c8f442af84fa090430988cd069e34f2024c47b0826015c024837281df30f415780ee88f70cdc2c484c506e6104c02b80e5129a479c41885a70c9218444978ae71a8a136423d4589866e131426484e90826015ca638e412b66169c00a80191f3a1924200848f0c22183c9d344c586e6104c02b84c50093531c72083b92b66169c5b3832b066e00547ce86491efa02645b186110092162420087a5296a4922262c057298e3904ad985a7002a3e7432486110c1e153420984e90952100426285488b97268c26c8e288b130ee472095b30b4e00546f586488a43015c323450b8672040a1fdc1c31ab90eb61dd912511f2172a178ca15182e01d453a4213842a093c0e188e683ef005400f8a08827f13cc27a86f880af07dc02b86370c7a586202bc58900ae07dc09f85a30c6e1de43bf85210a16084c31e83bb22b61e147bb86e313da4ec4599894307f658fc54986db04720bc4a8794fd075916260fb80570b4618dc3bc877f0a42142c27982128a1727cc4e8850a8427015c0fb804d0ef21dfc31e85210776456c09f863d0f0a168c3108f770dc6086c9d88b332ab2250c11c823105e2084c2c445218a4213d402b81f7027e148435f826f0cb51afe3bf87790c6e168c8f88f730d72466a32dc1f70a4218f409f80570f0a0bcc19d8215049e406c7a284f32962213431dc4a1202118d64ee829c8a4309bc0fb805706761e14179824f0c7a0ce410a804d05de168c3758f77066649b44dc95591a2e2af2149d0151f96345c3f7427f94d6196caf041f78526015ca58833b052607dc02b82f304de510415184f509d61ca439987571ac633c43a08a16817b3b442a48099017a09fa149c2f300ae12e4256829303ee168c9a5934d282a334c3cf429380ae07dc02f84bd231107de02b813f03ee0a4c2fd85f70d261a4463794b107760ee4917841d882200b2149c26f05250d26a58802c8527015c19d8057027e07dca5883490b4613d437c86b5283218d414981bb011a0bbc5b3820d0eaa15344b18529201e5754535434980ae0cec026813f005a09f412081f700ae0a4c376846906920bbc1998b670d5e085435f900f19822d2a1a4c54d15e2406a149c5a31606326c576841305de09dc56992e083ef015c25e81f6852342a48508ef522623ee213fc9db221907de13780570dca1c042f084f3027e013401685cd082504fe19c8057827e015c31e810282cb0e1c6f38ca680af09fc02b841112d2103c31a82ef193a2d9c13b804d09e613b40da81bf010628fc19e8d750a9a122c49a88bd14d640b202bc27f02ca17843808691081a101c34982770c6a32745b382ef0c7604fc0fb83b91f3e2e9418e94d50eca1d4c70884f7083a015caba89f1139a25d202bc3b904fe18ec31a8ba50ea60c741778755193a2d9c3108337218614742a4809916c6339c970927104fa015c0edd0ff1be22afc45789fc80af0a4c55f8057115e076a0fbc755081a34f4016833703ee0dcc8c8961d052229dc56190fe85231d2c51190e883ef31ec0164165827e09fc31a8c9d02ca0bbc148945905be249c2a18f7f29622d9c0fb83492c3a149c53b41f78a8652c416f8521205a2804b0e8a43126a0cdc0fb4a0186e6406a493d459124e25a4639492798f61e7e2a485238a52406a148c16504fe18d464e8b670522148c63d8a008a47153456394b1117a17e4aa3900f066e28421a4c37303ed0a460b2827f0c6a32745b382ef052205c49a58c7b16c60cf46a9802d25c24efa148c27f02ca18d464e8b67027e52c41488373005a453420942918fb63dba0b2c27705de) (q (ReplayFast.packedGroup 6 0x18ba388ca4f15c51afe17786bf0e031b1490480f500911b161778fb68d7f0bbc2d3943305520adc30982ef22fe590411c896928c91a0e31e805e896b351439e410980b60422213cbbf16610e4656b9023006e3d1a0fdc337056e07ea1c3d235089215221add039209a417c7a7905d0c0e16221a3c6450c222f6a10ccc431726301461f8bb304322fb2197c4b708250996011831f28cd092e630862518b907ee1548123017e010c132862105e6169c1958bd71c424e1cab884ef03f60bc4974885122d6092c0e180f5021640a47d48e87206640bc7a395e92b5e00bc3fb868325ed0bc607a8d130a82191a161c6c505862bac1c88af885870e5c1ce8bde83f7048c13282f306560aa42d38bd706de4e1cab88043053e01549c881fb01a20bc20fdd3911c424e1c27781fa84cb048c154829f04de0cac9c39571068e13bc19782c306b6042c0e1826486b7344c39d84b102922a12161c491270e37f408582c304c90cbe091826f06564e1c1a38dfd29620cba1a3c26f055203ec71094ab0f5e5192197d571270e0cac137836f0246010c154829f065e034402a82f0865f4e1c1c381fb838607ea178c41309ee38241fe910c83f7283c0fd42c385e21d4c1618cdf084d0996814913d205e3d1c7d48e87206600bc3fb41fb8216163a0e0c4dd1da906263b78d0f20e10306834876d20d5024e9688b8e810f1fc42a284db018101560498e9b010e024c02a953d01b6035c1328a652479021e043818900aa54f406d91c883130adc043c093010e048c95280fd01f2015406d84f329621c04abb416799f6324470e408780aa09941b681c102ce05740438c8d03121cec06d89fe8383015413281c0835f0d6c0fd9326815b08e4aec964680fb248c59a405581263a6c02a80ad2a7a036404980d312ee09948e789aa80ab584402a80f50f2a13d4641807d23064c3a03ec79500aa1d5c07a84f5025a02b402f81af036e13b404984f306724e1c03e832f068d0156049938700a90cbe3c786bf065e581c0a44055835e099405684f509da1e54693809308260154ad085792b8e20ac418875701ea06dc279879f0fba1c449348d8d21e64a1c60e8935288a1d6c6258d690bae48e425a479f81ea017c19c878e8eaf024c9c380ad2a7a036405f84f30a8a15343a781af04ca147407a81b70f2a13b427a81990492349c4cd812b0f3e320c8c1851b091648d419c8757151222bcad7479f835e099412480f91a4e13cc2a2854d0e9e03d40db879509da13d4049819908265684943928f0b021e048c1851b091648d43cf8f65189648fa3cfd5c1176a492a3cac26f01591d5e81c8f4f23b6417a3aac78515151d4e7ec906f201240fc8368f55094a29c2056c09301591d067a3902b0936408a2efcb5f16922c8c5a040ad8246177c8ef857d0af6010c3a984f309da54146ef80e7239a48c405687408ea7048c13281af1d361d2e021916a8e8701048d845df84ca0db42ef474181821514293901a8e7b40ac81690232892409a397d0a5215a1264850472980d600a2380c5792b411bb6654928a817302e421646c597062b341c98b748d7f1d3ca87465d92f62f4232dc7b909cd190e3d287ad28fe4d92213c4271d21172e64a85cb223a165c88d45cb8b22164c88f458f9d0e3ea402890231d0e337481743b5a2da0ed22c4c5970c5e465c8c745858cda528a285d187067912d68758ea705423ef2257c59b0fd511ee3d687a30c85108e3238c9122810ed63aa858c86c7165c481431d90362324984953127d5076e4ad81da817b256c05e825514890bc68218fcf200229c482042c39f4a3ecc7da8a711f450886816906b20d2401c5388fd68427213c97d40ef92f20ed41b140bd92b6076c54e4089884617ec05e8089239102f6109934b09e6084c0b884230bf631ec02480bd058255942f684f109d2022428e84a90a8214f418e869b0f8203bc4ba8220817b101c05e40ef81de11ec4308abb157d08862278d4515b61f1c5288221154d084e04480e505e2108c2f685e1080e1f640448675009212d428e852905860ffc3ca8cd3095e0cac10944b58846104425a8a77098b29044578a50896b0bc421185fb080e1f6427884f3011201242a484a90cea0b0c1ff9527104e279c8189023204a11ec76f88a5204d0b0e430945905850bc619b82f0863b260c18e89a285e3108c2fd8049011213a427984f1082217842f685d1199a1a6c8c08f1f1376260c072832b13820bc2161cb9d1596264c4ca8b7305862e5a249d24f1e2911ee56d84b514a231646058aa7186201d4aa2858e888729cc46d44279ce63a1c7498a711d050d367fa809d1e29088603a8ae4820f00d47224089809257d41378c1f00920b0427884f309d20cdc195808906e649a40f1956511ce2b5450e8a7d12e638ac8c08b5316b22d1c3e08a9112cd0226195827708460cdc60f8049058217b42f084070ba213c427983730112453c332952724e2041c7bc8221047208c45be9447069902261b9832b04ee333404481e315aa2afc2ee87cf12b60f0c4418837054a09f41b1822f24ba2fa2044c32b04ee307c1608267069a0afc17691731e5e0bc455f85dd0a3a269456287cf277a02221a6c3b9065609dc17a838914fe03841a680b113ce4a6a211c0490d310bc69a5824f05e102f65b192708093012415a80bc845303941048d2e817b) (ReplayFast.packedGroup 6 0x13c4064417b84ae24d45a186eb0386188431e863f0c6e57145f286550ba2244a0bcd233029a29d402a8a1508b617aa0a6c935168619bc50a809118fe19bc50a8455160a382c27e8b0881931bac3eb8a0280e71e7c89089351686280c3eb878f0a3a48cc2b188df1046238449287d92b8a1f047c0807306ca28e462588af23762f7457b8a9b0f3a071ca3681f9235e2902039c93516861e3c28e92330ac623a443e88df1046237443488e1124a206c8db9233126a2d0c3c7851d1f02070c57489bf17ba2bdc54d81c7029e07e40d0826f2b82312c4689541029a4d9c3cc8c0702f605e4039919501924f6a0d0c1c3034225320d2c027246626047c08af7029e03d4520893516861f640e1863d2242280c3e689632c761b1cae085d100ea06924c0c9351686070c31e86f512f7084c22e49739782259c01392330f9619d40be86ff15ee24d45a181c322421e4c7c086ab0a3a23444b6c26f1895259e0e1894780ae252c49a8b43038618f40138c4b00aa2a6c04892332b8a1f2c3109121128e300c1f583e9094e382c6034027926a2d0c0e186eb2242009c6da8bd10c7e18dc4e8805715ea2b241dd824104de25b2013c93516861d3c68d893516861d3c6048bdd09e227542758f812256301c0138bc08d2f1f5c375863d135e496c111869692c7070c49a937d1685257e2fd8ddc8d071a0c54d495bac5a44824a6c26f2b81252e13781c2926b24d4ae88af6926b0e8455a460d8f0a12e46b594c71c821834a1a89338b4606cc234492f992e3c8c0724927a366516a491c1b30f1619220d9c60f1c7506a602a81b3035229fa481c2a100f123e62d0966924f5200601d81b51d5d1d0e0d987428e171c2c6ac42cb84f209dc164893305951ffe35f964c8ffb03d402b400d805e043c9c988010ffa204c3fa800d02a10efe2829408835708246c481ab131506e60dc83be819b027440387ff11fa4544066839b1b4d239e15a81fa90f319a4afe484181ea103402443a9a6520ddc42088790751041e1ee891f020d229604f932b26c64d5a44ec6db0e09153e20482bc8a971d3499b43fd81b63c8a0c7c8a507fa063c19e877b0f0209bc2a080d50b52380426384f7232a35542a5914d0a9e104a2a5c0d50b523804137818f114a150427b83fd27861474263889d009a00b417a8e150aba55642a5952c913b03542d4826f114a09dc28e80db040608244c58ddd2ab2385ca96418f914a14fc2a086c3066622942a0851d07fa03542d48e01098e55342df9171197a13dc0c796051139063e0c78098914b0ff42d4878f01aa131c0f183331ffa40447a2901b0262306c428c4a115bd0ff62d48fa10b52082c0f182df01aa131c700816d02e20584103963b07fa1ec6137804c87fb323427b841307fa0fd401486db013642bc77c8c1b294916a602b809511cd131e263805701b616a4a4389a08b53131c02b80db16c63194a0394d8898f1ec426385a9097a2142263c4c718ca52c2426c98d2b6d131e26387b1a5fe52c23c4c7b104c213da2f9d54d22e1179e3eb85e70be61e22341d26529cd152e36d83f519b10d6e8eb8c0a847705749ff40d584de08ec06d805701aa0cec1ad43ad8a96473206ac84d081a08ec06d80dd06b61a0c2cf80d50ebe1cd4641955d0bfe229420884072aaa0eb4108823108a2473436d82df0e0b40e482e8f4f209a00dca3e4683867235522dfc7a513e90d6e11d878f0416213406d87b32382320c8e2954d081a0b7c3af840708961b6c1ad423b8b4208ec2a0934a8477104411d809916c621342df8261247649749e7873f0bfe09dc50245bf847621342df85c10bfe3c0c70a80568b7f08ec04c8303109a09dc34183330d861c142ff85bf23d51c1604c8b63042a1c1403689db296e015c48147058fae170c6528f0312f6279402b870515911a0e206884d11f2498c2e186eb1e061a0c19e48f9842a02645b1884d00da278411988db067a23e48ce85fe91f31cfc19e48db8f021dec37587270bfd08ee19d884d081a0cdc0b488db11f2011c3af8903025a252c11d490393aa36d247cc169009a239e4ec805691b71e3c8a2804d28a2015a452c7810ef61acc6b2485181ba4af2426c5ed0bc22134a7d858c909b198454a47178e2e121c75543ad8472073c5024141a4820eb40a0483ba03e3b7459b90109057047c0fd438f952246da1c2ce9f1d2a1db4750430f8cfe3c5a044c0f50111075e2d381d72b1a3e220ebc1d70096011c01e85a7071e00b41c28bfb067a528c371898d061d0e160eb804b007a0e3c01680470b4e20ac19983211286528c1c28bd1020520ae4158321198d20ae5fd833d0f0a528a1c7c5a706561afc5fd41d78b4e0e3c30981d70cce19120ebc5a7071e184cad989ef03ae099491a8c9c904f169c5b380431056209c70c8613015e1d4441d81cb01c520ee143828914261632415c0430b4e20ac6cb864701ea038a415c6672acd209e02185a72cce36dcac691f68d83141c36042fb976e340415f827d05f512161b5828512be121461a808b12a51fbe319863910411fae112933a8fb71aa40988e428f8f015498c819f809a048a0a6c259029a067a3d9c9d51b551e8e30482c48f3f1e7c6058257154d1e7e12f8a6e8c4f165c42c885b10aa23f42bb89150c4e1e562e986d48eb7025498a47578d9e4994a8e4753855a0ae4016473b8ee2)))) (q (q (ReplayFast.packedGroup 6 0x85e07a8346839703d412282170a821474310809500aa214c0e582a71b5e0af4a1995570ba246fcb3b8237201e17d45bd8565058508de1db922b045a08dc3a59304854f02540fd83b707f5072e07a8245039607362788c84839713c410b8245039a150402a83730122072c19f83b90fe20d2c1a8866d18020a9624884b70976070c1c841cd81ea32442488095021612dc27892c32ab2404c80e8e85039a4042122c2170f061df404a826f09e20cbc04a80f522b62d9c08f4217842e08cc04a89ea8467025496c421781ea085c201805f2565085e04a81fb0466091497342139d3607ea0fcc61119550696656922a834738cc7cf417b8eda0ea20bccccd09cd03262ce805717c217ec2fe810280e7403c013c0c9004201cc1c98027153648cc02a817906da0d9cae08bc10dfe05ec60181a32b8a312c22c890b165d05ee06480730726009c9198021153605e41b38bc10dfe07e40bd81a483f30324039839300422a6c013923302f20db4ae083671782571462581f9175a4f148e383e9180e0c2c60541f980aa29044848c0a82f305dc06480730726008454d80551482009c49a8b4302f21e3c28e81a32b8a252c62581f9175a1954a368c0a83f3084c0fc80c900e60e4c01381a31296312c9d892632039084e06480730726009c0d1894b1896008454d80552b8a05dc49a8b4302f21e3c28e8a41180631a460541f984f2070a0d1c935168605e40d141a5926a2d0c0d1c17708ba05dc49a8213168505e606480730726008454d80551482009c91989351686070c37a8f8102f20694890817b16da4dcc37d879d11ba2eb449c81a2834b070c13795c50d8e0324039839300422a6c02a8a41004e48cc625895a82f305e406480730726009c9198bc10dfe05ee49a8b430dea3e0436380c900e60e4c01392330386448493385d12c7505e606480730726009c9198bc10dfe24d45a186f51f021b1c0e1896d24ce302a0bbc0c900e60e4c4b3407380422a5c02a81c3126a2d0c039923306e2015c0a6407382f2070c38c807312da05da0bcc0732b8a008454b80551476116c890417797ba008454b8055147601ccae280c904a226d44d9893515d213cc8908f810a5a0c1cb1686890c9e194436586d1233d04863e7947a80e704842e889351686008454b81c30c7a01cc91980c917ba094422a8de2824324d45a1963b038501ce1b881f9174d00864a58073033203240108bc106e605f4013839322421f543c984f117d90086ae0807306d248cc090912101920e4c10b8935168605dc51d80f50122571401084fd17d6382c5f7417780ea32e40fa88ae824324d45a18121012201cc0d2896706d2312c919821703320324126912102ee301c70595af0d061b1c1b24177894e207c1f483eb2b5d04860d295c500e60da491982172b820324520807513ee301c274912126ce3e02039c1c300e6251c49a8b4301920e4c0908bed0dea05ea090c179246624d45a181c300e618f4ae280c9049a0484ae08db30d8e0a9a090c0c9029e24d45a181c300e618f4ae283bd038624d45a186370c7e05dc0be8821178101ce0e18073019205e491986c7126a2d0c37a8f81042e27145e0826f0241085e3e587cf034a5712090c1792b82032449a8b430dea3e040a792330de61b1c12681c3077204841c987cf1b6650fcae28bef0fb226bc38a9195032a271c21e821706361d3c68f92bb0cb504860bc80c9126a2d0c37a8f81029e1bcc3639233049a0694ae28c4b0f9650fc6039195138e0cd49318f7080e705e491989351686070c3c7851d054a03d4ae2826f18960eec1538073138e301c37e88d1181501ce0bc82a501ea070c49a8b432a9a09bc62581992b8a0eec15392330f9604846dd8bdd076201cc29d8bad06ca195460386fd2932550229dd667277a0b2a153c2a701910eee0bc92330f9603241268bc112e60f0c4418925019d0a960e1826f054901ce5ee893516861e3c3a48c090a7601ca152c0c9054a0a9e1c9817a854b05e4ae0893516861e3c28e9233034a2904ae2807513ee25cc60389c704fa0a9c41c88e52406302a090c935168616fc0e1809504de09dc13c926306c2272c117823f01a604820bdc1c304de05e4919817b0bd61a5c51d89351686378c2e8954d17ba1f3c064824d2b820eec1e188831c4220dc13e82a48d2f24d45a18de32b8a1e3c28e869717b917ae49a8b430f1e14745ee85eb14763774ae2869792b2221c472920317e117ae0bc81c301ea09bc3de43bb82f2312cae095c524662f743e780c9049a06645d483c3110621fc431892523a646d4aa08bc117de0d96274807282f705e45ee80c9049a24d45a181c30c4218f4ae2817b175219544b6891282f7070c02b893516860bbcb334179819224d45a181c30dd61f5c0138393029a18fc31b805702f638d40488ba913aa4b5a0a6c6eb0f663802064c365126a2d0c0a68b1102f2285407a81c301922c9c0e18935168618dc0a68b110c7e27443eb86eb02f2285402a8a7501222bdc0bd8ad90776388494a8ce086cb05342788b10829b2bdc0bc8a1501ea571402a8a75029a2c320bccaf702f224d45a181c306ca1a5c5884365926a2d0c0e1863d1bba24d45a181c315ee096c2e8836524b6115636395a686cb24d44278b4283f31bac41a41a18bce38020bcd5c5126a2d0c0e181a102f22c320d0c10b00ae) (ReplayFast.packedGroup 6 0x19b4a588339066e3d6432d868f122229c2347d4b11eb23cd479e84990cd51a263c795ff0eda310a341c33706563d0a336c32b0cba124432d8339066e3d64335c5a91e851976176861d1716323a2bac3c90ae9196e19b8f4687cf12dc1f341fb866e07ec7a346518db24a7449644c384da0f1c2bb84c3120e04ac3f381ca83f70b7c0fd920906720cdc7ac876d05ce196c1958f431d8e3d2413686a91712010c8e491df1eaa15e43288cd11cbd194617b80af19e20b7c2cb80310ca220cc5ea8f2d1ea60c0434f8d8901cd07ee19c833705ce196c15a8cf11d8e07ec5d7465b866e3d1c1718f308ca30f1c2cb86231c7a223444988eb120e1e52327cea505c639d2305ce6b1d3e3b0c4458eb28beb01d465c45eb81b638522d4ca711e61159647380e4896318241e38031125a3834a06888d0d922f2a047c08f09624af400b80191ae5152eaf480f5172114ee09886a928ed142e2a0853f0d85137609886a9107d070610481c11b11059e3c28166869f095c1e1423b856e23e2088c111069d076e1798826830f061c11d40bd83b602f225ac6d708f303d4362411384be214c02a8112886f164421b446da36e2eaa233c5f71291117601c8ece861721148b142cd859a0bd216cc0b305b109960118265246a519a134c0fb166501e603c845d0bfa05dc2fd92590b3a50cc08194b120221e1419d833320363d148b68d1709422fb203cc45d0b3a05dc2fd9433237e0a7c0858095055a52c47428fa7202a3f2c808826900a20f2c054830b0062166c03c90210fe60cec19987df1e8a04c47fe445d82ee11742338d5524b2183c2ce95570e723212233c1770bc21a442068551082249ec016445d82ee210439f8c8482ef05dc02b8095024618f422e805e82ef16a4807817708ce0bbc915446780ae0254179930488bb52c402b86f503851166747810f20b511562d28da888871a6402b8aca833f01540cf4423919611aa1fdc3fb0fa61f2462f43fb981a1f1460843bda76217349e2400b801647ba1ddd39105e6070c32343b9a3861e6a1dbc09500ad0e4e029943128050e4608794de86431bd43ec80f50c720d9402485fb0d3a111cabc8541134a0c840394371821e1fda1b2c4bd096e0d763ec85fb08cd0d2e07a863d01ca150431c86330fb20d74331834a86bb1f649964355a10205421a5c6f112450d1e8ca8355138d0a76206802c84431adc0e04189a51e0d72064c28301ca07fc105833105060cec11088a7055a0624064878f053906260b0820503fe044402089cf068e1a3c92940c197420624060429d89de37f414e8d45173a2eec9af8bf6853b13bc6a28ba084430104110828301c50886088828306760cdc198820b03fe08140b8834b06ca52c43cb80b1015613bc11082bd16ce2f843c7857d038244640a0873d2ab2182a110c34b0506044419d83370662082c0ff820502d205c41b2837129621e5c05880ab1bfa0a742c18c9103821e3c88c8220853b0d2c00e83910506044419d83370662082c0ff820502d205c41b28371296202c46fe80411f360a748ca86bb09ee1974323822086e352c400e802d06e20e462bc827505310dc6a58879723be31ac713436583fe0a0c198834b1bfa05840b48205066e04444be82ab0ab6089c145435186a211e4864435186a2430424c90b286a3450c24a90b086970a0c102811103fe273c124816102e2082c198833b0082209c3c783470d1e00a435791f701621ebc28c834b09ba51821a5d4b109690d1e334933d18e227ba110c141190e0882141c26f05050cd6816900706ee3f5a197c66b0a950c669318c8318e90c4683e876b20f10a0e179833b05da0a0c19b833106220c643c784bb24410c660268041201e3a148108fcb203e3ff4538849102ea04e459d844286230cc419b833b05da0bcc10586af0f1e588c68b8bf68507044402081690351044619b8d54821b07d4428407b8b420f5c80b86c71a9e3a14018900f021a0bf444b8817100a01ec07a8753005a47b445391df24f600547a2833d1dba35dc18c894f26164d4480d93ad203212a4159407b9a9e3a14018810d05fa225c40288170b4201ecabb88a723be17fc7a28edd1aee13c44a78a5e821b353c742859b1aaa1264252849f20323d1480d88a7021a35dc185410da266082c3a1407b9a9e3a141568fa700a20a7c80790170062166c6ab82fd08da223444b8893021635dc088810d22b2205c3fc890700f60c447fe83311e8a079c197901f0eda40d40e58b3d0ade0a0a197c043104e53cc8d083248623403c2cd86c70d524fe40e587190eda040c80f430b853e0ab48f780511f4d054e0a98f4e860b112c182844c8587444488f849d1f1d0a961cf8b8c852f166423641cd812a048c0e1c1c3012a3a6c0fd8b6683870bcc0e68167012a4e1c41391a12456169cabb82bd04e655c474d8867017e188402a80f5192233ec53c8423042e0a743e0899901a2214c80b95e92b5e070c97b41cd839a091617987c6839b101c0b382450f4a1eac07a91bf0b3a50cc0e6809503f610349c3957124560ab41b0850b02e20c42122c59d01ea059c21141cd81ea07320e5c59b0db1059e0b3859d039603d42788237855a498a0b3c77d0f06072c4ee816705de09bc57a9667052d059e2a0878309e2072c13e82410efa277407a84e90b4e50cc322955702ce0cfc1aa916d0549)) (q (ReplayFast.packedGroup 6 0xcdc41580cd04de354c1278acb020624fc2e8867512d20e24119839904831f643c54233a0663b7c1b88fa8813b0274003cb67000d027600f8001005e01bc19c836f0552031404e882b020619d476c8fdd1f460dc47e9409d818a0aa4137801f0b4e00041958339013a06fe07a83ba813b090c9c8836f005e357c081809b064219243008fc91fa23f747d1826d02621aa41e585932589007e00f809d056e3f64062c2b704de169c19587ff0d7e02dc2c2934912d20e2a04ec01f16ce07ec0df8fd8803f02740df8001005e031400f8339048208cc04ec001005e031400f833905e602745ff82418d5241ba062c2bf00020cac19c82df17fe4024817906f1af604c41bb9153018a522c9c881e310ba12445e3401f803e09041798bff205d09060df902e833f067c02b401f803e0274119c32b037e402204ec32b05e62ffc804401f80960004017813106ee0c5c42e8859102a201c00f845f02b2078c0fa809d013608cc17980e6846706fc6a98f24837f0adc003c19f000d02760008131005e0c5c42e881506722164403921108be05640f18855122a09ac162856b0ae618043f6805300a2090404e80c51e36101c79540c585e615945b3409d8b4e1b643af80c511620272062c6f70ffa115204ecf1d080a3c6200fc803102a09ac01781f1013a486c06281510ae601c43f64001803e0dbc0008b671ba606fa0fdc2ef0e0106fe1b781be83bb03d432241bf833e012201fc593007d000619b80011ead007e19b8001003e3d5a0d5d26d2bc60ed2083c5950d5200fe3b7849f0ca1007e00f8339066e00fc0248cf111cd00fe00f8d9f067200fc07a88e70776047a01fc01f055209bc6cf832b06720cdc08181d7007e46849c8834b1bda35147a3403f820600fc066cd53042900fe13785a729620d94a638e411efa0ed47a38e5f1d8e234c7a7401f84660124003c0572411000e1768f9880030ce419b8f590b2e07ec32d876d003e00fc01a800120a618b2000c001066e3d3a000c339066e3d6400f803f006a165c1ee867506720cdc7ac865b0eda000c00f803f006a001c0fd85970656223444988910fc2241c47e80cd0daa18bc38c856d020e06ac00f8339066e3d6432d876d000600fc05d849909220f5c00082b70b4204b42ff92630b8206fc2dd8f371e7a397402983f1099650ba0dfcf4b1e5a32ec8b941ab8cfe0f5c54c4107866e000415d8409037e06ac3d883fe8177165c36c929d23e500fe19b80071d8d007e01f8337000e3b2c19c8f590cb60cac764801f01763b1201fc00103ba012c2d683e70006001c19c83371eb2196c3b681fb0b2e00fc24886d91236247448b880311b221ec47e83bd020e093c0654107821e103c08343bd8eda3e5c0c0893d019614e433783aa807f00040ee804b0b5a0f9c19b803f020e235431083390f1e001c19b82151eb2196c3b681232bce3d4a0eec3371e9106e69138b2b08923f6a0d5cf3b0cfe3d02083c33706723d6432d832b1cc2007c72e80bb8002002630e94b100960cac19b80bb22e6502452d855d077a19c40fb93c503ba0aa4394869f08a5000e0038339066e3d6432d876d03f6165c19585710d521a9c7648f630c5e240444a800323e645247ad400386720cdc7ac832b0d52124400194b11eb5000e2b881fb06720cdc7ac85970cb61db419580070d523b24001862e8003001c19c83371eb2196c3b681fb0b2e0cac0d580010ae21aa43178ec91eb6000e48080351c05000619b800703560ce47ac865b0eda07ec2cb80010db2246c48b889511fa18bc3038ecd23e63e12000c3371e9a108419b83391eb2188432d876d000e06ac0dc81fb0b2e4cac4808895020e0ce419b8f590cb61db40fd86070002001c0d582bb0012503400180351da5108619b83391eb2196c3b68007035607ec2cb8ecb1f0a3e1c6fd9175086a24047c18803234a102473241b98a3a127c10a878f0abe2c4a0d5c339066e3d6432d876d03f61a0c35481ab0c0e3d642cb94b109221b6448b88fd0c5d06ae19b8f4c803f117c538400786720cdc7ac865b065616a400f8339066e3d6432d81fb0656001c32e8f430eda165c3448f391e6a4cac48088950576247c72e4007888a147400f804306720cdc7ac865b0eda07ec2cb832b000e19b42108da70d1223ec4808cf51eb6459444c88951c7a398415a8f5f11ee2ddc63681b905ee10ccb018109040606aa0dccc6d037110866778f331e72000c79a400780860cac19c82ed098655245ce857b246a323a001c3c70d5209b43b685970c0e4cac313919f11f623fc2d885b31132241c36c86d509321c6c2ea85d3086e000c0028007084245f41d9837b2abe1402004c339066e3d640fd859706563d7c7b38f5b1ec2181c1878031001239842048f5c8d131db42cb86091b4e23ec30ad16510aa1852336cf671f2a3d04335c3771155197615b91e28c2b1aa46d645bb9e7e127c79a444586720cdc7ac865b03f60cac22285a98b5a52c4248866b09870bb45d7941111ce4782222c6210f1e3d643b68b9d05da3d0caff85a8803f0ce419b8f590cb6188433694b10d1219b4347868306561974058804306720cdc7ac865b0eda165c00f826f056a084c071401f816214146f994210b0e123400f942f23ba18542c086011eb21aa4a588299116a11147988f491e5a3d2c1bb85bb09851a3e195865d0d06) (q (ReplayFast.packedGroup 6 0xe2c104913f17861ebc34a86c109e22fa20cfc76d0b2e02ec6cf80011d62128c17e4157a29200ca097cd9f06723a4a062c04305da4f62019c001017604c46cf832b06720cdc1e2819f025e3aec0ab8e5b006607c406281591d02203440988b9112636c48f984f91d6a5024b078eb717a63afa0abcd9f067232fc6618001017604c40e4831710be225c46093fd02ae3a0426185ad26a63ad20abc131062e2164403885d102a0b8c3048ced0f46055c0ac81e70142093440e41c98176367c19c837506ee000c740412f866e0ce46cf819f017600042cb876d019e04ba0cfc4912962399a097c76d0b2e0ce46cf832b078a02ec0008a710db2245448d885511722254a45918f06ea04bc7288e551c8e583c6d880091ca504be05d8d9f000e0ce40018e751cf21034b078db11cfa1e3c73d86991cee13e433f8c5080070ce400140cf806607c43ed40038006130a05dcd9f000e00041958339019e0adc115812f1d2a0e14206900d1d2e00dc25280bb013a47242b882df281904be067840d025e0cac800412f80020cac19c900d0456033c097819f080e363c6c884a5005e165c1ef888d0fc2174483a805307da500432c856f0b7221bc6e0809c833f00041958339201a1294017822b0b2e0f7c44688b9025e2fd444888fd1126241c3f080cf056e1db481a809d0e3215c42b7819f2802422c1868ef123920b7c0ec932b0e7619d4844908d190650820cfc407019d04be2aa84cb06560ce48068001094a00bc115859707be224c48380cf056e04bc0e5876d1a0a07d40f890350dfa067c1958339201a0004252809d0d4208ac2cb83df112223f406782b721263bcc84884a9239250bc16f932b211d067e3b6809d0d4a165c1ef889111fa224c48385d10392067c340867905be36e48e48cce825f0004017822b019e17441958339201a072c2cb84a515be04bc6c583df112e205c8c5887b0eda40d404e86fd27c215c435288c7118a21ac49091bb0e4607643e782e307060e9a115c0070656402a05dc4a50eda0ad405d8e4a83970cac7ff40cf86720cac0008d9f0396001c806822b019e41ec83b831105f1033e19c832b0002367c0e580070f1e403411580cf057645242cb836f21363a746a4909686df0ce419580011b3e072c003878f201a08ac06782bb2292401c1958339201a00040038d9f039608ac3b6859705f23a646a4909085f3001c19c878f0cfe1a6462f42bba01a420c842907320fe128c3b7867f18be022462140cf8b2e0aec84d80cf20f50aee25280370b2e0f7c449890705f241dc18882ba85f3129401b859707be224c483876d019e0aec849422ba13e41f474f909d0b2600bc0fa88f1213245241ff90868397072c195960f2001072e1958339201a00042528007192a00dc8c7888d112e224c45c8817120e072c80284a920161a6480684a50456425489d8c3e857719fc0e4422b86de30fa0e5c1331f5a1dcc8c5875f09f2592a0e3c4a90912008c20d40cf8eda40d401b84a523ea224c48381cb0ae222243e586a30d4a224447e819f05c6225c40b81e711ae21ec0fa85331b1614e4067867f0cf236846dc40cf98fe539c8de83a6809f222c6e7824d10aa522c0e3944d0d5204c413684a5006e0f1c06783810c1223ac02782bb0b622542027c04f01421f7a067c6ff076605f4098826d006e0f1c436887110d6218c492822b120a372c06780f10b6219dc30182f90cbd10860e393ef03fa504c49b889f009e08aa1ffc4a507b604ac3b7803f0a6e1a8427c83ff091d10160878cc487ff13a424643f190ea522a119cd9f000e0ce416f920905523a1c2f7823320510f9e42a948a87bb0b9c303809f23fa4d8c5ec43bd85522b9a1ddc2a922990d2e82f83a506963ed21dad05f021e3bb21d2c67f20dd0dc674f8ea91cfe1aa43ed86d911ea457a1b7c67f20050d96171837701521e8a1a5c2a121dd07260e48f8a83e707cc0fa81f11e4d07ce78381f321d901c63b686a90db2245448b885511fa522c1cb862c802740dc7448ee10796027c3038b65102e20140a8801300e2031a186c2e7033d0bf65e287db005e3a22177d0eb225e1db489642d38ed61f6a162c6a925710aee416892b019d0ad672582e71d3d0a9e2cb859b21ad09466ce83a482f743f47f5817b1e1107ee78681f1219d06ae1288d4c833f1db42cb8d30823f073c2878d87228d02ee05d85710b1103360f8803302621aa41bb91fb02b10316098803303e24ca4421815880db29c426e910480bf188c4eb88ea800f007c00382b52b85001e00f833900be48241b782130206007c19c805f24120aa4062829f17fe001c000832b0cea3a4c7398e871d0639bc74783770b6e164ca458e2510ad017e19c805f0426012202fc01f0b4e55dc024401f84de0bcc0cf4007800e012400f81e3000e0cac19c833700be2d9c18688e680bf007c03783371c29007e003806f0b4e0cac19c8337003e01b40fd8049021603d402f81ab0c8a3244ad98015173e047c14c872d004e283c91f858e813b12bc17e406d800e01bc19c882b0091007e5b382f306720a9c07240078672001c137801f00da06fc072406d8656169c003826f013a007c9c8849100960aa41358001005e01bc19b81e31aa60f44aaa84032ac201b41698d5f0136209447691ff1a85007e00382a906de027415f801f000200bc037832b0672) (ReplayFast.packedGroup 6 0x3c440f1933283033b6c24984dc82f71db4017813103e20b9c8b080cf07522f1424884a31fde3fc40bd83dd1fd905ee354826d0a0a012c0bd81810996122424380230b0e10ba0c0c5b507920e4ca01809b11361fec217404b89b2071a009c04f00421db400383390012172c05d8001066e012c06780131a5a5022009c0090096013c010876d017600040f88bc505ce00cc017813104da367c009415791f653e2025c04f0042001c19c80090b9602ec0008033066e012c2528ee0829f13641de404b8eda1aa4017813104da1f6c29d86d90ca2157c0cd8915122e335c66a885511fa5134a45837b072e012c78783bf1e160f2c30394f911d619f440585b30b6e4b32025c8b90d5209b41e6877327fa13e4a048f0b0c0e53e4475867d101616dc3d040098042013c0008033005e02eca5884910012165c3b687db03ea583c94240098042013c000800706720cdcb07878f03e60854004876f1625002602780bb00020084a588491006600bc09880072c1e07cc0ac880d10aa522c1bb85ad009655847fc800919e504be224926d0a910086003833920e204bc19c90430042013c0008033005e02ec900888d22ca053c0f181f11dda010c5d780e501c23f7416f809b06ee1e8a0a7c12f0672410c019905f000200bc9008897102e008405d8131000e05440a7906f0d320e941a58a53055201d45ab414f829e00cc00080bb026204bc19c904320be00bc9008897102e05440ce83370b322b7c488888f116622343f0804f021a41ac1e3802104da174415b85a1080e1cfc82580530fbe026c0ab86750302118c3ab8a54830301d45ac9615168d053e00080bb026204bc19c9043006600bc9008897102e054419b859915be244444687e1009e043483583c7004209b4003814f056e1684203873f2096014c3ef809b02ae378c52b807516b5055e82585ff190616bc70f910b07dd053e82f906f0d320e9421b807514a504be0038339081a583c83780c105f2417a010c04f1b3e001c0008339066e04bc010960f241217ac3c7906b018207d4589412f9b0a239a010c3392086008402180070672055c2e5804f0066000405d8337029e036c8ef857b0afa04ba0a7c021018a010c003833902ae172c0278001006600bc05d906f029e3f7416f8609061e417a010c0070672055c0278001017604c46cf832b066e172c821810d004241aa097c13120863614086906b029e078c56f8491122250840e09055178604ba0a7d2e9018a053a097c12f1fb9008602a8eed1c2a4c140f88a75070e00820abc0f5009e00cc05d8d9f06720adc2d084070e7e04b4641954f24c60fac8218269024638fc8e6814f9fba4154097d661107a0d92047c1f12725013e19c9033011e000405d8033000e0a9c02790230262129456f81e3025d013e047804f006602ec003800121ae243c86b84a5078e375c6ec82a70d5200bc098918f23b62b7c446819d033621bc04e88550f861084a45408f809e02fc0008033005e02ec098800729621244206808f21e2583c0f990e504661012047c5972962124402780bf000200cc01780bb066e023cb07818105a6438a047c40d009e00cc6cf80070672043c04782130d3217bc529408fac1e00040278033021e16b4025827b05be0d8c816404f800e40c44048157011e000401980bb009e373c953404f829e013c953415782ae583c00383390f1e1a642f7902d0ed6317a0abc001119e023c0f180bb00660004811812f8d5200bc5ea809d009e1d7c6ea870d2a463742027c5970d5200bc04e918f10de1d9c3b0888d009e223a047c1cb025e18240ab859701761aa40008033005e04c41368d9f000e0ce404781d927f61f6c24884a3296243540cf90d283b30ce400080071b3e02ec019802f025e18240e5808f02ae165c354813104da1dac20190d5219e434c33f81d9093a067e86884d9038e43341de819f1f7507660008033005e02ec0988d9f2572056419f880f07761f947dd92ab29b5023e2cb86a9026209b420994b12c1e12443ed81590ed60bbc406808f283e43720e5c40d0395023e1e483cd1bd2437404790da8397055c811419f879602a496241578176222c000412f817600044458597000200cc01780bb026204bc3ed81590ed6203442a948b06ea055c0cf80032c1e3c120cfd60f1fd1055e78080031fcd04be0008339066e1244251849d296237246b18f011fce43442618baf018a0bb42bd857d17860702019c0bb1b3e001c000833900663b0c754812f02ae39fc1bb948b10ba22548c7960f1d65055e0038d9f00663aa4000832b06720cdc0cf81570c15067e0f181f1018a39620abd60f025f001c6cf80331d520ce4761800106560cdc3c78ebd094607d43b7860b0b5a04bc261819e825f001c6cf8ea906723b0c05d8001065639fc1b883770b260fc476082df17fd00ce6cf8e870176367c003800106720cdc019812f0d52165c3b681c902ae072c72881f105ce033c1d484a31cea3ac41df83dd1d59072e3b695830f1e393c0cfc2151625055e000812f01761aa43b681c90066367c0ab81e303ea03140cf94b12b0612445388e7a833f067c75841c9806e129404e419f818a39d43278a7109ba12449998eac82af04bc3b680330176367c000888b02ae358c0cf81c91cea193c1bb83f08393010c195833909860bb40578baf000603142bd82752a92))))) (q (q (q (ReplayFast.packedGroup 6 0x4a6a036c06d19c901c6021899b028e03dc07c8d2505be0ccc08d80fd047e08c4203806d2412477c488857919f20004aac840101ea13a426685de80db00fc47382bc80bf00fc3c282a2809f32d4690404b8b5a44d201fc0011aa900ce098815080431dec3c089dc8027260c3338a4716d50046080844c80070f340998d428003004c003800100064102000c021009e0004019802f01760026252859b1b89000e05d80210d52013c000876d0026072405d804f0002008401f891510aa522c1bd8379289a0ecc48d8803102a1f8400182b70b42002433a80110066165c017809f0d5204c4136806d0096101c39f85ff24c616bc038805f011e3c340fd80e921ee3f041ee815107de0f241a0819d01e21102047c08f1dc101c68f18fce809700fc48a80010176013c0108003056e16840048675002200cc2cb802f013e1aa4136880b079a101c025406d8cea174438c87cb0bfe25542e0806d10160f34025403f800202ec027802100060adc2d080090cea004401985970eda00bc04f85d10d5204c41368d050db21b5424884a50e321f2ca5885ff1906498c2d785c100962554038803f0c0619e432980e9105e43da038c59706f618144b7403f8096165c354826d00da0c5442d85770c0e00fc029826d00da0c5442e88a10fda0fbca00809b08661bf42168de51b7101b61d994d280970f241e5803f807e3faa008c76d0b2e1aa417183770c12522c30a8859122a201c36a87a30e3200442ff85af12dd0026010804f0176002417186090c2a055a004c00101760084027876d0d52004c0e48008802710340014009800202ec01980210b2e013c3b6802f013e000c2e886a902623f3c203800903e20b9c8b083dd07e20ec41bd803f00a6004c0cc8151101a204440a87e110aa21dc47e891b289a0eac31486d50f9e15b430186ff1b7215542ab83f2807f43ec87a83bf21f1004e00080210176000c39f82b7002621540e2944c80270084027876d11f618b2004c003066e0ce400080bb009e008401985970eda19742038d63005e027c09880071e22335c66a8f090026014c0f187db092234a40048f0b0c0e00fc0a8819d0336012c47d8c4f0c51012e1e486a9026209b442a87df014623ac2ba944d014e20a42dc8344807f165c354826d101a204442a857511fa513476b8629067e0b7c93d4013809e00843b6859701760004019802f0656004c24880710fb5004e2a28449004d002628280030e7e0adc0038339066e2d8c08f81bd06e61e242a1924901aa378c11d400381760084354804f000200cc01780090026165c3b6803f0096072403680030fb6078c0628fce80db1db42cb86a905c60ddc304948b0c2a216447d8915100e18a436a87a30ba600444b74003800600fc000802101761aa402780130eda07247e740038002008424e8491007e00cc05d86a9009e004c3b6804b0392358c004832b06720cdc0628baf00060bb426180f511ce098c0e993c327ee13bc2bc8427275e03ec1508d8903821a7c7e1404b80da012a04fc76d0b2e128c0fa87da80db013c01080130eda02ec35481c90001012e81f803f809e0084009876d0b2e002405d86a9000200cc017832b067216b4a5884c309221f6c36c81f5122a2154a45960f0669004e00480430042013c0008033005e02ec0038339002616b4261804b06ee3fec2c99561007e23c47fb404b802652c424880bb0042013c0008033005e04c4003948b10ba20540ac81f5007f583c8344013804202ec0008013007e522c6a0885c807f02ec01086a9009e00040e4839b1115004e00383390b96002405d80210d5209b40008337223601b4a45885d10b6004c7c982c3007e027c058804b1c3e43f430085b5079215da04fc001006600bc05d813104da001c88283cb0fda01440298fc5029e43f201fc3370672001c161802100023e4c24880bb00da522c42e88a10066004404d809f040600fc87e85b5232625bc30084172842441201fc0070656012c26c910512c202a41c5803e813f010c05f809e8027000401080bb001201b4a458855000e0ce42e5804f002600ca04fd16f01cd01b602780bb000e0dd41bb803f80063fd2009c043017e1aa40178131101a24540ac86d903c60e8c0628ff500da45bc974400981760084354804f000200cc017813104da001c19c80090b96004c01f81f102f6446c04f80cd02b23fd440687e1018e43f41e480530b6a464c6a188eb0866105c8b99104818f000402781f1006600bc05d813102b2203c3fa8021058a0cfc00383bb22123f1408780511205027e0038013000202ec019804f0042002419c85cb02f600fc0f8802f026209b419b8f930586027c0c090fd0096136488283cb22120ef40878fc5018e0144a3441818b9600fc0bd8f930586027c24e911b1bee37d40f8802f026209b41e4805307261fb43f187e910ba226c409944d2916464c0a891090e0606141bc8439033a524204fc34d013e0efc882417b807e07c409880cf894a2b7a01fc6a9005e04c47948f15094a00fc56f83df039207ac446876903fa0f9a009c04f00421db400383390012172c05d8001066e004c0bd81f105ce033c1d483dd178a443c60e8ff3077e440a0bdc76d0d5207247894013809e00843b68007067200242e580bb0d5200cc0008337002605ec0e48edb0926060453883771e1612442518d2907e2) (ReplayFast.packedGroup 6 0x4f141fc81c68623301412f822b1726015408e8309110e239418a9213188508ae602822b062a03aa115c11d04be02545c98c0501fa08aca668adc8457015418482470fa608ac0fb81c686131f4c1a783c11565071e9e283e9089e471c07d80951106221c46488e5258222f461d8c3904c600ac542842506fe035c0e38979179108ae02a82470c9a19c418a80f529e21a2a08ec19d062204744ea8145176603d4338878c823b08ac0ce811d062230145c9825f01ea2ecc5838ca90f1a30e498193c511060fa4464837f22562f22115c4eb0621047608e819d980a03ac61e411d84c60c443eb8051012a03d409180d117661e3418480fb0ce24f140fb83f7033a08ac69b811c86230154602825f048e03d42368c4109ee25c4184c0f51766471c3c6429780da049a12fc0f5187d091e12f8257156101466028bb304de000404a80fb053e042c742824706123e9c23c94b100a2407c14b9010848f025414494cf270e403c1238310862b03d43c64311959e0e744ae430f93ba18d42c6898d0c3d0c362c38e68807f00fc5f34221807e0882185c03f2a3506a601f81a8860b00fc1fe42fd807e24ba17cc03f0c190bbe01f88da85cb00fc49942dd807e21e2043c03f010d08a601f822885b700fc64c40ef807e03ba151c03f05450b6601f843e85ab00fc45b42d3807e456a166c03f0dc10b1601f8b68858700fc8e842bb807e482a15bc03f0eb90ad601f87ba856300fc18542a7807e3c8a150c03f1b110a0e01f86bc84ff00fc8b1426d807e356a134c03f08f5093601f8618849300fc2144243807e119a11dc03f0e8d08d601f84fe846700fc158422b807e289a113c03f1c61087e01f9124843b00fc8a54219807e37320fec03f0cd107ee01f856883eb00fc23441f3807e24c20f5c03f119907a601f881883cf00fc3f841d9807e1e5a0ebc03f0ec9072e01f86b2838f00fc64441c5807e1c9a0e0c03f128906f601f855a837700fc28141b1807e133a0d3c03f08e5068e01f843c833f00fc124419d807e41120cdc45b2601061601f91228303074c10f417b85b62cca049c3990125059615581d682af095c9b5409395962dfc049414f8c8613da0a3c2bd01b60b7c1418b67175e00f48088f45203a3a147d39021203e3f2c2db84a50961051601f873882872a6c03a8b46827f184c23c80570c91047ea88871f06261b1c03841098dc61bcc2c640e7807e098469540dfa4fe27ba03ec7d926c1017e02b8242807b047c0a2811f053e013401e805f2762015403e8e0500ae405c059c6990db501f608f840f023e00f414f804d00be020c03e817b2762015405991e5021213cc0f490168167047c01e829f009a017c041807d02f64ec402a955b016600a40a384f31982405c34c81e8816700fc02680b701fe34d203ec03f034e06c40af92b50166494a02fc11f081e00fc0a7805f027e050c14f811f066201340dd803d04f615ec0d680e7021256cc02a807d06ea483c3cb8cf901be016c34a407d829e017c09f8143053e047c198804d037600f413d857b035a039c2be95b300fa4c440d18d45201d04262488711122101f601f829f023e01340dd85cb00aa505c1948be71222008c084840909e601f40ab82e482870a7c08f804d029e017c0da817a827f00fc02f814f023e00f414f804d00aa04fc064817b010605940dd81ad0f2e24c40a1802882cb01345b385cb00aa03242048157809a020c0cc845d0256051c488901124be3d1209fc14f053e047c026900f007a04fc0da808302ae009a09fc11f007a053c02f829f009a06d40bd8055063e020c02b82cd0051017e2d5805f02ca0a7c08f813f0099059608f8409053e047c0268055007a38140a781650b560ccc02f86f500ae020c0c0901709da49845e682f5044e06140c38a692c0d0616590879105e906060c0811f053e017c2d58165029e013402a87ad0f5e1d642c685cf07ee270a0c0c29f023e013401e8185043d017e14f811f009a053c199900f007a381419d81650b0e1ad435b86df0dca1b8c0c0805f19c606160418cac80bf013413f826124ba085416e805f05e9060601e804d17120e2413f826124ba061c50d417b853e047c0268199204240447a28dcf1ff9059608f803d053e013402a869900ae56ca0acc03f1a5d055e13089e0829f047c0a2c29f19a1047e000955882374f14595830481ef19949e28d7e81e3348c5aa40e98fae44ac2f38c4d13d1039e01f82d8819b18f42f940c7933e1712062ce6d172502ee01f80bb0002010c4cd823f047205142d580f9023603ec07b823100aa38148b5944709660314b0384db018e1be4048877b1841031e3758542818b00fc25984830a0e13dc11a87331a66087205dc0010086266c09d80f902c202ec176816500e502ee021899b02c2563a036c06d0145029e15691c881470004807406d80da0b7c02180fb0002266c051808f811e407a051c2391bfa0c6c52c406d85be03ec07b823900da49440009222811f0b8c7e5407180020cf2036c03f0086266c0a380f701f2349416f8333023603f407d823f046208e407a807100da47244738cf905aa1034488808f0146344c05391dd1cc5029e16f853f0431028e16f809fa5d2398a047c04305be0ccc07b80f91a4a266c0a38071023601b411f823119f2103407d82d501fa132401f82df22d614f42a091dd193e)) (q (ReplayFast.packedGroup 6 0xfc040c5ab0dc6269a032c7a70f6a00fc036875f00ca16ac8bd91cb0dc61bd41999135040609244c689650166416c82e8fd3209a40a480192190cd50196040917b29620192041ccc1107502062a0917a80cb01b4059853f0f6a1e9c124875f03c603e201cc9a9004200fc01c851d04c20cec738809916c64a8c0e88081155e0aa470988612be22e5a01cc02100da325c6db803900022ebc15689b101620c9201cc36d008601b40108e0f04c200e401f8c970ef61e04a6480e3016216ac371830f2c1900860108001031d008603280d5098e00fc036875f03c609840b4925d0042106417a8b63254650242d586e31bba21348b486db01f1008627a816904c2497406e80210116020c4ed408b92ee098401f8211033e14fc2a08781238a09b421585810b0e0404199818709b61c5a010c03f00ca0bb42d5806d04c205a492e80dd12ee035426382df0ebe02ec2c180c70422067c3c0802113c6250c04585c7054d031e06e89db04c205a492e80838002020c71b40bb8176042401f40bb807e019417685ab00da09840b4925d01ba25dc26382df0ebe16042c3874d065e2a3430f917b134e080c15081f30117041444e403f807e09bc06f80ef0416000405d8865017603bc0b6816902c2037c103820b0a7e000401f806d011633ec08180c701d2079c38482d504ea50cc0f086db127d022e06f87830efa03ec07781690402081c2a0853f0116000401f82ff0c7218cc98d945b09ee08cc4db898311e64fdc01682d7051502ee077816901be000401f806d01ae1e0c05d82ff2636152c51240bb81be01b401f800101de082c0b480d707aa09d41989433278602ea06bc0d707aa068451240fb847a03be03680ef01be1504a5880710a16244428e8b4d240d03be01f87d9265a00fc000827501be1504a58875f13061a84808902103923d1206fc0df0f1d039e692843a81bf037c000803f00da03ba06fc35d007d022e04580fb04c2039c01f82712af2037c0e7815d0421022e07380ff01161e3a07fc0fb04c2039c0e9936905a227e41089139132d022e096808b01ce55e2045c0fb04c2039c000803f00da3e248ae8287047208fc07f87a9222a083c0458158825b03ec13080e70c26386491440fb81ce55e4073803f01f604b42f191a8825b039c000818f01f61f644fc803f05fe0c847c48289046a13da07dc00101ce00fc036878f01df219c08185fd1ab1039e01f80fb01ce5284aa640e7807e09bc073844f00da00fc07d86db0a821d7c0f194b101de09d407c84d72866457207dc7d9265d03e682690292072417477182e7114903be0218db703b62ebc4a9954d22b9039e29f8cc925be25d206bc5fb0be5034633f8031086d03361ea8a24815707f414d4039ac2e062c01c822880cb01b402b403f807e0004032818f02d228fa032c001007e01940b482610419019603280ab02da0334ad985f2819b02ac0b695b30002019401f8e0110ca308c80e40ab8002013401f806d042a01c4181851d0a821b0c90489111aee297a032c001007e02ac02680650fb210348f685a11bc600b400a86330d2225fc0c24065800200fc0558065114e4bfc3c7853f0b7e000401f809900e21b0c0a6840723d502ae0b48d4f155d0196036859d0612040a01fc043000201b4064806500da01c45b3878f25fe55345d782030412142ca58936901560ad48ae803f0fb21f5c10e812d007a332a055cb6725fe52c4038878f0a1614fc03680650ebe078c11f80ab04520b7c06a818f019a172c0cc8c8b00b600a409580d11bfe10c444e40d1807a385c81c891102a5019603680d1047208c411f804300ca035c0388211063608a42a094b10202254c06a81bd222e051a06bc0ab04162b4443380631395019602180d1015608c411c806d00ca082c0b0832d139e219c08080ee80cb0da41b3804301a202ac118823900e2084418d853f0a8200a403287be81a3010c06b800101f2039c068819501f6082c2a0807109ee09ec2d08357050103ee0ca878f2af2219caaa817109ee1f5c6268243050103e60c780dd01cf062c07340d7832203461508b670f1d033e24b8dbd2ba901b603687c6817724fc32b8b7280db01b405d825f0f1e01b42a094b0817701b406b831080db0bc406d812701ae266c11c806d26d203e4067833b047e02ec1998148819f40e409580d101ae078c0678f4f0416058c692813d0cae05045f640cfa0be166c067406d824e03ec11c80d705e2036c18f899b0ebe11e45e1940522e601b42bd93c30276344c2a091350e09049e1318095024d0c7e131875a85e3098c3ad82630f8e035c06d80f5012a152c093938700da266c0b0944705e21e14949878d00e2142c4884317a17a431c33f90c482cb0594ae142fd9a1a302a0cbc19705f90c562cf81cb0b19077630881dd29e50c4625e8d1883af49648f485e10fb2261434881d6858b12ec0eb82c52cb6136c28381a286131cac648955703750c163e3805684bf070c9c84253806a48020dec209040606f418242478b3e1cd42ff422b90ce0a0210dd2fb2351071e12d81208103022c04080e681ef101c20680f7083904762e8803c80a32ecc08e8051038e086c07d8055009a5364039c00100e5071e08e80fb00a2015402694d921e504760288b51187a047402a8c051726097c12387d30612221c472822b0622071c1298bbc838f) (q (ReplayFast.packedGroup 6 0x8aa029c04303b900a6156805300be00a403685c30b4217fa036c0670b8617ec8d3829a805301b401480670b8617f414d835300e1017e02f80670b860ab414d818d0b860a6c98585a104ee3d4427885fe80db1034033806d032a3662036c0671b32167c8bb835300da0ab40098735046d01b611f822f038201ec2cf873106a600a40299177046e1a4c27b84b900d901ee1ac81a30b860c5430d8067047e0ab404c405f8052019c8bb823f045e170c02f85fb053606541a980a71e8a3ff409885fb2412404476e8f4500f640840e08cc12486403a02fc02900ce16846cc823706a61cd4038402980ce45dc11f85c3055a4c2c14d802925c20b2c4534029808e45dc0338053026e0ab42e1829b06a64c2c01485a1063213c445382c91dca0c1417a40538b860ab4318402f95362aa45068ce9153d008638c8d6f05661b3c61b845718b5007602984b70956100c20683e507c6007493895270cca08e401089270d3100868a780f519d645e41dc92fb00ae390200ec403095612dc029840d005e014c20686990806000c25e84ab097e12dc029840f081a007407a8057004203349044021a8b619d401082150a51008658090471fae1184827401d87c603d402f8699027e015c06687d91c564cc44259349003a1d44010803c80d30e3c616405faa4e273407f4053896e12ac25e8403008a1b6c1f283e3278a014c07480ad2812112c0088bb1064e1dd2029c05f0806011400186db00a60bd202fc403008a1b6c0298003023621841ea405380ae07e44c7844a808b000c2078122805f1a644b485130a2e08e49388df88007103cb0781210002103402280bf080601a434c89690c4216949c8964f096a017c02b9561092213cca9380e501c6078c00b809b1e8a531c05e84470f8231cc0768fe1216e3a8c85d826b00a600bc00140ed957e04145c84069824204b4622840303ca02c411e85ad2962452403480ed07a20c32096c121000201141888403047a16b419e8323138504860968001008a0c442068403047a583c8a48e23270e04843c780f50a520c5c6c6412d808a0c440df41218a2e14543d780b107d601a2082cd4525ed040671595271c2d03fea0480ada7d22f34056851481f7005c29040f981ea56c432340ef804e40b2076d1c50a7a49cc4d383ac81d34f1423f40df8efe068a06ec29f241200b206bc9c7051a0d1a06ad195080217240c440cd8bf6037202ec84101ed0166066805d1612016456080d501ea285406b8a7500ea0954984881b1106353457b40d781aa033402e8b090dfa03d450a8af7161a097409085d10886035406680591582017458486fd01ea285457b8b0d01d6115c582914f0cca46dc44188c9115e4b7412e812105be035c4e683e909a2125423840d78ba200f434c869d273a0a6206acb0f019a017458486fd0e3201645608d69237624ac43e8af712b211ac06a405980ba2c240668af7161a0164587866f09fa035606a8a1480b32bdc066805d16121bf458681131b261f3c8db8883124a1c8c2c98863119203ac14f867501ea28541c7845714ea0164570836b01ad0376190821a80b34f8c1bf85b729b601648b383ee81af015450a80d7161e066cb14802711ba34045db91d3050a0afc9028ad881af033402a8a1504b6062c3e785fb090a2b6407684f301ae115c582866504de2b2c06e87ef22e1037658985f90549035e2b3930111ba009c8e982fa80bb033402e8a15161a2bdc2768a7518fe19bc4578457161e2c141fa952701ba035c57040dd87ea199438a8e1109d2149c578850d0fb2068a06bc05d142a2c3457b80cd09da29d48db8883124a22bc0be871f2c6e128c2748b0680bb035c06680f5161e1f2c02a8a751c36382c57b809100b9035e02a8a75019a2c3463f8af681ab015453a40cd81aa2c3457b80eb15ee2c4453a80cd161e2c3470d845b142a13c42758b0716121f441a78883115e134c57883e901220faa06ac4f51621033658880cd160a0f3c0668b0515ee03d45868b110bee15fc02b8acb0e0e2c4c1cf8b8d09e217e2066c0f5142a2c3422b915680bb095ca8a888711ca2c3496084fd0bf213a4584405b836a016c02e82c2818f2ca414a40bb8f4e1ed40f5925881334574985408b8642531a041d5450e450206158827f03d232c426d851080fb14d428b84810f3501b680d9011203e3ff480c8f45201e166409a810c807f116c3e680750fd64f2a01ccacb17262e044d68b968043277414c4019984a00f200bc039004200fc0f18a0706760ce46148e0524121bac37a8333155e595c5b18015002e006427b830327860be43c0877b2576465410f8e13010500e6010803f00da00e43c287790676085402181db0dea0604000833329e64c1c3c2939123420264067901b1a2e40545fc901880cb255c477403980ca01f401f86eb0102008401c808a81030204000806d1bdd02ce000901681030204b2b803e8103257c01c803f01021bac00088650042022e03680cc810301b401f80210ef6082401c80650f0236dc0408baf0de6325c0d1804313620564a798a3d09ca342c7bd4081807e1bcc03680211b6e325c03287810ef6068c0e5853f007247745d793691a16187c18787b902f6065a032c039004200fc03680650b3e16f437186eb137a02042c686170db63f4c814905d05c62892032c08b00c902666db92ba8117) (ReplayFast.packedGroup 6 0x38c0498049007235f4323805f0676024c08140e985560312066c4f10982040a049c0c50556031402485fb067609d407188010662268c064826f0cea033414f8969265a0e243ec80930521038e02480cd018a0a7c20880fb0cea0aac06490631db9012602480cd897e501a05bc0b702ca212a05bc1650c260b5c05b87af06620e2a062c3b72b85020e2d18e410c920b946a3406584962e6a027c17f009d00beacc86850e261c3c167402581062ab45538a9b004a01649e69516804b2a9c0328025005e03ca012ca9b004a24ec553402f81062ab454d802f073e2a1c03288bb190100be012802f057e2a6c5538083155a019455493c725524bc44408a0d01e6212413180fd024a02fc06d8a870c4a0ba2012c083155a019455480250c4a2a1c3b88aa714c2075428e846f01d100960178a9b154e020c55680651552033450680c5073e0e5407f8a87152e02fc1638025151d031603280c5019b098c0718a9b154e020c556852b15420334980402f805e03fc082826301da00bc54d8aa700ca2aa42c5938f153d0416076879f15362a9c0418aad00ca2aa45068c81020a4aa4577858b073e0e5432a8a9f150e2a5c9cd8a8e820b00bc07fc083155a2a9c2958aa10a3a4d2a076c06501da341c05940ed805e03b4131938e81db020c556806515362a9c6408a8301d30194062ca0d15522a6c0cd8aa6805f2a6c0328aa901062ab43e280bf01d2189454380db141a320401780ed264a0312076c0bf01d2020c55680651552189454380db005e28345538771022e0312017ca0d154e020c556806515522a7c01793750ee2192a074c0bf0f3e2a6c5538083155a019455480e9153e341c329858b24ea2e142958a0d019a2a82074c0bf0f3e2a6c5538083155a019455492df151e009450680db150e0e7c4239533152e220448c8bb928b22a92071caa700ca1d6c07940df852e048a066c083155a0e7c1ca83a1150e2a5c02c817114b9031696f8a8e81070314543806515522a6c5538083141a005c02c839d0335020e0418aab002e016455380c5150e2a6c0328aa92542221c4728b6d15420e7408a8b8d26022a9428e80f30e9e03145438a9b00ca2aa400b80592542220c46480831556033404893a71c1607dc1f5842515460fa40b984d108ca007426440cd818a2a1c54d86f515422a9c941806c818b03143638065155209bc540808315562a6c3cf8db2818b05dc54d878f0a3a22bc5534083802e1bac06281770105031654d8aa700b22a1c27892831541020e3eb84f1140501f604f804880cb2a6c55387d500fa03d450691b7110e2394abe8a9f0cca3db45538a9b236e221c47280f5141a1f54abe8a9f115e14744418925155a4f34530852b03aa2a848e180650d8e03142bf8aab09d24f445514065954e2a6c457851d236e221c47280f5141a1f54abe93cd155a14ac550809f2a32220c49288c910fe0ebc27884e915562a8c62986fd0ec6020c03285b102e21bf4264808908ca3d1426884d502aa060c67b880c818b015c720812880fb17dc54d8aa70faa03d450691b7110e239403e957d153d01f654d85fb01ea28345538aab236e220c49285d10bc217b402e80c52c2a22bc03e86c70a3a1e1a062caab0fb201f65538a9b010622bc37e851d279a298455181d500f902ee4d383ea815b3efc45e40a7802e093c02c409f8166027600e94b08137104414e40878bc22e1a03dc0f50ba217dcad385dc80db005c02c405b9062272422840538896004409d8774807312ec02d40318ef2037a004c96b00e1001601880050c6e18fc3aa800902ce015415d84f68013015c002c01700da1e1400284f102ce040a002d4b10f0a00e40298eff00623bf42c9806d0ebe3bdc0048efb0d4e126403d81030e321b4c5318545122a001427c847480f7164c04a86511c99002602980391dee01b401887830f0a002403d810280133bd477f85c52c860b142458f451dde00dc004407b8072014c77a847900c33dfc013405380da33ec01887830f0a03940e1825f1bbe015404a80532462590c70440538f0a03940e1806d19224f242a285a70086014c76840398f0a01b43c180310072590c00b810302ce33ec04c807b05ee0144030809500aa02fc982809b03f2263c043409b9c1232f204cc095042e0fd4ae5407b802e1e140368783006200e4b21810302ce018423c877d08fa19cc0f384db0e2a01ec6e181f9197a1e3480b407b845a08e415a807080c3059c3be854500aa1e0c6be88a30122382c162942d008e018201cc01700f61e1401885c50f061d7c04c9487058a00e485690a50e5e42843538035013900e63c18785006201ec2e284f101320b140a5870b00da147401c80c509ea026c56583d5172e07bc2b088e110362dbc543409b80b2030c5268a53141a29440bf8bfc8073521c05f878508f200e40b782e119523f7c24c8fe281331e1438c875f1e8a374c04c81f100b102668569035214101ee03687850206059c02a84f680db03d43c2877d24b6005c072863300da199c8078edd00b2009c0f8940b06623d12036c0310f061a72018c7830efa1e143af81c500da103492d8633130a10440eb86a11d0a404481090190062126404e406d8f0a01b408180170f0601b43be81c5258611e420387850aa60ab4139809f0f8d01b63be81450122015c05d4039802e059c01c405f8dd2)))) (q (q (ReplayFast.packedGroup 6 0x1ae44898873277248940324051807617ec05987350d8e17449e08721125621f41ad9615236e294201dc0b3080e1cd42cf86c70ba200ec07a80552aba0fac0378530807700042088e8500a202cc39a86c70ba2015c03d803b0db501ee208840d0ba203dc01685dd157e00a403d96152bde044c5284057804a1e7c02b80750286569c5ac405794aa569c5204051800202cc39a86c70ba2147402b80f701ea01442ee406f8f3e569cad74051898a585455f403f844606c2010c02b04de0082015c03f00562d34015803f056619946028c3d0faa292c12d809f004217ec5c9807d02b625a43ec8c432a66221c47292c100a214740568525187234ec9d384ed090602147044051800200842fd805108163102028c02b1496096c000809f004217ec01f8d4d1106218c18e8025012e0d2413e93e317921ddc0729214805700ac07a803f00a203ec0488e0b0f19014601580f5187e2e4c0378059007e1f1c60292a1110a24340288655012a1a1c2e880e307ea1e32015c0f5187e2e4c0378059007e1f1c60292a11102212444189250056310465480bf0f9630e4aa0867f05d501be01880951726098c06f402b812a03d401f80210f1a02e403780950056098c07e8021180a17f402a802501ea30fc6e9841309d60fa41fc8c39150a1edc5e4842306fd02e60108c0501ea30f42fe8c3f012a2e4c02c8ca92542220c4648dd3082613ac1f48b8d18720dfc5e4912b015901be39b8212807f30145c986ed002e310c1cf928a804300fc026806f0042301461e91b71106206c742802506d2055c5e4406f980a00845a8803f004a01d45258c3d01ea30fc018805100de11ac442890d017200f408e85e50be21a343c69571270e0c2c02c9519115e310c28e86eb19f902e65a8803f004a01d452580f5187e11ac43f91d300a20bdc61e806f04fa20c433d8c2b07d655c49c3830b00b254640488c42807f13d4010c19d007e008403ec0f5056619948c0805d0d3900fe6208c3f1a3a1f2c01f8b4d0f1a01f46369571270e0c2c04890f2807f30fc68e8b51187a00fc02a8c3280432d440108c3f1a3a02e4067803f987a3104012803f04b20c1c06b8a4a8173008468e87a70f82310403ecb4d0f1a01541f5802507d20fd42538c3880431f045a880f50fb2292c61e8c0504b646dc44388e501d60acc05c804d004a01d49608e850a3a149403e93a900421a6205cc7a701ea1f6461e8c051496096c5a891b7110e239407582b303ee1f0427692c121e602e429282610d3202f401e81d5018a01f472082db051e031a067cc0518821f3c02a8a4b04b60f0c44388e5187a2d34a9440bd803e1a6202dc29500c6016a019c81702aa00dc01980cf0936401401b8817006602f40aa849102a204ac06784a5201a401c95d8ca309d616ac57e853f00b1033e199881702aa12940009020817b12840aa40999892293422d8c4680ef01dc74740798af6161c3088bb080af12e42cf82ef01fd00ee27684f309ea103405c8099007657fc35b80ce807713d427984ed017202642be858700aa101c2068411036e00ec02b80790c91026627684f3081a026491b833b028102e602a85d11496310461c86fd038e301204cc407081a1044aff859f1cd20004645403b833205a401d81b720264044742901f1aee2502010c021011317ec00080f68043333416085f70bda008434d824d0492260c05c91c32c12145a010c0250bee03d42ee85fb081a10443ec80bd157e01ec363802101123a14b118c5501e1003e8fa8897100a07c45ec800f15bd00c602280990062025407a841301de03e4151877f0ef218dc0fd810881f303bc04c80450062025420982cd01f103be04c80f5008a00c404a84130b46015413486470476555c0fa84df0dea13da04cc0990b4e11e407a8115269a02541799305071a50540778b611b8e32c408240ef8132169c23c80f5022a4d3404a82f3260a0e3408d941518ee048423780ad01dd04862a189892b0d046e2758099022a03d42d395fb0c82183ca0a934d012a11e43ee81a305e64c1427484db071a4ddc28d846f020904560bb8099813203d40e68646813300c400080f50132191c002822a8133000407a864719f6001402a84f70062026404a80b30f1a027c70483508063000401840d78caa0142018c245022a02442ce80310bca05143d681ba8063045401886f500f100c608a8031000a219a018c7c702360454048803101ae11e40e1809500aa101c27b8055002e55c4273827315c65734038411b88f203d490f8407237e398a06bc0f5190a035c08a809500aa046c3d28121032a309c0e184f682430ab41b0411b8bd2035c08a80050b3a450206bc1150122167402a80f50efe1bd43bc82d301ae13da08ac0f5048a191a082c52901dd03fe39a8b03048d03eea788b9281e748240168aed1b0247b2076c4f116b103a6918848b0d59038e0018412819b160450f40b78db602ca02ec5fb00b9024e2d08236809312b4024405f831606ba024c23f044100ee02081a8807300e427884c1012500e61db8039007606d4024801702ea04e413240498092104402f809308161482049c039076e1044309810312d20594198940b2691017e01c83b7016e020a01cc3b701d2024c0718049007606d4062827502ca0ae419d80390a9e033408185c507a6099c10c82af05b100e606282b9036a) (ReplayFast.packedGroup 6 0x22402e4013866e1044206802d002a004c6668040802717ec208840d005a09f407b85f70116174405980130f3e019a009c40d002a17ec208802d0bda178401d80b3002600a43d287d90156485403180992c4600ba014c5fb011617842f68411081a00b40098087080e020401440138026260a040c13d058a0202014c02902f1021e2fb84f6802b022c42985fb08221034016827d01ee17842fb85d1016600540338d7d23560a62033c14b09d200940438095012e02743e78075196d0056206808b0bf603dc208802d080e17842fb814b0ba202cc3e087a50f4e02ac00a80671d5e139c0128087012a17d404e40ab85320a6c4538047133a008c07340418082170c2fd820503fe00a405581d903fa039a009cb6b00260d4ca77409980520ada045c03b081a17ec2088169036e13b4279802d0b8605ac0af8987044e02640458f91004e02b4853409983be4b1ca3085470282008200cc019013102ee00c80f08173006406440b780320aca05ac01907a902be00c91d6814f0064081409d80322c5204dc0192201025e00c85dc812b0064715409180321b6a047c0191c2d021e00c8abe810700645d7407d8032509203cc019157101be00c80e080d3006407240598032299a02ac0191499014600c8a52808b006451d403180322902017c01914ad00ae05b801980020114018802b00320ab4808802b053e02547d3901f00fa3a1200cca7b003203d45cc802b01660a7c04a808301be403c1d1839f04c62bfa015c01900f20254091805101ea00bc5ab8019012a02cc02a8bb501c60fd402c802516622d545a98b47250613f4076802a80a3049c01780b301ea03f45da402f807a00c4059802f203e156400c920901660254085841300d6173409190111d0a403c0478043015e368c04b8433251d00be80f80f5003228dc5cc401980321f1c06d802f04de02cc07a8e1b176a56bc02a8d0704ae0fec1e18883124a3634028802109e213a429880b90bae55044ef4051935a2cb200cc095024600bc02888bb012a015406c801907ea382c07187b509d2103401d854d00de3da40104019805e22ec04a806904de038c93482ed003101a6017805101ea101c1f5826f2a9d014627888bb010d00be04a812301a603640488c0b00aa063c02c8031029a31640d5887f10d2220c4928863103600943af82df012a01440018bcf12f201a40178313004e2fc474390ab21420d0c1be4091812200c40a68055031e016401280b301ea026cad78c0d181e382c1f587d1180e0fa4253826f0bae2d1a04dc8af135a14743558020812f0a6c38a89988117022c00e897a8117007401d89bd22e1020e808901d203e0344742407d8216354203cc5a12aed01a68ca814f06bd017600e86988073007498b40358c8e00762d380b3003e017401a8007003a13cc066901301ea13c42ee8abf09d2005c33a86492c8a18447e59015086a00942308069186100d62d3801f003a005c72094c7000e06ccb22898316f200d42fd8411013600a40d38d3d2bde274a01ac0b300ba00d404f80cd01ea001c20982b3007222a201ac01f003a005ca6385a31306020a00ec09f006a1a4403c80cd0826032c04b801c80f3007c00387070e89007607a80b3019a00d4348841300721e9c00e807d003e198407284f700f2531c0458d6b014d022e48887252bfd01e607a80b3019a00d4348841300721e9c00e807d14424a5c66d401d803e1a4405980cd003a032c04580ce806b007c07a80e50166033433a800700f20a7c2fd809d003a00d204ec079265a1f6400380878a9a02b480d40798166033403c809d019501e600f80871c82531c0628079000e16744fd80f2810f007c00387d90c661a74063808680f3007c07a80e5000e08e411880790fb202d434e932d0bc2026c2a882dc816b001c02e80b5003e02cc06680f50d22198c33395a3017618e406680f5000e0a7c19092bd082600e405e40cf8b4e260a03cc01f1c82017405a80f501ca02cc066800700f202ee0628231047203d433a810101ba0b6c18090131f96405490a846080f3017405a8239000e17ec4b486cd0a32148a02ec01f019a199403c805d0d3a1f6479040359dba404401a80ba819b007c0598007019e39040668409080600b403580d701de1474a638d3f252e4a3c2708d7901ea0acc488811101f103be06794c7000e033406b8e410812100c016806b1a7e4a5c6bc80f50166050415940d78812100ca9a802c819b1024067800708060fd401680cd184a169c09f40cd81ae1e940038403005a0fdc1fa801f019e169c09f864911860334077942a81f335dc26240ef84e6264206bc4072419033e00386390fb218cc20180cf0cca1024016806b1a3e4c6c0c240cf8806001c06784090059033e31987d90c7201ac68f928f0466138433388311042567a065c0c50825031e2fd88a7050502f633a8a310177404c80e8d67202102e662b8c4716aa31643e99542810b491c065407b8002407a037c1752b9a13ec27b4065826a07b202bcb45115a480a028c25702fa4dc408f400f8b32003a01dc05100aa00ec2fd80b3080e1cd42cf86c70ba21e7c02b8c0f181656bc39083eb017624a435b86b911ca158c439851d181614bc27182fc80af014402a879f007617ec05984070e6a167c36385d108da569c4438c5d0a62316447283eb017603f4944864d0d6e)) (q (ReplayFast.packedGroup 5 0x4c01b849107c2223444c88971fba182400390550152107c219802a800f147402180bf082a02c4284806318e6078c0148033072a066400340358b3200d201cc00120220bcc03d80a30eda0b7c2c48571039100b603d802d0ae218247e78fdd1fae00dc5ea402d818201ec248802d2086166401b8035a3320f82016c07b0b120cac8084027802a02e40384025a036403c7a28ffd202204c401a401580120ce42d582f301721bbc03d8afd097212f48078f452036406480881330069002617682f301720b7c03d80250ebe00247a38fcd0c1252c46ca902280130bb40048025002a005c01340258026009400480b306660bb4048843300020b7c149402580120ccc01082f300f616ac176804301720b7c95f80250672406c31d8f44804b02c428e8543008201bc27c850503c61d040168039004a0ddc022402d805a3f3a022c01317e500e60229000804b0094016803906ee0116802849b1e8500e620a80bf005100b67ea849b1e6100a65f8804500ae045c5f592df175100967e78d611e92400481d90810c120ddc358806504a233b442e885900761f4c40a88bf100e57841aa84770f4619fc05280a1259627f200ccf491e6216641ec91971b4d0056199926c8013008400a94b1002e02e4aff85431a5a004c05c80b3012229b40049136802b008417680b90096283c03089108023004c00a8005017202cc2d0840700760bd400c80930026011c19880910aba004200cc013029613d4275803f0036009400c83fb009d005600280b901661684023840700760cc400a81b910c2019a00ac01301220046008813d00a5004e000805d0822027c016801300ba17440348e85004a006c00a80b30072025405d809700ea46dc3ea8883124a00a4aa0805480d300542fb9508802700b404f8015016613b4279928f016e104c01d80131151018e058806e806303548a6402d813e00b200dc031181601a4059400780c600940188c0b04ba01a40038c03242e064c47194e7181e00c4605806904ba543438e8561181a304428e801b048213c43a7851e800f302c0188025002a3034034806304ba543400388e1044a46e2034d0d9002a02ba033c0b5002a152a01fc0170dd61f5c27880051405006e36e86e7130600fc00d401da46e03a2009c01d00250126117804880c7050c01840418d5e04ba01ac5990219001e22d8118800b001402086f5000a007427880a6800b007c01a8063002e007c0348005000e01b4010852d25063b9c0618030800f005c00f806900c6026c0038edc800b001c0024063803e007405a80b28083007c01a402f88124f12014c40d09d200ec00e8013002a02cc45480b6802b) (q (ReplayFast.packedGroup 4 0xf5c01b8413111e224403587e511fa18b4315856d0bb2176c367829f067600c474983b500550026004809f1dc10026013802d000e002201cc0110002407201bc253123e3922003c005000d00be0138e84803b3d1417a807b201e3b740f8801c804f009c059826f004a019a013c04d003233440598409082202340d68027005e009c01b805b007900de02f8cb306363de200cc019016500d603a80148067352c0384025800200144328083244500767a28ffd0262404401283db003a3302011c4f10041007625c80490d6e2bf42758ca312c20074011884d03e900ae2198da28013043c004400b807a002a009ce85203a404480d8ffd201e041c810400b800202cc15e801300162d9c03f400b80020af40059209002602cc002807b0cfe40fc2cc802a8017000415e80130166000c04f800b0cfe007c03d400b85be004c81f801f001500b604f8e8880573a3c77483911f61002e03d8599016619fc03b8ee908b2002c5ae401380262d5a014c01308d9009e00980908033004c047401780262ada00ac01300b100260098050800f19fc03d40038006010c176801700fa0694039400384de000c00a80a305e601ec004849105da02e416f80071eb21db400c4007802a009c05182f300f6002424882ed05be00b401c8fdd2086182401b8d11006a) (ReplayFast.packedGroup 3 0x250166019c003803b000a001c0008003003e0b7c2068f4500f6404476e900f1152003a003c0050012001c01f801f000213c4001827909d6002c01983330039002e01180068013374c003c005000209bc0018edd203a009c017800905be3d1480781f1013e40440429215000d002627980010006009c0cc801f05be00147a2802f00363b7453d80b31aee008400689ad0029001e3cf801b00520064075807912e200d400b4005847a0004013800500220cec1988012800b12ec0088025000a01ec01380b906620004059800b0072001c2c880210012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34148 : (runProg 6 (evenMask 217) (s34148,get4 s34148 0) p34148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h38 h82 h88 h90 h94 h96 h100 h102 h104 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34148 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3376,(R (R Z7491 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z704,(R Z4716 u112 112),Z704,Z704⟩,⟨Z1817,Z5707,Z1817,Z1817⟩,⟨Z2700,(R Z6576 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z175,Z3615,Z7591,Z175⟩,⟨Z940,(R (R Z4928 u38 38) u102 102),Z940,Z940⟩,⟨Z2121,(R Z5858 u112 112),Z2121,Z2121⟩,⟨Z2873,Z6792,Z2873,Z2873⟩⟩,⟨⟨(R u79 Z341 79),Z3816,Z7744,(R u79 Z341 79)⟩,⟨Z1167,(R Z5146 u96 96),Z1167,Z1167⟩,⟨Z2318,Z6131,Z2318,Z2318⟩,⟨(R u63 Z3036 63),(R Z6982 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4172,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1471,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3215,(R Z7125 u94 94),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3439,(R (R (R Z7511 u24 24) u28 28) u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z731 15),(R (R Z4775 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1896 u38 38),(R (R Z5747 u96 96) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,(R Z6630 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z206 1),Z3649,(R (R Z7633 u28 28) u94 94),(R u1 Z206 1)⟩,⟨Z980,(R (R Z5022 u38 38) u102 102),Z980,Z980⟩,⟨Z2154,(R (R Z5976 u24 24) u88 88),Z2154,Z2154⟩,⟨Z2912,Z6817,Z2912,Z2912⟩⟩,⟨⟨(R Z401 u104 104),Z3858,Z7783,(R Z401 u104 104)⟩,⟨(R u90 Z1268 90),(R Z5187 u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2351,Z6236,Z2351,Z2351⟩,⟨(R (R Z3095 u28 28) u44 44),Z7023,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4348,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1516,Z5405,Z1516,Z1516⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6437,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3247 63),Z7171,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3522,(R (R Z7529 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z752 79),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2001,(R (R Z5800 u38 38) u102 102),Z2001,Z2001⟩,⟨(R Z2800 u102 102),Z6706,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z249,Z3706,(R Z7674 u28 28),Z249⟩,⟨Z1025,(R (R Z5064 u38 38) u102 102),Z1025,Z1025⟩,⟨(R u108 Z2178 108),Z6026,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2956 113),Z6881,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z5251,Z1355,Z1355⟩,⟨Z2393,Z6298,Z2393,Z2393⟩,⟨Z3119,Z7079,Z3119,Z3119⟩⟩,⟨⟨Z612,(R (R (R Z4520 u38 38) u96 96) u102 102),Z612,Z612⟩,⟨(R Z1630 u24 24),(R (R Z5589 u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2623 113),(R Z6490 u28 28),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3264,(R Z7355 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R (R Z7553 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R u79 Z785 79),Z4886,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5816 u38 38) u102 102),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),Z6735,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3760,(R (R Z7712 u94 94) u104 104),(R Z295 u102 102)⟩,⟨Z1084,(R (R Z5118 u38 38) u102 102),Z1084,Z1084⟩,⟨(R u108 Z2224 108),Z6080,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2997,(R (R Z6949 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u90 Z491 90),Z4072,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1392,Z5295,Z1392,Z1392⟩,⟨(R Z2476 u44 44),(R (R Z6361 u24 24) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3182,(R Z7100 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z669,Z4628,Z669,Z669⟩,⟨(R Z1737 u38 38),(R Z5656 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u100 Z2679 100),Z6535,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3318,(R (R Z7427 u28 28) u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3397,(R (R Z7498 u24 24) u88 88),(R u1 Z7 1)⟩,⟨Z712,Z4733,Z712,Z712⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u49 Z2707 49),Z6586,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3619,Z7597,(R u100 Z180 100)⟩,⟨Z950,(R Z4948 u112 112),Z950,Z950⟩,⟨Z2131,Z5890,Z2131,Z2131⟩,⟨(R Z2882 u24 24),(R (R Z6796 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z349,Z3826,(R Z7752 u104 104),Z349⟩,⟨(R Z1176 u88 88),(R (R Z5159 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2329,Z6138,Z2329,Z2329⟩,⟨(R u127 Z3050 127),Z6992,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4208,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1495 u94 94),(R (R Z5369 u96 96) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2535 113),(R (R Z6400 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3225 u94 94),Z7131,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3460,(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z738 15),Z4787,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1918 u102 102),(R Z5752 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2775,Z6659,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z213 1),Z3665,(R (R Z7640 u28 28) u94 94),(R u1 Z213 1)⟩,⟨(R u82 Z998 82),(R (R Z5026 u38 38) u102 102),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u108 Z2163 108),Z5990,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u49 Z2921 49),(R Z6837 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3863,Z7814,(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1287 u81 81),Z5191,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2358,(R Z6248 u28 28),Z2358,Z2358⟩,⟨(R u108 Z3100 108),Z7034,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z595 108),Z4440,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1525 u26 26),(R (R Z5445 u38 38) u102 102),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2575 113),(R Z6454 u28 28),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3251 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3528,(R (R Z7536 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u79 Z757 79),(R (R Z4868 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2022,(R (R Z5804 u38 38) u102 102),Z2022,Z2022⟩,⟨(R Z2804 u102 102),(R (R Z6717 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3719,(R Z7684 u28 28),(R Z270 u38 38)⟩,⟨Z1052,(R Z5077 u96 96),Z1052,Z1052⟩,⟨Z2187,Z6040,Z2187,Z2187⟩,⟨Z2966,Z6888,Z2966,Z2966⟩⟩,⟨⟨Z455,Z3902,Z455,Z455⟩,⟨Z1370,(R Z5261 u96 96),Z1370,Z1370⟩,⟨(R (R Z2398 u102 102) u112 112),Z6328,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3140 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4548 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5618 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6499 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3268 63),(R (R Z7398 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R (R Z7562 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4899 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2095,Z5820,Z2095,Z2095⟩,⟨(R u127 Z2846 127),Z6744,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z299 u102 102),Z3764,(R Z7719 u94 94),(R Z299 u102 102)⟩,⟨(R Z1100 u24 24),(R (R Z5129 u38 38) u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6098,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3003,(R (R Z6956 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u90 Z497 90),Z4100,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1424 90),(R Z5309 u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2509 49),(R (R Z6367 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3190,(R Z7108 u28 28),Z3190,Z3190⟩⟩,⟨⟨Z678,Z4648,Z678,Z678⟩,⟨Z1765,(R Z5662 u96 96),Z1765,Z1765⟩,⟨(R u100 Z2683 100),(R Z6543 u104 104),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3323,(R Z7440 u94 94),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3415,(R (R (R Z7502 u24 24) u28 28) u88 88),(R u1 Z14 1)⟩,⟨(R Z720 u94 94),Z4756,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2732 113),Z6598,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z184,Z3635,(R Z7612 u104 104),Z184⟩,⟨Z961,(R Z4962 u112 112),Z961,Z961⟩,⟨Z2136,(R Z5926 u104 104),Z2136,Z2136⟩,⟨Z2886,(R (R Z6804 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z371,Z3831,Z7757,Z371⟩,⟨Z1181,(R (R Z5163 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2340,Z6146,Z2340,Z2340⟩,⟨(R u127 Z3061 127),Z6997,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4268,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1502,(R (R Z5382 u38 38) u102 102),Z1502,Z1502⟩,⟨(R u49 Z2542 49),(R Z6407 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3229 u94 94),Z7136,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u1 Z39 1)⟩,⟨(R u79 Z744 79),Z4796,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,(R (R (R Z5792 u38 38) u102 102) u112 112),Z1923,Z1923⟩,⟨(R Z2779 u38 38),Z6668,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3689,(R Z7646 u28 28),(R u65 Z227 65)⟩,⟨Z1005,(R Z5038 u112 112),Z1005,Z1005⟩,⟨Z2167,Z5996,Z2167,Z2167⟩,⟨(R u49 Z2932 49),Z6844,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,Z7852,(R u1 Z414 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5199 u38 38) u102 102),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2367,(R Z6268 u104 104),Z2367,Z2367⟩,⟨Z3108,(R (R Z7068 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z602,Z4468,Z602,Z602⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5473 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6462 u28 28),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3255 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3539,(R (R Z7543 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u15 Z761 15),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2028 u104 104),(R (R Z5808 u38 38) u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2811 63),Z6721,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z275,Z3737,(R Z7691 u94 94),Z275⟩,⟨Z1063,Z5082,Z1063,Z1063⟩,⟨(R Z2210 u44 44),(R Z6054 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2979,Z6895,Z2979,Z2979⟩⟩,⟨⟨(R Z480 u26 26),Z4024,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1377,(R (R Z5278 u38 38) u102 102),Z1377,Z1377⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6350 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3154 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4604 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5622 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R Z6511 u94 94),Z2647,Z2647⟩,⟨(R u63 Z3272 63),(R (R Z7403 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z146,Z3595,(R (R Z7566 u24 24) u88 88),Z146⟩,⟨(R u82 Z902 82),Z4909,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z2105,(R Z5834 u112 112),Z2105,Z2105⟩,⟨(R u127 Z2852 127),(R Z6768 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3773,(R Z7730 u94 94),(R u15 Z315 15)⟩,⟨Z1112,Z5135,Z1112,Z1112⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z6114 u24 24) u88 88),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3008,Z6962,Z3008,Z3008⟩⟩,⟨⟨(R u90 Z504 90),Z4124,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1436 90),(R Z5352 u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2518 49),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3197,(R Z7115 u28 28),Z3197,Z3197⟩⟩,⟨⟨Z688,(R Z4680 u112 112),Z688,Z688⟩,⟨(R Z1789 u36 36),(R (R (R Z5676 u38 38) u102 102) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2687 100),Z6558,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3327,Z7449,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,(R (R (R Z7506 u24 24) u28 28) u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z726 15),(R Z4764 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1891,(R (R Z5734 u96 96) u112 112),Z1891,Z1891⟩,⟨(R u113 Z2743 113),Z6619,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z188,Z3642,Z7621,Z188⟩,⟨(R Z966 u81 81),(R Z4998 u112 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2144,Z5960,Z2144,Z2144⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6811 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z378 u24 24),Z3847,Z7765,(R Z378 u24 24)⟩,⟨(R u90 Z1262 90),(R Z5174 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2345,Z6159,Z2345,Z2345⟩,⟨Z3071,Z7001,Z3071,Z3071⟩⟩,⟨⟨Z565,Z4296,Z565,Z565⟩,⟨Z1509,(R (R Z5387 u38 38) u102 102),Z1509,Z1509⟩,⟨(R u49 Z2547 49),Z6418,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3237 63),Z7159,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3514,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u65 Z62 65)⟩,⟨(R u79 Z748 79),(R Z4838 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1984,(R (R Z5796 u38 38) u102 102),Z1984,Z1984⟩,⟨Z2790,Z6695,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z238 65),Z3697,(R (R Z7660 u28 28) u104 104),(R u65 Z238 65)⟩,⟨(R u82 Z1012 82),(R Z5052 u112 112),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u108 Z2174 108),Z6015,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2947 113),Z6870,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3879,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5206,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R Z2374 u38 38),Z6288,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u108 Z3114 108),Z7074,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z608,Z4492,Z608,Z608⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5479 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2608 49),(R Z6482 u28 28),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3259 127),(R (R Z7332 u28 28) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3557,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u1 Z104 1)⟩,⟨(R u15 Z765 15),Z4876,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2040,(R (R (R Z5812 u38 38) u102 102) u112 112),Z2040,Z2040⟩,⟨(R u63 Z2823 63),Z6729,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z285,Z3747,(R Z7697 u94 94),Z285⟩,⟨(R Z1072 u81 81),(R (R Z5093 u38 38) u102 102),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u108 Z2217 108),Z6064,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2990 u26 26),(R (R Z6932 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),Z4044,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1387,(R (R Z5283 u38 38) u102 102),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6356 u24 24) u28 28) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3165 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4616 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5643 u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2668 u36 36),(R Z6527 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u127 Z3292 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3602,(R Z7584 u94 94),(R Z164 u36 36)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z4917 u112 112),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2110,Z5844,Z2110,Z2110⟩,⟨Z2862,Z6787,Z2862,Z2862⟩⟩,⟨⟨(R u79 Z331 79),Z3799,Z7735,(R u79 Z331 79)⟩,⟨Z1148,(R Z5140 u96 96),Z1148,Z1148⟩,⟨Z2295,(R Z6124 u28 28),Z2295,Z2295⟩,⟨Z3012,(R (R Z6975 u28 28) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4156 u38 38) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1453,(R Z5359 u112 112),Z1453,Z1453⟩,⟨(R u113 Z2525 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3208,(R Z7120 u94 94),Z3208,Z3208⟩⟩,⟨⟨Z693,Z4700,Z693,Z693⟩,⟨(R u100 Z1798 100),Z5688,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2691,Z6564,Z2691,Z2691⟩,⟨Z3359,Z7484,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u1 Z4 1)⟩,⟨Z706,(R Z4720 u112 112),Z706,Z706⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2701 49),Z6578,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3616,Z7593,(R u100 Z176 100)⟩,⟨Z941,Z4936,Z941,Z941⟩,⟨Z2122,(R Z5863 u112 112),Z2122,Z2122⟩,⟨Z2876,(R (R Z6793 u24 24) u88 88),Z2876,Z2876⟩⟩,⟨⟨(R u79 Z343 79),Z3817,Z7745,(R u79 Z343 79)⟩,⟨Z1168,(R Z5147 u96 96),Z1168,Z1168⟩,⟨Z2319,Z6132,Z2319,Z2319⟩,⟨(R u63 Z3037 63),(R (R Z6985 u94 94) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4176 u112 112),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1473,(R Z5365 u96 96),Z1473,Z1473⟩,⟨(R u113 Z2531 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3217,Z7128,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3452,(R (R (R Z7512 u24 24) u88 88) u94 94),(R u65 Z28 65)⟩,⟨(R u15 Z732 15),Z4777,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1911,(R (R Z5748 u96 96) u112 112),Z1911,Z1911⟩,⟨Z2757,(R Z6632 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z207 1),Z3651,(R (R (R Z7636 u28 28) u94 94) u104 104),(R u1 Z207 1)⟩,⟨(R (R (R Z991 u18 18) u24 24) u28 28),(R (R Z5023 u38 38) u102 102),(R (R (R Z991 u18 18) u24 24) u28 28),(R (R (R Z991 u18 18) u24 24) u28 28)⟩,⟨Z2155,Z5978,Z2155,Z2155⟩,⟨(R u49 Z2914 49),(R (R Z6822 u28 28) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3859,Z7793,(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1271 90),(R Z5188 u112 112),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2352,(R (R Z6238 u24 24) u88 88),Z2352,Z2352⟩,⟨(R (R Z3096 u28 28) u44 44),Z7026,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4356 u112 112),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1520,(R Z5412 u112 112),Z1520,Z1520⟩,⟨(R u113 Z2572 113),Z6444,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3248 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3524,(R (R Z7530 u24 24) u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z753 79),(R Z4852 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2015,(R (R Z5801 u38 38) u102 102),Z2015,Z2015⟩,⟨Z2801,Z6712,Z2801,Z2801⟩⟩,⟨⟨Z261,Z3710,(R Z7677 u28 28),Z261⟩,⟨Z1046,Z5066,Z1046,Z1046⟩,⟨Z2179,Z6027,Z2179,Z2179⟩,⟨(R u113 Z2958 113),Z6883,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3885,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1364 u28 28),(R Z5254 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6302 u28 28),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3124,(R (R Z7082 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z618,(R Z4524 u96 96),Z618,Z618⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5594 u112 112),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2624 113),(R Z6492 u28 28),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3265 63),Z7356,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R (R Z7554 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u79 Z786 79),Z4888,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5817,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),(R Z6737 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z296 u102 102),Z3761,(R (R Z7714 u94 94) u104 104),(R Z296 u102 102)⟩,⟨Z1085,Z5120,Z1085,Z1085⟩,⟨Z2229,Z6087,Z2229,Z2229⟩,⟨(R u90 Z2998 90),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z492,(R Z4080 u96 96),Z492,Z492⟩,⟨Z1393,Z5297,Z1393,Z1393⟩,⟨(R Z2477 u44 44),(R (R Z6362 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3183,Z7101,Z3183,Z3183⟩⟩,⟨⟨Z671,Z4632,Z671,Z671⟩,⟨(R u100 Z1752 100),(R (R Z5659 u96 96) u112 112),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2680,Z6536,Z2680,Z2680⟩,⟨Z3319,(R Z7428 u28 28),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3399,(R (R Z7499 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z715,(R Z4740 u96 96),Z715,Z715⟩,⟨(R u100 Z1854 100),(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2719 49),Z6587,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z181,Z3620,Z7599,Z181⟩,⟨Z951,Z4949,Z951,Z951⟩,⟨Z2133,(R (R Z5898 u24 24) u88 88),Z2133,Z2133⟩,⟨(R Z2883 u24 24),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z353,Z3828,(R Z7753 u104 104),Z353⟩,⟨(R Z1177 u88 88),(R (R Z5160 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2330,Z6139,Z2330,Z2330⟩,⟨(R u127 Z3051 127),Z6993,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4212 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1496 u94 94),(R Z5370 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2537 113),(R Z6402 u28 28),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3226 u94 94),Z7133,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨Z35,Z3462,(R (R (R Z7516 u24 24) u88 88) u94 94),Z35⟩,⟨(R u15 Z741 15),(R Z4788 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1919 u102 102),(R (R Z5789 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2776 u38 38),Z6660,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3668,(R (R Z7641 u28 28) u94 94),(R u65 Z221 65)⟩,⟨(R u82 Z999 82),(R (R Z5027 u38 38) u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u108 Z2164 108),Z5991,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u49 Z2926 49),(R Z6838 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z406,Z3864,Z7839,Z406⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5192,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2360,Z6256,Z2360,Z2360⟩,⟨(R u108 Z3105 108),Z7035,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z599,Z4448,Z599,Z599⟩,⟨(R Z1526 u26 26),(R Z5450 u112 112),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6456 u28 28),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3252 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3531,(R (R Z7538 u24 24) u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z758,(R (R Z4869 u38 38) u102 102),Z758,Z758⟩,⟨(R Z2024 u104 104),(R (R Z5805 u38 38) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2805 u102 102),Z6718,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3722,(R Z7685 u28 28),(R Z271 u38 38)⟩,⟨Z1053,(R (R Z5079 u38 38) u102 102),Z1053,Z1053⟩,⟨Z2189,(R (R Z6047 u24 24) u88 88),Z2189,Z2189⟩,⟨Z2968,Z6891,Z2968,Z2968⟩⟩,⟨⟨Z459,(R (R Z3938 u38 38) u102 102),Z459,Z459⟩,⟨Z1371,(R (R Z5264 u96 96) u112 112),Z1371,Z1371⟩,⟨(R Z2399 u102 102),Z6339,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3151 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4592 u38 38) u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5619 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6500 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7399 u24 24) u28 28) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R (R Z7563 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4900 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2096,(R Z5824 u112 112),Z2096,Z2096⟩,⟨(R u127 Z2847 127),Z6746,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z3765,(R Z7727 u94 94),Z300⟩,⟨(R (R Z1102 u18 18) u24 24),Z5130,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6100,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u90 Z3004 90),(R (R Z6957 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u90 Z499 90),Z4104,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1428,Z5320,Z1428,Z1428⟩,⟨(R u49 Z2510 49),(R (R Z6368 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3194,(R (R Z7111 u28 28) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z683,(R Z4660 u112 112),Z683,Z683⟩,⟨(R Z1786 u36 36),(R (R Z5672 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2684,Z6547,Z2684,Z2684⟩,⟨Z3324,Z7444,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R (R (R Z7503 u24 24) u28 28) u88 88),(R u1 Z18 1)⟩,⟨(R Z721 u94 94),(R Z4757 u96 96),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5728 u96 96) u112 112),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2733 113),Z6600,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3637,(R Z7614 u104 104),(R u100 Z185 100)⟩,⟨Z963,(R Z4987 u112 112),Z963,Z963⟩,⟨Z2141,Z5939,Z2141,Z2141⟩,⟨Z2896,(R (R Z6805 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R Z374 u24 24),Z3832,Z7758,(R Z374 u24 24)⟩,⟨Z1235,(R (R Z5164 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2342,Z6147,Z2342,Z2342⟩,⟨(R u127 Z3062 127),Z6998,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4277 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1503,(R (R Z5383 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2543 49),Z6410,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3233 63),Z7148,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3498,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u1 Z40 1)⟩,⟨(R u79 Z745 79),Z4798,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1977,(R (R Z5793 u38 38) u102 102),Z1977,Z1977⟩,⟨Z2781,Z6670,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z232 65),Z3690,(R Z7648 u28 28),(R u65 Z232 65)⟩,⟨Z1006,Z5041,Z1006,Z1006⟩,⟨Z2168,Z5999,Z2168,Z2168⟩,⟨(R u113 Z2940 113),Z6846,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5200,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R Z2369 u38 38),Z6272,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u108 Z3109 108),Z7069,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4477 u38 38) u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5474 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2596 49),(R Z6470 u28 28),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3256 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R (R Z7544 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u15 Z762 15),(R (R Z4873 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2029,(R (R Z5809 u38 38) u102 102),Z2029,Z2029⟩,⟨(R u63 Z2814 63),Z6723,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z276,Z3741,(R Z7693 u94 94),Z276⟩,⟨Z1064,(R Z5084 u112 112),Z1064,Z1064⟩,⟨(R Z2211 u44 44),(R Z6056 u28 28),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2986,Z6898,Z2986,Z2986⟩⟩,⟨⟨Z481,Z4028,Z481,Z481⟩,⟨Z1381,(R (R Z5279 u38 38) u102 102),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6352 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4608 u38 38) u102 102) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5625,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,(R Z6512 u94 94),Z2652,Z2652⟩,⟨(R u63 Z3273 63),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z155,Z3596,(R Z7578 u94 94),Z155⟩,⟨(R u90 (R u82 Z904 82) 90),(R Z4910 u96 96),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2107,Z5835,Z2107,Z2107⟩,⟨Z2855,(R (R Z6779 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z318 15),Z3774,(R Z7731 u94 94),(R u15 Z318 15)⟩,⟨(R u82 Z1121 82),Z5136,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z6116 u24 24) u88 88),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u90 Z3009 90),(R Z6964 u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u90 Z505 90),Z4132,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1445 u96 96),(R (R Z5354 u38 38) u102 102),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u49 Z2519 49),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3198,(R Z7117 u28 28),Z3198,Z3198⟩⟩,⟨⟨Z689,Z4684,Z689,Z689⟩,⟨Z1791,(R (R Z5677 u38 38) u102 102),Z1791,Z1791⟩,⟨Z2688,Z6559,Z2688,Z2688⟩,⟨Z3351,Z7450,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,(R (R (R Z7508 u24 24) u28 28) u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z727 15),Z4767,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1892 u38 38),(R Z5737 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),Z6623,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3644,Z7627,Z194⟩,⟨(R Z967 u81 81),(R (R (R Z5003 u38 38) u96 96) u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2145,Z5968,Z2145,Z2145⟩,⟨(R (R Z2909 u88 88) u104 104),Z6812,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z380,Z3848,Z7766,Z380⟩,⟨(R u90 Z1264 90),Z5175,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2347,Z6163,Z2347,Z2347⟩,⟨Z3082,Z7008,Z3082,Z3082⟩⟩,⟨⟨Z567,Z4304,Z567,Z567⟩,⟨Z1510,(R (R Z5388 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2549 49),(R Z6424 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3239 63),Z7162,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3515,(R (R Z7525 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z749 79),(R (R Z4840 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1989,(R (R Z5797 u38 38) u102 102),Z1989,Z1989⟩,⟨Z2792,Z6698,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z239 65),Z3699,(R (R Z7667 u28 28) u104 104),(R u65 Z239 65)⟩,⟨Z1016,Z5057,Z1016,Z1016⟩,⟨(R u108 Z2175 108),Z6019,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2952 113),Z6873,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5207,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2380,Z6292,Z2380,Z2380⟩,⟨Z3115,(R Z7075 u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u108 Z609 108),Z4508,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5480 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6483 u28 28),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3260 127),(R Z7343 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3559,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u65 Z115 65)⟩,⟨(R u15 Z766 15),Z4881,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2050,(R (R (R Z5813 u38 38) u102 102) u112 112),Z2050,Z2050⟩,⟨(R u63 Z2824 63),Z6730,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z287,Z3756,(R Z7699 u94 94),Z287⟩,⟨(R Z1074 u81 81),Z5094,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u108 Z2218 108),Z6067,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2991 u26 26),Z6936,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z485 u26 26),Z4048,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1388,(R (R Z5284 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6357 u24 24) u88 88) u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3166 127),Z7097,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4620 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5649 u112 112),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2670 u36 36),(R Z6530 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u127 Z3295 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3604,(R Z7585 u94 94),(R Z165 u36 36)⟩,⟨(R u82 (R Z913 u81 81) 82),Z4921,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2115,(R Z5847 u112 112),Z2115,Z2115⟩,⟨Z2865,Z6789,Z2865,Z2865⟩⟩,⟨⟨(R u79 Z334 79),Z3810,Z7737,(R u79 Z334 79)⟩,⟨(R Z1150 u24 24),(R Z5141 u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2300,(R Z6125 u94 94),Z2300,Z2300⟩,⟨Z3018,(R Z6976 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z517 15),Z4160,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1454,Z5360,Z1454,Z1454⟩,⟨(R u113 Z2526 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3209,(R (R Z7121 u94 94) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z694,Z4704,Z694,Z694⟩,⟨(R u100 Z1799 100),Z5692,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2692 100),Z6566,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3372,Z7486,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R (R Z7495 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z708,Z4724,Z708,Z708⟩,⟨(R u100 Z1847 100),(R (R (R Z5718 u38 38) u96 96) u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2705 49),Z6579,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3617,Z7594,(R u100 Z177 100)⟩,⟨Z948,(R Z4941 u96 96),Z948,Z948⟩,⟨Z2128,(R Z5864 u112 112),Z2128,Z2128⟩,⟨Z2880,(R (R (R Z6794 u24 24) u28 28) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z344 79),Z3820,Z7746,(R u79 Z344 79)⟩,⟨Z1171,(R (R Z5157 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2326,Z6134,Z2326,Z2326⟩,⟨(R u127 Z3045 127),(R Z6988 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4180,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,(R Z5366 u96 96),Z1491,Z1491⟩,⟨(R u113 Z2532 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3220,Z7129,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,(R (R (R Z7513 u24 24) u88 88) u94 94),(R u65 Z30 65)⟩,⟨(R u15 Z735 15),(R Z4780 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1912,(R (R Z5749 u96 96) u112 112),Z1912,Z1912⟩,⟨Z2768,(R Z6638 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z211 1),Z3661,(R (R Z7637 u28 28) u94 94),(R u1 Z211 1)⟩,⟨(R (R (R Z992 u18 18) u24 24) u28 28),(R (R Z5024 u38 38) u102 102),(R (R (R Z992 u18 18) u24 24) u28 28),(R (R (R Z992 u18 18) u24 24) u28 28)⟩,⟨Z2156,(R Z5982 u28 28),Z2156,Z2156⟩,⟨(R u49 Z2917 49),(R Z6829 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3860,Z7804,(R (R Z403 u88 88) u104 104)⟩,⟨Z1277,(R Z5189 u112 112),Z1277,Z1277⟩,⟨Z2354,(R (R Z6240 u24 24) u88 88),Z2354,Z2354⟩,⟨(R (R Z3097 u28 28) u44 44),Z7031,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4364,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1521 u26 26),Z5415,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2573 113),Z6446,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3249 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3525,(R (R Z7533 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u79 Z754 79),(R (R Z4855 u96 96) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2016,(R (R Z5802 u38 38) u102 102),Z2016,Z2016⟩,⟨(R Z2802 u102 102),Z6713,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z268,Z3716,(R Z7682 u28 28),Z268⟩,⟨Z1048,(R Z5069 u112 112),Z1048,Z1048⟩,⟨Z2180,Z6028,Z2180,Z2180⟩,⟨Z2961,Z6886,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z450 65),Z3886,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1366 u28 28),Z5257,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6304 u28 28),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3127 63),(R (R (R Z7083 u24 24) u28 28) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4540 u96 96) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1659,(R (R (R Z5599 u38 38) u96 96) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R Z6494 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3266 63),Z7360,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R (R Z7555 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u79 Z789 79),(R Z4894 u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2083,Z5818,Z2083,Z2083⟩,⟨(R u127 Z2840 127),Z6738,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z297 u102 102),Z3762,(R (R Z7716 u94 94) u104 104),(R Z297 u102 102)⟩,⟨Z1086,(R Z5123 u112 112),Z1086,Z1086⟩,⟨Z2235,Z6091,Z2235,Z2235⟩,⟨(R u90 Z3001 90),(R (R Z6953 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4088 u38 38) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1422 90),(R Z5303 u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2478,(R (R Z6363 u24 24) u88 88),Z2478,Z2478⟩,⟨Z3184,Z7103,Z3184,Z3184⟩⟩,⟨⟨Z676,(R Z4636 u112 112),Z676,Z676⟩,⟨(R u100 Z1753 100),(R Z5660 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2681 100),Z6537,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3320,(R Z7433 u28 28),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R (R Z7500 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R Z718 u94 94),(R (R Z4742 u38 38) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2727 113),Z6591,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3632,Z7601,(R u100 Z182 100)⟩,⟨Z952,Z4951,Z952,Z952⟩,⟨Z2134,(R Z5910 u94 94),Z2134,Z2134⟩,⟨(R Z2884 u24 24),(R (R Z6802 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z360,Z3829,Z7755,Z360⟩,⟨(R Z1179 u88 88),(R (R (R Z5161 u38 38) u102 102) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2338,(R Z6143 u104 104),Z2338,Z2338⟩,⟨(R u127 Z3056 127),(R Z6994 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4220 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1497 u94 94),(R Z5371 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6404 u28 28),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R Z3227 u94 94),Z7134,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u1 Z36 1)⟩,⟨(R u79 Z742 79),(R (R Z4790 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1920 u102 102),(R (R Z5790 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2777 u38 38),Z6663,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,(R (R Z7642 u28 28) u94 94),(R u65 Z225 65)⟩,⟨(R u82 Z1000 82),(R (R Z5028 u38 38) u102 102),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u108 Z2165 108),Z5992,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u49 Z2929 49),Z6840,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,Z7849,(R u1 Z408 1)⟩,⟨(R u90 Z1317 90),Z5195,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2361,Z6260,Z2361,Z2361⟩,⟨Z3106,(R (R Z7054 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u108 Z600 108),(R Z4456 u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1553,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1553,Z1553⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6458 u28 28),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3253 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3536,(R (R (R Z7539 u24 24) u88 88) u104 104),Z88⟩,⟨(R u15 Z759 15),(R (R Z4870 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2025 u104 104),(R (R Z5806 u38 38) u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2806,(R Z6719 u28 28),Z2806,Z2806⟩⟩,⟨⟨(R Z272 u38 38),Z3733,(R Z7689 u94 94),(R Z272 u38 38)⟩,⟨Z1057,Z5080,Z1057,Z1057⟩,⟨Z2203,(R (R Z6048 u24 24) u88 88),Z2203,Z2203⟩,⟨Z2976,Z6893,Z2976,Z2976⟩⟩,⟨⟨Z470,Z3980,Z470,Z470⟩,⟨Z1375,(R Z5267 u96 96),Z1375,Z1375⟩,⟨(R (R Z2400 u102 102) u112 112),Z6346,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3152 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4596 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5620 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6504 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z139,Z3593,(R (R Z7564 u24 24) u88 88),Z139⟩,⟨(R u49 (R u1 Z831 1) 49),Z4901,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2099,(R Z5828 u112 112),Z2099,Z2099⟩,⟨(R u127 Z2849 127),Z6747,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3767,(R Z7728 u94 94),(R u15 Z308 15)⟩,⟨(R u82 Z1108 82),Z5131,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6110,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u90 Z3006 90),(R (R Z6958 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4108 u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1434 90),Z5345,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2514 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3195,(R Z7112 u28 28),Z3195,Z3195⟩⟩,⟨⟨Z684,Z4664,Z684,Z684⟩,⟨(R Z1787 u36 36),(R (R Z5673 u38 38) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2685 100),Z6548,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3325,Z7445,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,(R (R (R Z7504 u24 24) u28 28) u88 88),(R u65 Z19 65)⟩,⟨(R Z722 u94 94),(R (R Z4759 u38 38) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1871,(R Z5731 u96 96),Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6607,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3639,(R Z7615 u104 104),(R u100 Z186 100)⟩,⟨(R Z964 u81 81),(R Z4991 u96 96),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2142,Z5955,Z2142,Z2142⟩,⟨(R Z2906 u104 104),(R Z6807 u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z375,Z3842,Z7763,Z375⟩,⟨(R Z1259 u26 26),(R Z5168 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2343,Z6154,Z2343,Z2343⟩,⟨(R u127 Z3063 127),Z6999,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4279 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1504,(R (R Z5384 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2544 49),Z6414,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3234 63),Z7149,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,(R (R Z7522 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z746 79),(R (R Z4804 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1978,(R (R Z5794 u38 38) u102 102),Z1978,Z1978⟩,⟨Z2783,Z6672,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z233 65),Z3691,(R Z7651 u28 28),(R u65 Z233 65)⟩,⟨(R u82 Z1010 82),(R Z5047 u112 112),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2169,Z6007,Z2169,Z2169⟩,⟨(R u113 Z2943 113),Z6847,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3875,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1324 90),Z5201,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2372 u38 38),Z6280,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u108 Z3111 108),Z7072,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4479 u38 38) u102 102),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5475 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6472 u28 28),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3257 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3553,(R (R Z7545 u24 24) u88 88),(R u1 Z100 1)⟩,⟨(R u15 Z763 15),(R (R Z4874 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2038,(R (R Z5810 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u63 Z2815 63),Z6725,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z281,Z3745,(R Z7694 u94 94),Z281⟩,⟨(R Z1070 u81 81),Z5085,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2212 u44 44),Z6061,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2987 u26 26),Z6900,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z482 u26 26),Z4032,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1382,(R (R (R Z5281 u38 38) u102 102) u112 112),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6354 u24 24) u28 28) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4612 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5634 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2656,(R Z6519 u94 94),Z2656,Z2656⟩,⟨(R u63 Z3274 63),(R (R Z7405 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z158,Z3598,(R Z7579 u94 94),Z158⟩,⟨(R u90 (R u82 Z905 82) 90),(R (R Z4912 u38 38) u102 102),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2108,(R Z5839 u112 112),Z2108,Z2108⟩,⟨Z2859,Z6783,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),Z3793,Z7733,(R u15 Z320 15)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5137,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6118,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u90 Z3010 90),(R (R Z6971 u28 28) u94 94),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z507,Z4140,Z507,Z507⟩,⟨Z1447,Z5355,Z1447,Z1447⟩,⟨(R u49 Z2520 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3200,(R Z7118 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z690,Z4692,Z690,Z690⟩,⟨(R u100 Z1796 100),(R (R Z5678 u38 38) u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2689 100),Z6561,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3352,Z7451,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3436,(R (R (R Z7509 u24 24) u28 28) u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z728 15),Z4772,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1893 u38 38),(R (R Z5739 u96 96) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),Z6626,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3645,Z7628,(R u1 Z200 1)⟩,⟨(R Z969 u81 81),(R (R Z5008 u96 96) u112 112),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2146,(R (R Z5974 u24 24) u88 88),Z2146,Z2146⟩,⟨(R (R Z2910 u88 88) u104 104),Z6815,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z390,Z3849,Z7767,Z390⟩,⟨(R u90 Z1265 90),Z5176,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2348,Z6166,Z2348,Z2348⟩,⟨(R Z3092 u44 44),Z7013,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z576,(R (R Z4336 u38 38) u102 102),Z576,Z576⟩,⟨Z1514,(R (R Z5389 u38 38) u102 102),Z1514,Z1514⟩,⟨(R u113 Z2568 113),Z6426,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3241 63),Z7167,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3517,(R (R Z7527 u24 24) u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z750 79),(R Z4845 u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1990,(R (R (R Z5798 u38 38) u102 102) u112 112),Z1990,Z1990⟩,⟨Z2794,Z6700,Z2794,Z2794⟩⟩,⟨⟨Z244,Z3703,(R (R Z7669 u28 28) u104 104),Z244⟩,⟨(R Z1021 u88 88),Z5061,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u108 Z2176 108),Z6023,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2953 113),Z6879,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3881,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z5247 u96 96),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2381,(R (R Z6294 u24 24) u88 88),Z2381,Z2381⟩,⟨(R u108 Z3116 108),Z7076,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z610 108),Z4512,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1627 u24 24) u28 28),Z5493,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2621 113),(R Z6487 u28 28),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3261 127),(R Z7349 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3560,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u65 Z116 65)⟩,⟨(R u15 Z767 15),Z4884,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5814 u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),Z6733,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z290,Z3758,(R Z7701 u94 94),Z290⟩,⟨(R Z1075 u81 81),Z5095,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2219 108),Z6071,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2992,(R (R (R Z6947 u24 24) u28 28) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z486,Z4052,Z486,Z486⟩,⟨Z1389,Z5285,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3175,Z7098,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),Z4621,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5654 u38 38) u96 96) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2671 u36 36),(R Z6532 u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7410 u24 24) u88 88),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨Z172,Z3613,(R Z7586 u94 94),Z172⟩,⟨Z917,Z4925,Z917,Z917⟩,⟨Z2116,(R Z5848 u112 112),Z2116,Z2116⟩,⟨Z2870,Z6790,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z335 79),Z3813,Z7739,(R u79 Z335 79)⟩,⟨(R Z1153 u24 24),(R (R Z5144 u96 96) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2301,(R Z6126 u94 94),Z2301,Z2301⟩,⟨(R u63 Z3024 63),(R Z6979 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4164,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1468,Z5361,Z1468,Z1468⟩,⟨(R u113 Z2527 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3211,(R Z7122 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z695,Z4708,Z695,Z695⟩,⟨(R u100 Z1800 100),(R Z5704 u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2693 100),Z6568,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3373,(R (R (R Z7489 u24 24) u28 28) u88 88),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3395,(R (R Z7497 u24 24) u88 88),(R u1 Z6 1)⟩,⟨Z710,Z4728,Z710,Z710⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u49 Z2706 49),Z6580,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z178,Z3618,Z7595,Z178⟩,⟨Z949,(R (R Z4943 u38 38) u102 102),Z949,Z949⟩,⟨Z2130,(R Z5869 u112 112),Z2130,Z2130⟩,⟨(R Z2881 u24 24),(R (R (R Z6795 u24 24) u88 88) u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z346 79),Z3823,Z7747,(R u79 Z346 79)⟩,⟨Z1174,(R (R Z5158 u38 38) u102 102),Z1174,Z1174⟩,⟨Z2327,Z6135,Z2327,Z2327⟩,⟨(R u127 Z3049 127),(R Z6990 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4188,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1494 u94 94),(R Z5367 u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2534 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3224,(R Z7130 u104 104),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R (R (R Z7514 u24 24) u88 88) u94 94),(R u65 Z32 65)⟩,⟨(R u15 Z737 15),Z4783,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1913,(R Z5751 u96 96),Z1913,Z1913⟩,⟨(R Z2774 u38 38),(R Z6652 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3663,(R (R Z7639 u28 28) u94 94),(R u1 Z212 1)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R (R Z5025 u38 38) u102 102) u112 112),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R Z2159 u44 44),(R Z5988 u94 94),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u49 Z2920 49),(R Z6835 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3861,Z7807,(R (R Z404 u88 88) u104 104)⟩,⟨Z1280,Z5190,Z1280,Z1280⟩,⟨Z2355,Z6244,Z2355,Z2355⟩,⟨Z3099,Z7032,Z3099,Z3099⟩⟩,⟨⟨Z593,(R (R Z4436 u38 38) u102 102),Z593,Z593⟩,⟨(R Z1523 u26 26),Z5417,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6450 u28 28) u94 94),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3250 127),(R (R (R Z7308 u24 24) u28 28) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3527,(R (R Z7535 u24 24) u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z755 79),(R Z4858 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2019,(R (R (R Z5803 u38 38) u102 102) u112 112),Z2019,Z2019⟩,⟨(R Z2803 u102 102),Z6716,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3718,(R Z7683 u28 28),(R Z269 u38 38)⟩,⟨Z1051,Z5072,Z1051,Z1051⟩,⟨Z2182,Z6031,Z2182,Z2182⟩,⟨Z2965,(R (R Z6887 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),Z3894,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1369,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1369,Z1369⟩,⟨(R Z2397 u112 112),Z6310,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3128 63),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4544 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5617 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6496 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3267 63),(R Z7363 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3579,(R (R Z7556 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4898 u112 112),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z2084,(R Z5819 u112 112),Z2084,Z2084⟩,⟨(R u127 Z2841 127),Z6742,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z298 u102 102),Z3763,(R (R Z7717 u94 94) u104 104),(R Z298 u102 102)⟩,⟨Z1096,(R Z5127 u96 96),Z1096,Z1096⟩,⟨Z2241,Z6095,Z2241,Z2241⟩,⟨Z3002,(R (R Z6955 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨Z496,Z4092,Z496,Z496⟩,⟨(R u90 Z1423 90),(R Z5308 u112 112),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2479 u44 44),(R (R Z6364 u24 24) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3188,Z7104,Z3188,Z3188⟩⟩,⟨⟨Z677,Z4637,Z677,Z677⟩,⟨(R Z1763 u102 102),(R Z5661 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2682,Z6538,Z2682,Z2682⟩,⟨Z3321,(R Z7434 u94 94),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,(R (R (R (R Z7501 u24 24) u28 28) u88 88) u94 94),(R u1 Z12 1)⟩,⟨Z719,(R Z4747 u112 112),Z719,Z719⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2731 113),Z6595,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3633,(R Z7605 u104 104),(R u100 Z183 100)⟩,⟨Z960,(R (R Z4957 u38 38) u102 102),Z960,Z960⟩,⟨Z2135,Z5918,Z2135,Z2135⟩,⟨(R Z2885 u24 24),(R (R Z6803 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z366,Z3830,Z7756,Z366⟩,⟨(R Z1180 u88 88),(R (R Z5162 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2339,(R Z6144 u104 104),Z2339,Z2339⟩,⟨(R u127 Z3057 127),Z6995,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4240 u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,(R Z5372 u96 96),Z1499,Z1499⟩,⟨Z2541,(R Z6405 u94 94),Z2541,Z2541⟩,⟨(R Z3228 u94 94),Z7135,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u1 Z37 1)⟩,⟨(R u79 Z743 79),(R Z4795 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1922 u102 102),(R (R Z5791 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2778 u38 38),Z6667,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3688,(R (R Z7645 u28 28) u104 104),(R u65 Z226 65)⟩,⟨Z1004,(R Z5032 u112 112),Z1004,Z1004⟩,⟨(R u108 Z2166 108),Z5995,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u49 Z2930 49),Z6842,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3868,Z7850,(R u1 Z411 1)⟩,⟨(R u90 Z1318 90),(R Z5197 u96 96),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2364,Z6264,Z2364,Z2364⟩,⟨(R u108 Z3107 108),(R Z7057 u94 94),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z601 108),Z4460,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5460 u96 96) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R Z6460 u28 28),Z2594,Z2594⟩,⟨(R u127 Z3254 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3538,(R (R Z7542 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R u15 Z760 15),(R (R Z4871 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2027 u104 104),(R (R (R Z5807 u38 38) u102 102) u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2808 63),(R Z6720 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z273 u38 38),Z3735,(R (R Z7690 u94 94) u104 104),(R Z273 u38 38)⟩,⟨Z1058,Z5081,Z1058,Z1058⟩,⟨Z2204,Z6049,Z2204,Z2204⟩,⟨Z2977,(R Z6894 u104 104),Z2977,Z2977⟩⟩,⟨⟨Z472,(R (R Z4016 u38 38) u102 102),Z472,Z472⟩,⟨Z1376,(R (R Z5277 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2401,Z6348,Z2401,Z2401⟩,⟨(R u127 Z3153 127),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4600 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5621 u38 38) u102 102) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,(R (R Z6507 u94 94) u104 104),Z2645,Z2645⟩,⟨(R u63 Z3271 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z141,Z3594,(R (R Z7565 u24 24) u88 88),Z141⟩,⟨(R u90 (R u82 Z901 82) 90),Z4905,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2104,(R Z5833 u112 112),Z2104,Z2104⟩,⟨(R u127 Z2850 127),(R (R Z6765 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3771,(R Z7729 u94 94),(R u15 Z309 15)⟩,⟨(R u82 Z1109 82),(R Z5134 u112 112),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u108 Z2278 108),Z6111,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u90 Z3007 90),(R Z6959 u28 28),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z503,Z4112,Z503,Z503⟩,⟨(R u90 Z1435 90),Z5346,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2515 49),(R (R Z6372 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3196,(R Z7114 u28 28),Z3196,Z3196⟩⟩,⟨⟨Z685,Z4676,Z685,Z685⟩,⟨(R Z1788 u36 36),(R (R Z5674 u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2686,Z6555,Z2686,Z2686⟩,⟨Z3326,Z7447,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,(R (R (R (R Z7505 u24 24) u28 28) u88 88) u104 104),(R u65 Z20 65)⟩,⟨(R Z723 u94 94),Z4761,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1887,(R Z5733 u96 96),Z1887,Z1887⟩,⟨(R u113 Z2739 113),Z6615,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3641,Z7620,(R u100 Z187 100)⟩,⟨(R Z965 u81 81),(R (R Z4993 u38 38) u102 102),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2143,Z5958,Z2143,Z2143⟩,⟨(R Z2907 u88 88),Z6808,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z377 u24 24),Z3845,Z7764,(R Z377 u24 24)⟩,⟨(R Z1260 u26 26),Z5172,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2344,Z6155,Z2344,Z2344⟩,⟨Z3068,Z7000,Z3068,Z3068⟩⟩,⟨⟨Z562,(R (R Z4280 u38 38) u102 102),Z562,Z562⟩,⟨Z1508,(R (R (R Z5386 u38 38) u102 102) u112 112),Z1508,Z1508⟩,⟨(R u49 Z2546 49),Z6416,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3235 63),(R Z7154 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,(R (R Z7523 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z747 79),(R (R Z4829 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1983,(R (R Z5795 u38 38) u102 102),Z1983,Z1983⟩,⟨Z2788,Z6691,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z237 65),Z3692,(R (R Z7653 u28 28) u104 104),(R u65 Z237 65)⟩,⟨(R u82 Z1011 82),(R Z5051 u112 112),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u108 Z2173 108),Z6008,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2946 113),Z6862,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3878,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5204 u112 112),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2373 u38 38),Z6284,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u108 Z3113 108),Z7073,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4480 u38 38) u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6478 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3258 127),(R Z7321 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3555,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u1 Z101 1)⟩,⟨(R u15 Z764 15),(R (R Z4875 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2039,(R (R (R Z5811 u38 38) u102 102) u112 112),Z2039,Z2039⟩,⟨(R u63 Z2821 63),Z6727,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z284,Z3746,(R Z7695 u94 94),Z284⟩,⟨(R Z1071 u81 81),Z5086,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2214 u44 44),Z6063,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2989 u26 26),Z6922,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4036 u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1383,(R (R Z5282 u38 38) u102 102),Z1383,Z1383⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6355 u24 24) u28 28) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4615 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1712,(R Z5639 u112 112),Z1712,Z1712⟩,⟨Z2665,(R Z6525 u94 94),Z2665,Z2665⟩,⟨(R u127 Z3291 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3601,(R (R Z7581 u94 94) u104 104),(R Z163 u36 36)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4914,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2109,(R Z5843 u112 112),Z2109,Z2109⟩,⟨Z2860,(R Z6786 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z328 79),Z3794,(R Z7734 u104 104),(R u79 Z328 79)⟩,⟨Z1129,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1129,Z1129⟩,⟨(R (R u108 Z2291 108) u112 112),(R Z6122 u28 28),(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u90 Z3011 90),(R Z6972 u28 28),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,⟨Z1452,Z5356,Z1452,Z1452⟩,⟨(R u49 Z2524 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3201,(R Z7119 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z691,(R Z4696 u112 112),Z691,Z691⟩,⟨(R u100 Z1797 100),(R (R Z5679 u38 38) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2690 100),Z6563,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3357,Z7477,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R (R (R Z7510 u24 24) u28 28) u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z730 15),(R Z4773 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1894 u38 38),(R (R Z5743 u96 96) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2750,Z6628,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z201 1),Z3647,Z7630,(R u1 Z201 1)⟩,⟨Z970,(R (R Z5021 u38 38) u102 102),Z970,Z970⟩,⟨Z2153,(R (R Z5975 u24 24) u88 88),Z2153,Z2153⟩,⟨(R (R Z2911 u88 88) u104 104),Z6816,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z400 u88 88),Z3854,Z7768,(R Z400 u88 88)⟩,⟨(R u90 Z1267 90),Z5177,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2349,Z6168,Z2349,Z2349⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7018 u104 104),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4340,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1515,Z5394,Z1515,Z1515⟩,⟨(R u113 Z2569 113),Z6428,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3242 63),Z7169,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3521,(R (R Z7528 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z751 79),Z4848,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1996,(R (R Z5799 u38 38) u102 102),Z1996,Z1996⟩,⟨Z2797,Z6703,Z2797,Z2797⟩⟩,⟨⟨Z247,Z3704,(R (R Z7672 u28 28) u104 104),Z247⟩,⟨Z1023,(R Z5062 u96 96),Z1023,Z1023⟩,⟨(R u108 Z2177 108),Z6025,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2955 113),Z6880,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,(R (R Z5249 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2384,(R (R Z6296 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u108 Z3117 108),Z7078,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z611 108),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1629 u28 28),(R Z5505 u112 112),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2622 113),(R Z6488 u28 28),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3263 127),(R Z7352 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3561,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u65 Z117 65)⟩,⟨(R u15 Z768 15),(R Z4885 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5815 u38 38) u102 102),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2829,(R (R Z6734 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨Z294,Z3759,(R (R Z7705 u94 94) u104 104),Z294⟩,⟨Z1076,(R Z5098 u112 112),Z1076,Z1076⟩,⟨(R u108 Z2223 108),Z6079,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u90 Z2995 90),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u90 Z488 90),Z4064,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1390,(R Z5294 u112 112),Z1390,Z1390⟩,⟨(R Z2475 u44 44),(R (R (R Z6360 u24 24) u88 88) u94 94),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3177,Z7099,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),Z4624,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1736 u36 36),(R Z5655 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2678,Z6534,Z2678,Z2678⟩,⟨Z3317,(R Z7424 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3614,(R Z7590 u104 104),(R u100 Z174 100)⟩,⟨Z922,(R Z4926 u96 96),Z922,Z922⟩,⟨Z2119,(R Z5853 u112 112),Z2119,Z2119⟩,⟨Z2871,Z6791,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z340 79),Z3814,Z7740,(R u79 Z340 79)⟩,⟨(R Z1154 u24 24),(R Z5145 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2302,Z6130,Z2302,Z2302⟩,⟨(R u63 Z3025 63),(R Z6981 u28 28),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4168,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,Z5362,Z1470,Z1470⟩,⟨(R u113 Z2528 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3214,(R Z7124 u94 94),Z3214,Z3214⟩⟩,⟨⟨Z702,(R Z4712 u112 112),Z702,Z702⟩,⟨Z1808,Z5706,Z1808,Z1808⟩,⟨Z2695,Z6571,Z2695,Z2695⟩,⟨Z3375,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34148 ok34148)
