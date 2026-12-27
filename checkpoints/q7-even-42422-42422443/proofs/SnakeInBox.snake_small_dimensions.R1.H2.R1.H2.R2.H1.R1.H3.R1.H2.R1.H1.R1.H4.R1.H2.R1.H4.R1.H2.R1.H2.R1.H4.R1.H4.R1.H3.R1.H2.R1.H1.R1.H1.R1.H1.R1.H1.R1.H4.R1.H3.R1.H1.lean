import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s13893 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1062952873400696844) (lf 90119) (lf 90119)) (lf 62127843434513) (lf 1153058410315186360) (lf 12482723892)) (node (node (lf 188431) (lf 9002947954557074407474) (lf 188431) (lf 188431)) (lf 9224371956933029675210) (lf 3162371) (lf 927851479636213832)) (node (node (lf 11363464596172608782356) (lf 9003074068540780544074) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1990891) (lf 3457393) (lf 9298167936022699835476)) (node (lf 40136939708425) (lf 7584211053) (lf 622616) (lf 1099000917242314812))) (node (node (node (lf 1187857) (lf 1062970465587003404) (lf 1187857) (lf 1187857)) (lf 123159329751240) (lf 114852675792889672658419804) (lf 1008922871206674484)) (node (node (lf 15100813469) (lf 8707773031077955321912) (lf 15100813469) (lf 15100813469)) (lf 68725987057749) (lf 3440925) (lf 8265123239698251857992)) (node (lf 66524279119897) (lf 16040911047) (lf 3506559) (lf 129749620613128)) (node (lf 99740291179273090748661770) (lf 16309182643) (lf 10469408796) (lf 1099000918181838922))) (node (node (node (lf 14429905047) (lf 1098981670956531732) (lf 14429905047) (lf 14429905047)) (lf 133055269994707) (lf 9445872513900345131228) (lf 123158724870216)) (node (node (lf 1342130965958639626) (lf 8560226102284798001212) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 139103322218653) (lf 3162439) (lf 1135023662652096588)) (node (lf 68723570860061) (lf 15638249672) (lf 123154966773776) (lf 122609103093780)) (node (lf 59928551710733) (lf 138554908754132) (lf 8265042150715703230492) (lf 1062977062656868447))) (node (node (node (lf 51131384569869) (lf 16375513108) (lf 51131384569869) (lf 51131384569869)) (lf 16376307922) (lf 2056439) (lf 138552290541646)) (node (node (lf 130853293572238) (lf 990907372917112900) (lf 130853293572238) (lf 130853293572238)) (lf 12986944728738600452128) (lf 3375457) (lf 954876378217087054)) (node (lf 11953940565911115702338) (lf 62129722712141) (lf 8265105194513416765456) (lf 1004413779524010034)) (node (lf 131405532717199) (lf 66528306077753) (lf 9298140883638609985564) (lf 15570108424)))) (node (node (node (node (lf 40134926082057) (lf 120952453627916) (lf 40134926082057) (lf 40134926082057)) (lf 62128917192781) (lf 16980599027) (lf 14227767348)) (node (node (lf 1826977) (lf 8707709980683172020280) (lf 1826977) (lf 1826977)) (lf 9224371956382669815962) (lf 3260675) (lf 1008916274136842312)) (node (node (lf 1107986675685277862) (lf 129757136912476) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 7047258181) (lf 3252619) (lf 9298167937122211463254)) (node (lf 44535120437257) (lf 7584161873) (lf 14630469656) (lf 120952655151172))) (node (node (node (lf 10738606222) (lf 846774590507466772) (lf 10738606222) (lf 10738606222)) (lf 123159329702032) (lf 139105067245789) (lf 8043681236124437119030)) (node (node (lf 352291) (lf 9002956965054864048184) (lf 352291) (lf 352291)) (lf 68725987057693) (lf 3260715) (lf 1008916275210747976)) (node (lf 2031801) (lf 15503777959) (lf 622659) (lf 122608163454988)) (node (lf 14631420107) (lf 68727329169461) (lf 102265050841116) (lf 14966997074))) (node (node (node (lf 10330428900450345598984) (lf 120952453627924) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 51132995625029) (lf 9445872510601273245884) (lf 14362001484)) (node (node (lf 1548459) (lf 127555966140476) (lf 1548459) (lf 1548459)) (lf 1135028616763703452) (lf 3162443) (lf 1117010363385823308)) (node (lf 16980091037) (lf 7181262891) (lf 8265042144118633463824) (lf 120952655151124)) (node (lf 59929625501773) (lf 8121147479) (lf 981870486714155036) (lf 163848))) (node (node (node (lf 121508719763613) (lf 101166210285606) (lf 121508719763613) (lf 121508719763613)) (lf 118211661586583) (lf 1958111) (lf 14227996756)) (node (node (lf 12483739827) (lf 15838576708) (lf 12483739827) (lf 12483739827)) (lf 141302345474257) (lf 3490145) (lf 9298122896727891165262)) (node (lf 98530627489893313900199942) (lf 13429734148749317144652) (lf 8265123208911926280208) (lf 101161445654584)) (node (lf 8781650092566125297806) (lf 13872528070710125199416) (lf 100059182432296) (lf 163852)))) (node (node (node (node (lf 5033517067) (lf 13556596748) (lf 5033517067) (lf 5033517067)) (lf 53331750363153) (lf 16846315739) (lf 917556)) (node (node (lf 1237135) (lf 945857082321043512) (lf 1237135) (lf 1237135)) (lf 68725987057755) (lf 3211529) (lf 8043708267617806041160)) (node (lf 1515577) (lf 7047274567) (lf 3506553) (lf 1008926170815397978)) (node (lf 128107132035271) (lf 16577896691) (lf 16912449560) (lf 13288333382))) (node (node (node (lf 114359947894926) (lf 101159633616916) (lf 114359947894926) (lf 114359947894926)) (lf 102158438002440724053245970) (lf 141304224719085) (lf 123157785346106)) (node (node (lf 15436529831) (lf 8707854095871248138296) (lf 15436529831) (lf 15436529831)) (lf 123709890978005) (lf 3522875) (lf 981897974504865868)) (node (lf 138001394393267) (lf 66528037642313) (lf 8264843985735028801552) (lf 134155384815628)) (node (lf 44535388921925) (lf 112434676557187076642734132) (lf 116558702215196) (lf 14967079004))) (node (node (node (lf 6107389979) (lf 1062960569982205972) (lf 6107389979) (lf 6107389979)) (lf 46734814781461) (lf 974959) (lf 16643981388)) (node (node (lf 15839232170) (lf 936859778536783940) (lf 15839232170) (lf 15839232170)) (lf 778331) (lf 3211601) (lf 1117012562409111628)) (node (lf 581699) (lf 15906726059) (lf 1008885487811264528) (lf 14966636582)) (node (lf 59928551661581) (lf 16712130775) (lf 1134992876326453276) (lf 12348489736))) (node (node (node (lf 990895282853224602) (lf 103365502009386) (lf 990895282853224602) (lf 990895282853224602)) (lf 1108007568553853078) (lf 8658067553) (lf 123159664394326)) (node (node (lf 64325255864371) (lf 1099008059235991620) (lf 64325255864371) (lf 64325255864371)) (lf 1153045214564941984) (lf 3309923) (lf 9298140911126400680014)) (node (lf 127007486189767) (lf 1957999) (lf 85767007469592) (lf 122608163520572)) (node (lf 44535523156041) (lf 141303956283625) (lf 12482723880) (lf 101159633616908)))) (node (node (node (node (lf 1207006483456303114) (lf 1062963868517138444) (lf 1207006483456303114) (lf 1207006483456303114)) (lf 123709085573321) (lf 16846119099) (lf 116553870311476)) (node (node (lf 2214830105) (lf 1098979471933341752) (lf 2214830105) (lf 2214830105)) (lf 68725718605901) (lf 3424537) (lf 954873079682203720)) (node (lf 31339772715033) (lf 16040927463) (lf 3391869) (lf 122607492284424)) (node (lf 15570960585) (lf 16577880275) (lf 123151745384472) (lf 13556768842))) (node (node (node (lf 46732801155093) (lf 1044936275599491092) (lf 46732801155093) (lf 46732801155093)) (lf 133605361361107) (lf 141304224522429) (lf 900822185156345914)) (node (node (lf 3825541129) (lf 8707755018878469062716) (lf 3825541129) (lf 3825541129)) (lf 121510733455517) (lf 3195205) (lf 1135020364117164108)) (node (lf 1126002723126591642) (lf 108807751456828358694338600) (lf 109960827043856) (lf 6375899156)) (node (lf 59928551710789) (lf 139104933028053) (lf 10469900316) (lf 15839518828))) (node (node (node (lf 119859250954395) (lf 990907372917112852) (lf 119859250954395) (lf 119859250954395)) (lf 64327672045589) (lf 2105595) (lf 119860592590926)) (node (node (lf 11409866894) (lf 1098989367538040900) (lf 11409866894) (lf 11409866894)) (lf 1827035) (lf 3359067) (lf 1135030259721961548)) (node (lf 55530505183301) (lf 16846250155) (lf 8265069165716397735952) (lf 1099000916034355242)) (node (lf 114912858300615) (lf 16577781975) (lf 9298113862040845713436) (lf 557064))) (node (node (node (lf 270351) (lf 103366038880306) (lf 270351) (lf 270351)) (lf 121510733439179) (lf 17249050873) (lf 15033303136)) (node (node (lf 33538930286613) (lf 8707800062571324244042) (lf 33538930286613) (lf 33538930286613)) (lf 876647) (lf 3244397) (lf 1135020364117442638)) (node (lf 126458200178887) (lf 1958123) (lf 123151745187864) (lf 1004418178241675324)) (node (lf 53331750412361) (lf 1153058410315284712) (lf 917544) (lf 1062950674377408524))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 111055641018380) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53331750395977) (lf 1153058410180968632) (lf 13422362676)) (node (node (lf 1319067) (lf 134152364916786) (lf 1319067) (lf 1319067)) (lf 8191345281055680184474) (lf 3187075) (lf 954873077803089992)) (node (node (lf 101717107957927) (lf 127557308317776) (lf 101717107957927) (lf 101717107957927)) (lf 16242262246) (lf 3482023) (lf 8265123247394833252438)) (node (lf 44535120453641) (lf 62129722695761) (lf 13825064984) (lf 111057050353732))) (node (node (node (lf 1140957193) (lf 1099008059235991564) (lf 1140957193) (lf 1140957193)) (lf 1008921229322158224) (lf 114852675792889672658288700) (lf 12214435894)) (node (node (lf 15100813457) (lf 114361557975096) (lf 15100813457) (lf 15100813457)) (lf 53332555767837) (lf 3522845) (lf 981894677446475848)) (node (lf 66524279021593) (lf 16040911015) (lf 1008892084880695324) (lf 134155384815624)) (node (lf 99740291233317385788735498) (lf 2007157) (lf 85767007666204) (lf 13959422032))) (node (node (node (lf 31337759285257) (lf 111055641018388) (lf 31337759285257) (lf 31337759285257)) (lf 133055538430163) (lf 9445872513900345131196) (lf 13422690376)) (node (node (lf 1532075) (lf 8707800054874742849596) (lf 1532075) (lf 1532075)) (lf 139103053717661) (lf 3211591) (lf 981902372551442508)) (node (lf 68723570810909) (lf 16644907208) (lf 138548129792016) (lf 122609640030228)) (node (lf 51132727140421) (lf 138555110105300) (lf 927827290380402716) (lf 1099008066416705644))) (node (node (node (lf 85837127663781805736280084) (lf 1044956066809085972) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16376365269) (lf 2056431) (lf 117661971955796)) (node (node (lf 7583637521) (lf 1098993765584617540) (lf 7583637521) (lf 7583637521)) (lf 12987084341976450695200) (lf 3408225) (lf 8265105228598277226574)) (node (lf 1630279) (lf 68727060930661) (lf 963849492611383312) (lf 1004418177570586674)) (node (lf 131405532684431) (lf 13872528070710259515448) (lf 1008892085954936860) (lf 15838576648)))) (node (node (node (node (lf 9740205152083120300038) (lf 129749620391948) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 53331750395921) (lf 16980599019) (lf 14362001460)) (node (node (lf 1269911) (lf 9002857885863061717048) (lf 1269911) (lf 1269911)) (lf 1810525) (lf 3285391) (lf 109958679593032)) (node (node (lf 1107986675685277846) (lf 134155183489116) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 7852630117) (lf 3408249) (lf 1117010363386036310)) (node (lf 57729259970569) (lf 111225898279995991999184976) (lf 15033171992) (lf 127550328922180))) (node (node (node (lf 114359947894926) (lf 936846584397053972) (lf 114359947894926) (lf 114359947894926)) (lf 47834460741651) (lf 139105067245757) (lf 109963645616186)) (node (node (lf 1368103) (lf 120958627840056) (lf 1368103) (lf 1368103)) (lf 51132995575837) (lf 3326251) (lf 9298167929425630068808)) (node (lf 94902964506261946789871642) (lf 9076870068535266164902) (lf 9663873040) (lf 111057050353676)) (node (lf 15705161931) (lf 112434676557187077582258228) (lf 109961632350236) (lf 1062964968028889170))) (node (node (node (lf 10330428900450345582600) (lf 129749620391956) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 64327672045651) (lf 1056887) (lf 14630469708)) (node (node (lf 1941675) (lf 134153036005436) (lf 1941675) (lf 1941675)) (lf 1135030266232471708) (lf 3342667) (lf 1135024762163740748)) (node (lf 138551150198940) (lf 16040960235) (lf 900799097828081680) (lf 129749620613140)) (node (lf 59928820162573) (lf 8121147447) (lf 1008892084881031196) (lf 120952453234696))) (node (node (node (lf 103364831715482) (lf 11140628518) (lf 103364831715482) (lf 103364831715482)) (lf 1108007568553951430) (lf 1153058960071049438) (lf 136353669906516)) (node (node (lf 16241836211) (lf 16375513156) (lf 16241836211) (lf 16241836211)) (lf 123709890896033) (lf 3514795) (lf 8265123242996786741326)) (node (lf 98531217785703672605851654) (lf 13429788191944845590604) (lf 981863891120898064) (lf 12348809272)) (node (lf 8781650092566125265038) (lf 136905775554793) (lf 426024) (lf 120952453234700)))) (node (node (node (node (lf 42332338626571) (lf 990902974870536204) (lf 42332338626571) (lf 42332338626571)) (lf 62127843385361) (lf 16846315707) (lf 16643981364)) (node (node (lf 1826967) (lf 12348588088) (lf 1826967) (lf 1826967)) (lf 53332555816989) (lf 3326217) (lf 8265069196502723313736)) (node (lf 31339772813353) (lf 7047274535) (lf 3187075) (lf 9150593986731289870426)) (node (lf 13960290502) (lf 16846332147) (lf 109956263641112) (lf 14966898758))) (node (node (node (lf 5570207763) (lf 936849882931986452) (lf 5570207763) (lf 5570207763)) (lf 102158438020455122562727954) (lf 141304224719069) (lf 12483166266)) (node (node (lf 2751782921) (lf 909830483788464188) (lf 2751782921) (lf 2751782921)) (lf 139103322218715) (lf 3350935) (lf 1008919572671742028)) (node (lf 846779546229620890) (lf 66528037642281) (lf 9664004112) (lf 122606955347988)) (node (lf 59928820162635) (lf 139104933028083) (lf 117658213859356) (lf 15570108511))) (node (node (node (lf 12550643867) (lf 13959299092) (lf 12550643867) (lf 12550643867)) (lf 64327135158293) (lf 974943) (lf 16912449612)) (node (node (lf 11476983951) (lf 13556596804) (lf 11476983951) (lf 11476983951)) (lf 778327) (lf 3162451) (lf 1135026961187029068)) (node (lf 614467) (lf 16040943819) (lf 79172354015248) (lf 1004400584847409194)) (node (lf 59929625468941) (lf 16712130743) (lf 8265069172313467502620) (lf 12616957960))) (node (node (node (lf 120958896808090) (lf 6936804531906789441586) (lf 120958896808090) (lf 120958896808090)) (lf 9076798001593970114710) (lf 8658034801) (lf 123159932829786)) (node (node (lf 33538661834773) (lf 114362497499206) (lf 33538661834773) (lf 33538661834773)) (lf 1153045214564843680) (lf 3342691) (lf 1008919573745631310)) (node (lf 127008023060679) (lf 7584211047) (lf 1008892084880637976) (lf 1004411581171810364)) (node (lf 53331750412365) (lf 141303956283577) (lf 13422362664) (lf 909828284765110284)))) (node (node (node (node (lf 1187983) (lf 14764703756) (lf 1187983) (lf 1187983)) (lf 114912858284177) (lf 9298289549712696230074) (lf 119852807847988)) (node (node (lf 6509830173) (lf 108863999754296) (lf 6509830173) (lf 6509830173)) (lf 51133398229021) (lf 3490073) (lf 8043744296414825070664)) (node (lf 66524279136281) (lf 16577798375) (lf 3416479) (lf 122608163454984)) (node (lf 1663051) (lf 16577880243) (lf 1008919572671741976) (lf 14966931530))) (node (node (node (lf 46732801187861) (lf 1098979471933243412) (lf 46732801187861) (lf 46732801187861)) (lf 133605361377491) (lf 139104664527069) (lf 13422395464)) (node (node (lf 7046897705) (lf 111063291478076) (lf 7046897705) (lf 7046897705)) (lf 139103053766813) (lf 3227973) (lf 963886874261880908)) (node (lf 1548349) (lf 136904835915977) (lf 9664299024) (lf 14965833748)) (node (lf 42336231399437) (lf 1135043461982863572) (lf 136349911810076) (lf 16375513183))) (node (node (node (lf 1286173) (lf 1098993765584617492) (lf 1286173) (lf 1286173)) (lf 64327135043605) (lf 2105591) (lf 123159127523406)) (node (node (lf 15973302438) (lf 13959299140) (lf 15973302438) (lf 15973302438)) (lf 1827031) (lf 3391835) (lf 7896161339924160348238)) (node (lf 11953868503918762827842) (lf 15772246187) (lf 9150512881256066826256) (lf 1004406082942500914)) (node (lf 131405666967755) (lf 16577781943) (lf 8043744272225569259548) (lf 134148203773960))) (node (node (node (lf 778273) (lf 9002857882564526833714) (lf 778273) (lf 778273)) (lf 138003542139091) (lf 17249050849) (lf 138553498501216)) (node (node (lf 64325524332597) (lf 129755928952906) (lf 64325524332597) (lf 64325524332597)) (lf 106994141370981130044981282) (lf 3342701) (lf 8265105231896812109908)) (node (lf 1646665) (lf 16040911055) (lf 12214255640) (lf 14966816828)) (node (lf 62127843434569) (lf 9445854497302812360888) (lf 16643981352) (lf 103358656905228))))) (node (node (node (node (node (lf 2617319431) (lf 114354578554892) (lf 2617319431) (lf 2617319431)) (lf 62127843418185) (lf 8389615675) (lf 622644)) (node (node (lf 1319063) (lf 7674692312553558081592) (lf 1319063) (lf 1319063)) (lf 9224371956933029675162) (lf 3195139) (lf 963880277192048712)) (node (node (lf 101717107859607) (lf 134154512400466) (lf 101717107859607) (lf 101717107859607)) (lf 7315726437) (lf 3228021) (lf 9150566962934502342742)) (node (lf 57729259986953) (lf 7584194665) (lf 14227767320) (lf 778308))) (node (node (node (lf 44531361882121) (lf 828753594659684372) (lf 44531361882121) (lf 44531361882121)) (lf 114912791167120) (lf 114852675792889672121417788) (lf 136351656640566)) (node (node (lf 123156108116112) (lf 9002947957855609290808) (lf 123156108116112) (lf 123156108116112)) (lf 68725987057741) (lf 3162407) (lf 9150566955237920948296)) (node (lf 1515702) (lf 16577781959) (lf 426019) (lf 14965440524)) (node (lf 129207314800843) (lf 68727597867123) (lf 1008892084880834588) (lf 14966980688))) (node (node (node (lf 10330428900450345598996) (lf 115454224400404) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 133055538446547) (lf 9445872513900345000124) (lf 13825065036)) (node (node (lf 1925291) (lf 9002947960054632546364) (lf 1925291) (lf 1925291)) (lf 1008927827197329564) (lf 3342663) (lf 1008923970718318668)) (node (lf 12685107357) (lf 7315742795) (lf 900799095412162576) (lf 778260)) (node (lf 59928820162629) (lf 8121147507) (lf 954848888547278876) (lf 98312))) (node (node (node (lf 85837127663781805736280076) (lf 1062970465587003412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1761367) (lf 2056415) (lf 119860995244116)) (node (node (lf 1466419) (lf 14764703812) (lf 1466419) (lf 1466419)) (lf 106390194929471084095471648) (lf 3440993) (lf 963883577471844430)) (node (lf 56630687948871) (lf 62129722662989) (lf 9150548910053085855760) (lf 1062972119552196658)) (node (lf 8781650092566125297862) (lf 13872496543863466164280) (lf 9150593952646429409308) (lf 4563566604)))) (node (node (node (node (lf 2885787659) (lf 134148203773964) (lf 2885787659) (lf 2885787659)) (lf 62127843418129) (lf 16980599003) (lf 14630469684)) (node (node (lf 1269903) (lf 909828284765208632) (lf 1269903) (lf 1269903)) (lf 53332555817045) (lf 3293443) (lf 1117002666804346952)) (node (node (lf 1107986675685179542) (lf 134156257230956) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 7315693637) (lf 3424633) (lf 1135024762163953750)) (node (lf 57729796874249) (lf 7852679251) (lf 917528) (lf 129749620613188))) (node (node (node (lf 13959831694) (lf 11945787412) (lf 13959831694) (lf 13959831694)) (lf 50033618214931) (lf 139105067180253) (lf 12482871354)) (node (node (lf 10847144904496058220550) (lf 127555697705016) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 68725718556701) (lf 3424565) (lf 954876376337989708)) (node (lf 94905178124558541550665754) (lf 1908841) (lf 702640709391581200) (lf 778252)) (node (lf 15705260235) (lf 112434528969722038816768052) (lf 10469605404) (lf 1099000918718709842))) (node (node (node (lf 3959660571) (lf 134148203773972) (lf 3959660571) (lf 3959660571)) (lf 51132995624981) (lf 1056863) (lf 15033172044)) (node (node (lf 15906349227) (lf 8707908141265799938108) (lf 15906349227) (lf 15906349227)) (lf 1826911) (lf 3359055) (lf 1008926169741606988)) (node (lf 516155) (lf 16846266603) (lf 963849490866470928) (lf 129757338238996)) (node (lf 59929625468997) (lf 16712130803) (lf 85769423781916) (lf 11140382728))) (node (node (node (lf 120957017759898) (lf 127554489745446) (lf 120957017759898) (lf 120957017759898)) (lf 999917328870719638) (lf 8658067577) (lf 138552693194836)) (node (node (lf 16241868979) (lf 1062970465587003460) (lf 16241868979) (lf 16241868979)) (lf 1153045214564942032) (lf 3539297) (lf 981897975981359182)) (node (lf 98531217821732469624815622) (lf 16980484331) (lf 1008885488885170192) (lf 14966784056)) (node (lf 8781650092016033906830) (lf 136905775554745) (lf 109955995041832) (lf 129749619998732)))) (node (node (node (node (lf 42333143965709) (lf 1062960569982205964) (lf 42333143965709) (lf 42333143965709)) (lf 62128917192721) (lf 16846250203) (lf 16912449588)) (node (node (lf 1826959) (lf 990893079265837112) (lf 1826959) (lf 1826959)) (lf 51133398294605) (lf 3178765) (lf 927851481917931592)) (node (lf 31339772813337) (lf 7986798663) (lf 3219847) (lf 9298167939321234718810)) (node (lf 15570903238) (lf 16443662547) (lf 981894675969933336) (lf 1062958370959122502))) (node (node (node (lf 29139004497941) (lf 945857082320945172) (lf 29139004497941) (lf 29139004497941)) (lf 120410953392339) (lf 141304224719037) (lf 136351925076026)) (node (node (lf 7046766631) (lf 12617023548) (lf 7046766631) (lf 7046766631)) (lf 123709890977949) (lf 3547567) (lf 113257214492748)) (node (lf 1126003273486450858) (lf 62129453998121) (lf 9664102416) (lf 122607492284436)) (node (lf 44535388921869) (lf 136905641320661) (lf 119857237147676) (lf 15571083368))) (node (node (node (lf 14698127515) (lf 1098992666072973332) (lf 14698127515) (lf 14698127515)) (lf 64327672045637) (lf 909407) (lf 116562057658446)) (node (node (lf 16040419495) (lf 990902974870536260) (lf 16040419495) (lf 16040419495)) (lf 778319) (lf 3195219) (lf 123152819290188)) (node (lf 680003) (lf 16040943787) (lf 7822347307946563190800) (lf 1004406082405629994)) (node (lf 1695823) (lf 16577880279) (lf 8043735265026314502172) (lf 1044938474622779400))) (node (node (node (lf 120958896832669) (lf 9002839868166017318962) (lf 120958896832669) (lf 120958896832669)) (lf 104576584825608357357961242) (lf 8658034785) (lf 14630649946)) (node (node (lf 64325524299827) (lf 127556637229126) (lf 64325524299827) (lf 64325524299827)) (lf 876645) (lf 3178857) (lf 9298167932724164952142)) (node (lf 127008023109831) (lf 7584211023) (lf 327704) (lf 909830485197799484)) (node (lf 62127843434573) (lf 136905641238713) (lf 622632) (lf 12348489740)))) (node (node (node (node (lf 13892722831) (lf 15838576652) (lf 13892722831) (lf 13892722831)) (lf 123709085573265) (lf 2072701) (lf 123151745384500)) (node (node (lf 6509830169) (lf 111063023042616) (lf 6509830169) (lf 6509830169)) (lf 68725718605853) (lf 3375389) (lf 8265105225299742343240)) (node (lf 31339638497305) (lf 15638257863) (lf 3539325) (lf 778248)) (node (lf 50033081294923) (lf 16846315731) (lf 1008922871206674456) (lf 990902975072010314))) (node (node (node (lf 3691192343) (lf 936852081955274772) (lf 3691192343) (lf 3691192343)) (lf 1089990970954121427) (lf 139104664527037) (lf 113263120072776)) (node (node (lf 7046766601) (lf 8707773033276978577468) (lf 7046766601) (lf 7046766601)) (lf 139103322218709) (lf 3260741) (lf 981901273039798348)) (node (lf 33539064504349) (lf 136355080093896) (lf 113259361976336) (lf 122608834625556)) (node (lf 59929625469003) (lf 138555110105330) (lf 138548935098396) (lf 16376389748))) (node (node (node (lf 33537050976269) (lf 14764703764) (lf 33537050976269) (lf 33537050976269)) (lf 134705007206611) (lf 2105583) (lf 13825343566)) (node (node (lf 15973302414) (lf 1062963868517138500) (lf 15973302414) (lf 15973302414)) (lf 1827023) (lf 3473755) (lf 8043735292514105196622)) (node (lf 11953940561512800755778) (lf 9224444023324234301610) (lf 9298086833846011674640) (lf 122607492431922)) (node (lf 131405532717255) (lf 16577650871) (lf 8265105201110486532124) (lf 13288128520))) (node (node (node (lf 221207) (lf 11945934898) (lf 221207) (lf 221207)) (lf 138003542139083) (lf 17249018081) (lf 16912449648)) (node (node (lf 64325255864341) (lf 134153975529546) (lf 64325255864341) (lf 64325255864341)) (lf 1925351) (lf 3285391) (lf 963886876006727764)) (node (lf 44535120453701) (lf 1958119) (lf 12482723864) (lf 990895278490615868)) (node (lf 62128917192783) (lf 1153058410315284664) (lf 16912449576) (lf 909830483788398604))))) (node (node (node (node (node (lf 4764803079) (lf 557068) (lf 4764803079) (lf 4764803079)) (lf 44535388905489) (lf 8255135803) (lf 13825065012)) (node (node (lf 1319055) (lf 8560136028093227171896) (lf 1319055) (lf 1319055)) (lf 9224371956933029609626) (lf 3219847) (lf 981894675969966152)) (node (node (lf 135802102669479) (lf 9003002015344788996178) (lf 135802102669479) (lf 135802102669479)) (lf 7852597349) (lf 3277173) (lf 1008923971792142422)) (node (lf 57729796874309) (lf 7584194641) (lf 14362001432) (lf 1826884))) (node (node (node (lf 5435957261) (lf 828760191729549332) (lf 5435957261) (lf 5435957261)) (lf 123159329751184) (lf 139105067245805) (lf 900819986133090358)) (node (node (lf 319523) (lf 115461069619256) (lf 319523) (lf 319523)) (lf 53332555702301) (lf 3162411) (lf 9298140907827865796680)) (node (lf 16644513974) (lf 16577781927) (lf 548916) (lf 122607492284428)) (node (lf 128657491869899) (lf 68727597867093) (lf 8264961085922410414108) (lf 14093639762))) (node (node (node (lf 10330428896601853558792) (lf 557076) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1744981) (lf 9335178535360133824700) (lf 14227767372)) (node (node (lf 15772115115) (lf 120958896275516) (lf 15772115115) (lf 15772115115)) (lf 1135030266232520860) (lf 3424585) (lf 117655261069388)) (node (lf 16980091067) (lf 7315742763) (lf 8043681215233716191248) (lf 1826836)) (node (lf 44535388872717) (lf 8121147495) (lf 963856087936237596) (lf 101158828015624))) (node (node (node (lf 121508719730843) (lf 1098999263142838292) (lf 121508719730843) (lf 121508719730843)) (lf 135804116164807) (lf 2023663) (lf 123159530176596)) (node (node (lf 133603213631667) (lf 15570108484) (lf 133603213631667) (lf 133603213631667)) (lf 12987084341976450596896) (lf 3473761) (lf 9150548944137946316878)) (node (lf 98531217821735768226848834) (lf 68727060930637) (lf 9298122862643030704144) (lf 1099000916571226162)) (node (lf 8191291231262545068174) (lf 13872528070710259417144) (lf 9298167905236374257692) (lf 111055640625164)))) (node (node (node (node (lf 5033271307) (lf 936859778536783884) (lf 5033271307) (lf 5033271307)) (lf 62128917192777) (lf 16980598971) (lf 15033172020)) (node (node (lf 1826971) (lf 936849882932084792) (lf 1826971) (lf 1826971)) (lf 53332555817037) (lf 3178761) (lf 1135017065582264392)) (node (lf 1107986125593821334) (lf 7852564549) (lf 3449251) (lf 9298276023513268551766)) (node (lf 12101532530700077023300) (lf 7852679219) (lf 16643981336) (lf 134155384815684))) (node (node (node (lf 114359947894926) (lf 846777889042399252) (lf 114359947894926) (lf 114359947894926)) (lf 102157552558725185994768402) (lf 139105067049149) (lf 116560715481146)) (node (node (lf 15503646887) (lf 129754720993336) (lf 15503646887) (lf 15503646887)) (lf 68725718491165) (lf 3359035) (lf 963883575726948428)) (node (lf 94905178124558541550600218) (lf 62129454243913) (lf 7895909104260166680592) (lf 1826828)) (node (lf 128657491869899) (lf 112434676543674628493180980) (lf 113260167282716) (lf 14764728412))) (node (node (node (lf 6107144219) (lf 13556596756) (lf 6107144219) (lf 6107144219)) (lf 64327135158341) (lf 1007711) (lf 917580)) (node (node (lf 1941693) (lf 13288128580) (lf 1941693) (lf 1941693)) (lf 794719) (lf 3457359) (lf 119854284357708)) (node (lf 565315) (lf 15906726091) (lf 981863889644388368) (lf 134155384815636)) (node (lf 51132458639373) (lf 16712130791) (lf 1116978477548535836) (lf 846777889042399240))) (node (node (node (lf 990895282853224602) (lf 101166478721066) (lf 990895282853224602) (lf 990895282853224602)) (lf 1108007568553951382) (lf 8658067569) (lf 119861129461846)) (node (node (lf 31339638579221) (lf 1098999263142838340) (lf 31339638579221) (lf 31339638579221)) (lf 1013431976714698912) (lf 3260771) (lf 9150566958536455831630)) (node (lf 118211393167559) (lf 16913375466) (lf 10469212184) (lf 103360468910140)) (node (lf 1712209) (lf 136905775456441) (lf 12214255656) (lf 97861098684428)))) (node (node (node (node (lf 1207006482650996746) (lf 1098989367538040844) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 101553901350691461298487368) (lf 16846250171) (lf 109956263641140)) (node (node (lf 999887088542466190) (lf 1062950674377506872) (lf 999887088542466190) (lf 999887088542466190)) (lf 51133398294557) (lf 3326221) (lf 7896161336625625464904)) (node (lf 66524279136309) (lf 6912794663) (lf 3375485) (lf 14965440520)) (node (lf 127557309112518) (lf 16443662515) (lf 119852807847960) (lf 1099000917913403462))) (node (node (node (lf 46731190542357) (lf 12348489748) (lf 46731190542357) (lf 46731190542357)) (lf 133605092925651) (lf 141304224653533) (lf 138550948364346)) (node (node (lf 57727112241161) (lf 1062952873400762428) (lf 57727112241161) (lf 57727112241161)) (lf 139103053766869) (lf 3178821) (lf 1117005965339246668)) (node (lf 1126003273486385306) (lf 108807456308923179341512744) (lf 102264245534736) (lf 122608163454996)) (node (lf 51132458688581) (lf 139104664576213) (lf 123155772080156) (lf 15838576735))) (node (node (node (lf 14698373275) (lf 14093533204) (lf 14698373275) (lf 14698373275)) (lf 51132995510293) (lf 115457138689183988937637950) (lf 117661569302606)) (node (node (lf 16040386703) (lf 1062960569982206020) (lf 16040386703) (lf 16040386703)) (lf 1843423) (lf 3277139) (lf 1117015860944044108)) (node (lf 46734412161093) (lf 16846250187) (lf 7896134284241535614992) (lf 93464864260138)) (node (lf 100949364644900102929465358) (lf 16577880247) (lf 8265096193911231774748) (lf 1062952873400696840))) (node (node (node (lf 270359) (lf 7674692309255023198258) (lf 270359) (lf 270359)) (lf 104576584825608357357895706) (lf 8657969249) (lf 136354072559706)) (node (node (lf 64324987412501) (lf 129755660517446) (lf 64324987412501) (lf 64324987412501)) (lf 942181) (lf 3211625) (lf 1117005965339525198)) (node (lf 126457663258823) (lf 16040943823) (lf 426008) (lf 1004413780195098684)) (node (lf 44535523155985) (lf 141303956185273) (lf 14227767336) (lf 990893079265738764)))) (node (node (node (node (lf 1695887) (lf 16375513100) (lf 1695887) (lf 1695887)) (lf 123709085524113) (lf 68727329366077) (lf 1008919572671742004)) (node (node (lf 10805813393) (lf 8117477220718175928376) (lf 10805813393) (lf 10805813393)) (lf 53332555767885) (lf 3391773) (lf 963880278936961096)) (node (lf 66524279119913) (lf 15638257831) (lf 3383707) (lf 1826824)) (node (lf 58829979623499) (lf 16846315699) (lf 10469310492) (lf 1062960569982378058))) (node (node (node (lf 5838675991) (lf 12616957972) (lf 5838675991) (lf 5838675991)) (lf 119861130461395) (lf 139104127525053) (lf 116561655005256)) (node (node (lf 1400875) (lf 114361826410556) (lf 1400875) (lf 1400875)) (lf 123709890928797) (lf 3342661) (lf 1008922871206674508)) (node (lf 68723570860085) (lf 16644907238) (lf 116557896908816) (lf 111057050353684)) (node (lf 51132458688525) (lf 136355885498580) (lf 900805692481929244) (lf 1062970465587028060))) (node (node (node (lf 51129237020685) (lf 15838576660) (lf 51129237020685) (lf 51129237020685)) (lf 14765695186) (lf 2105567) (lf 136353267253326)) (node (node (lf 15973269646) (lf 14093533252) (lf 15973269646) (lf 15973269646)) (lf 1843297) (lf 3318163) (lf 8265096221399022469198)) (node (lf 11953940565910847266882) (lf 1941613) (lf 7896161305839299887120) (lf 1004411580500721714)) (node (lf 113813078204559) (lf 2039929) (lf 8265123215508996046876) (lf 13959299080))) (node (node (node (lf 778267) (lf 1062947375842623538) (lf 778267) (lf 778267)) (lf 138003407855819) (lf 141304157634784) (lf 138555109113976)) (node (node (lf 64325524299797) (lf 8707854105766852788298) (lf 64325524299797) (lf 64325524299797)) (lf 1990887) (lf 3441009) (lf 8265123246295321624660)) (node (lf 57729259987013) (lf 1958095) (lf 13422362648) (lf 1062972120223285308)) (node (lf 53331750412305) (lf 1121531563521933496) (lf 12214255668) (lf 12616957964))))))
set_option maxRecDepth 524288 in
private def p13893 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x264e0af88dd0015264617e836e931f0eec2f4c30106dd126e24d8044873f0e7c2f4498d87c2184a19cc301077906861a481a0824f049c19c498b83b213da0b3c31102cd26261a7836e925f003400c412787be049a0b6c1850622001c0b643ad82fe0c44497438f871e0eb21cfc5eb023215da1cdc39f073510962028424930f13240f581a5129526161138198926311f41fe412d809a101409648ff828e24c2228c4e509ce143427e83e708a20e2a1e4c3c907c523560de81bf11aa074447f498391f620740dd88e88bc30a94153828f0bc1206e40d88e48bb30a94153829f0bb12606029813692ff0dfc00f81ea929b101c4a6497d846a09ba4bbc37f12ed25ee048810e92f300d404c80628a1f11c42874977803e037a4bac45908ba0a1c251c08d0991108e2518422893f0aa424f4973811a0a1a4b8c2351225144e00f851292df005c4b6c497097d25ae24384b892d3232c41f825b1169136e26d84e291bf11ec46f412f809a0504097496782c607b227dc49709f525961ea846a87370e6c2354963882e04da4b0c391077d257e061851d011a24c24aec2a908e20b924adc463026d04be202812e92b30134032880f09c60b824abc2b305e12556203819d04ed254e0f782ec92a3006c28ec0c301b9128e251851c929f0144203812e929b014413b494b82e20c0a287c50f05c9252605082f2805702340154927806e018a48dc09b05c9246600d80dc91bf0b0428a4521890212da28fc0a305e1146e10f851981460bca28ac0a105e1144e1bf80dc897b122c25e450f884a13c427145078006123217dc4ef05f513b60b78270896312c42764503874203b2280c42306161092279c0a909e5137e16b88de837f07040df44b5829e249a259c3491231068e23c891a818302a4060415382a6068a172c2cf05c9059e0a8816682db05440b640ad814e02b20d0c153034105760a7815c82c3053c0b0423182aa08c20b4c15102d105ae0a8816a845f0554117427785a209da0ebc2d503ad12c625a84b0892f12cc24b44938966124a001c4df000513f62818500899f140c26744ad8a1e12b2263c50f098d13c628d851889b7146c26d44d98a3e1362266c51f099912be28f84ae89df13f428344d18a2a1342240c5130901134e28984d288af148422b42fb89de0bea246c4f105f5000e2468002891312240014485890a000a240c4810005127e04d82cf05ca138c28d849f009a018c28c8405084613844a3c51f095e03dc096412b829a04aa096c14d025904be0a6812e84eb0b4413a41fb840a07ea119c15504650b8e16782e285c30b3c170491185b224424a2c3a1048924760a6891c89d70b6427541ed85ba07b2140c2d90501079e16e81e683cb0b740f241eb85ba07aa139c2db04e509c616d827084df0b6c137426b85b609aa136c2db04d90bc616b82f085130b64144428585b20a12141c2d905050a1e16c828685df0b5c17742ed85ae0bb2489c2db1225250e02284e50933143c24c4941924a02c418f8194927f030c09940d788d6035c04b4939865205e240cc8191271057e0a7815e91bf0af4178485790ae094c127884690af215c12d88de91c3094c470493d813613b403184a3896a128a173c2cf05cd24ee272850d8a1e143249cc2cf01360a8c1714907863e0cfa40bc1b903a2205a477c86711de094448349378742090249ac2db07b205cc13849338e9e1eb4128878e89e70d1c00682fb018213cc255c4b3095508f616c82db04790c8e193832308d524c62078136925f0c2419c48f581b620861be83790605056e0a7815a9027204c4738185119d204e0c5818111e920263fa80430fd106f640981bd101206e441041bd902606f40db880a925b062c184815e837b06f4409c815102607344014117822e24b42ff811b0c2524b608b85769257118422c8400925311bc21148ed87260e5c09c41bf837e06ec4764927861a0582492c3290161248e01d806283d30b5c10e801d03d12486205847908d500c60518030923f0fbc1fb846a91f30c0c1d9836e91bb124425c48d1803e05e240cc4e3101f146c24f440b881610241814031803600c2402c80f11ba2014468480f901e06ec0dc8818901f23e40e8880e900b07040dc880489eb0b7400f84f489d7104411c8284805b006c01644e989d613a248ec40700a204b248dc3b9088901d61d080ea80e701cc0418074892314542484403814e0c4c05b800501590ffe201845b07fd246600880c08a1312ec27cc50909f1245e1ee80410215245601187d092270f74020826e8a230fac1f8846a8937126c27585109223103414242f385ae0bca312c31f020b041405844f786b606aa27ac37f03d1112616e837f03d9111e22384590891132616e81e88983144c26444838906130226bc4c10a2613d2253c513094d122e24584d6890f121c27b44c3890e130a252c5130949145e257851f0a2d045e3128121022e15ea312c625022a163a44fc8930492229a446c88d112a06ec44f488d837e073c446490f80aa06b2450c90f11420744446490f838206ec44b48b383a222ca2acc17f03161f721c3c387071223322a2c5590d2607ec10ac689042a15120fdc20f03f61aca2acc5590daa154c108868a8ab31564484c6a90416152a2acc203040e07c42ac4693840a08240fa86929037206c40e81cf1211206e0e881cd1035) (q (ReplayFast.packedGroup 6 0x5da4f1c3d904e10e661ce839908d527861c9839108d51db63b6809693bf0f3c1e6830293bb0db418149db857a0bb24ecc3d1139705bc276809103d5265e19d840a91af11e422048a98766176a40ac3d104e112d60e884b4864b0c94235480b83060cf2402c2ff02ed200e1ab81a68de70b0c22342e385c6245a36ac45908c20fe20b1c1630f691ad623e82f284070bf41a6891f067d07ee23e851a83970c8418141b5900a06d40e281cb0366200a0fcc5f50ca2048c2c041b583f206d40e388d683f3202c0d8881483e3080c0fd81f103f21ad2101c1fb0daa07c60fd820303e21bca44cc08b0509224614d82a70dfd20d61aa80d089cf11dc27382e49063228c3e8818d11591a06340868a834300440d044ef906220ec1278834895313bc2544403816e100a34ac69504b6094445446959132094c44846938d261a22320c1f30d2912c61d08242841f12c4320864d041e18ea320c209040a19024acc09b12b11af614986bc91ab265c4e546938d261aa242cc859049e2122340c1fd0d0112c63278643040619e2029c0c300a6051409b412f8f7a12c409744ff92fa0b1a1e4c47509fe0f220dfc2b7088106f60de88d5037e074c0e788d693af0ad428a49d58f4a20da493c2ad124d0f9e1f3812e93a704f409f85bc93a30d2c1b74853827e18ca210c4f108411f7e3ef885311452216452883301fe22124e7c13d0c5522264448385110d19ee2db8631028219ea461c2930c9522ee3ff88bb037622d2031c03500c5230646183851181212e0dd884a820300d408049cd8c2218cc09e85b8932f026c04e856e9207232445a818b0fa5127e01a899682fb05f424f87de91b71f7c46d818b1205214e0218852932f11dc031488b810a265a43ac0f310e921ce33e85b9028218ca417c88b105e03dc43949cb8b1602642db4517872e145a4e0c9c11396196c0fa864c939707f41048644853b0abc14e86cc939304e40a549c786a606aa2bcc01d044100ee2b9803b0af1204e12f8263072a0ef228bc2e704c111b609085ea807b046c01e442583e60b82017c085005d0f9e28b8424807b11b404c8037074e00f2095c09b009a204c258812a87970c641a0403d807a0f2c1f349c5810a09ba017c091005d248e026813d124524ee49d83e485c7140c489406381320b8c27284e30932203c031804493770c6419f490186320cf238fc37b0e3d22f645e8901116d112e457889303a21fd2087c041021e244c173c3a10605012604e82e70092139213ac40700a209d21f4c17903290f961f4844b07c9126e0e9880687cf126c1f142e788ea0b9a024c03d0932143402480bd07cd24f649e82e482db001c0b684c5898a002a1c5c33107151246107849091ef020c14248f3857a098a248c09d11e5121600584910909204e23b82e6875f0bec1d7455990261562479c47709ce0b9a3f1c7e1070a1f8a450c8a10ff21fc40dc87f2893f23cc0c088da80af015c121407d805226ec01640778fc623a40c088f6809707bc1794047809601dc023406380fa018a238c471093d270e49c88d101b12706327867903e619724dfc057027115663f085590fb126f61bf82208063087401849bb814608824dcc475013a0b9a4a1c94305cd265e0488028857f0afc113496d88ba119c1fc48dd803600a21f3c3cb07cd1ff600588dd02b913fe49d82e6871711cc1e5838b07ce143427f44fd80360362273c4e709fa0e2a3fdc7fd03721fea480c1bb100123c6041808d0051208e47889010376208a201c18b000a100c247800a92bb027c0354337866e05724aac09f005124b60028997096d127e09f849e868b0c341a248cf80a225523eec2ab12d904b60a0812c8f7b026c4ae44df88f6137a2b6c14f125912ce05484b28aa700341a380c08aa309e40d6418386320c6c23540a181420bba0bec17d0312060c467417d8fba05f43ec42118aa2084410782030aa515463de856d040a15423dec213040e1b521cdc39b01d91e963d287bd0c1200d42c247bd807600dc2bb47a58ade168401c85b086b70d6c15d81ac8e3f0ddc18146d788c613222edc47907f1129604d8064879311d41e444938f4226bc3ac448385b60b6415382930d85088e16b82db05b2171c2ed828f0bb9058e0b1874684030d4406e41638f26058c19681950f0e129436b830902be12e424384bf092612dc24184a506121e4c38f80bd044608043d247a9818623fa252c4a50f0e096c3de44a5894a091c3d444a584a21e1a0b0c25102c1123e252848e936f11a404a80de898b124c26249b58e8226bc39946d782fe1e1a189c0c901b908f612e823c86230c4c18887928b9f173c14986d68447001c0bf830905ae0b74111802113251e4e16d82dd0ea224e43c9496d85ae0b6414b896c8f5308f43d4496d85461b3225ac92f12da12d2245c43b058d122624584889367027423a82e312760f9a4d8c61d0b460a4c30d4161837605824d7c2d905ba0d6c0d749ad872e03b24d5c2db05b225122cbc2930b2d08f61ca823c93530b6416e89a7869e069a4d2c41900ae04da4b5c1410af90cde4b583368057020c01549a3863e266a4d0c34f0355267e1ad81ac933b008c00781c1002d05ae1888185000e05aa4cdc1030161266610e817681d7040c075434583720d141b54997894a02b2100c18d0622001c19b800b040205aa4cac3950605) (ReplayFast.packedGroup 6 0x77c4f083a683d3069403f803103de083c0f48393060507a6166803100fe07a40f7820f0d3507a61ca828501161bc44f0407f80fe012e4a9804b03d20ac434341e9809601ec16986bb0dfa081410686970a36157a050c0a10f6d07961e1803083c70d9c3db41718f5609443c6407b80f605c403fc2d3059e19c203dc17105a20b4c0f782ed12921464337817105a60acc0f4858702e200c4227807f00f6113416985b307460b240a1860a82e307bc0b88087012200740f181e505e60b4416785690e2609fc4fd86a084ff0f4427641e583c605c4048824700620b4416783df00960794350896109d907960f1817100960b4416789fc809705c4043804a807b1a3c31385930b7e00f434641e382e2078c138827f03de09cc0f281a507b2265401843a783de1bb20e1c7af03861e1213fc1e303de05c4138869104e71184133821684e3024416681ef08d609c40ba841084e309cc13f81e483c705c4048846703c609c20e4c1c90f1207143df42c9855a108c49341c9838607243c6420f86f605d40f5417186fe05c40f781eb02de151a0b8c031059a07bc1bf84c903d606940ba89e1060502860e283830f1500c6164820f03de05c41798087010a00c405082cd03660e9c233871f047609ba1d3c41108d613241ea869a8593083c01881ef02e20bb4158851905aa0e9c10781ef02e200c417682b30a3202843dd82d5059a0b241e8841504f611ac4e884eb05aa1912275c7bb00621bd40d842c985921adc10684ea874f1b842aa820d0d5905c60f78031041e028422d823902e20b5432a82d5041e11ec0b8866105aa1eec107847d02e20e9c32f44eb8df20e9c37b42c98aba0e9c2ad4239856225f404282ee82e307bc05081710427117422d89ca82e307bc01880a10366083c23e817083670bfc0ba86ec82e30cf42a740a1841e0b5416980a102e2117423e847b0dce1c3c38586c9041a0d9c37d856482e307bc10782d505a614640b8820f006207bc17682b10a320b4c0d9855f0e561aea0d9c1ef006208e43dd41b1836206cc3c141e985a6159c27a86ca8143083c01887bb05aa0b4c0f786ef01420e9c0f482ed05e60acc04386e90dea13220f4c7bb01420e9c377820f00620b54169847b0dd21b2c30f86f503d102860f7820f00620b5416980a10db60ac417780a302e31b942ab820d0d5d0286377820f00620b4c0f7866305620b2417680a105de25d40418087014606944c484eb03d614bc2a686c70606084c0b886848a5f0b4c2978207041a252c34f452f85a6159c2b1852f06ce0abc3df46fb83d226243db466385a6198a377c3df041e00c43dd82d303de1174176851905660ac437789f90c3f0f7c1d389f709eb0834386420f80621eec0f7861f041e08e637a84f4841f187c10782d3059e08e439c816f04c21bea39cc1ef12fe187a11cc20f03de064c30f820f00620b4c16781ef02de05c437d82390606069427a461f859e0b5401887bb121e1b7c30f86f58f0a093c12a87a704f21eba30fc2d5059e1eec018890f0dbe187c3dd82d5059e00c448786df13de1ce43d7461f8dea0ea430f490f859e0b5416986e3046a098239cc03105aa0b3c15d87390d651f062a486a9041a1a22376c71f03ca07ac0d2809113c60c0a36ec78503121c7236bc08b01221b5c14444bd897a1e1234dc1a50605085e04681df051100c6167803105a207bc10b82d30e060b54375869113e227d2348c26d04d6024423381ea8ad724043d9403180621a1a20ac6b507a22712018c2d505a219642b5821704d60b440b78031082915ae10b81ef08b60bcc042826d0a320b442b5816f082915ae16a856a842f085c343c2d305a219ba164c47b13b5085e10b81ef13fe0b2416a816f0ad70b4432c42c985aa0b4416482f308b611742b5827085930b541688085010e09c423382c88ad70244164c1eb0cb1085e16489ff1402085c16a82d105a607bc2a3845d08fa11ec20a856b0d361a4435186a70d0e08dc0f481eb06ce05d419e8303069e1f022b5c2d505a207bc2a7833d063a07ac35882050dd9153e10b87b28a8f27fc0f782d10a321052164c2d103de1eec4ff8a010592105620a86a30a8e1a1a20ac4150ad608142a74415840e084c36742c9859a1464051845d08fa11ec1778415059208fc12181e903d60c04134890f012d105616a82d1082a1b72500c2d505a2280450186910d0e00742a3c20d0a8d280e16a82d1040a084c358801d0a9d280616a82d10dda1a8c367801d040e15aa4ffc2cf05a227d416782d105aa1bac0f789f112fd27f600e856913f7081c36641e783ca079c2338973812209ca251c1e503ce118c4b9428185020a0c23184a28e730b3c16a85d30b3606c401b873893f3157c395c20d0df91bbe36486cb074e1aea20ac2d505a21bba0d9c1b30f1906c60e381b10e5510462088415060527de2b383a70ac927d635089f38d9a081438846f188ce077413946b986360f5418146b78d720e9c35b46ef8dde0e9c37849ef84b21d12268c34f0605085e4f78785042e071c39642178f760c1c16a82cf02ba12e41c484d1042d054e16a82d100220d240a949f185aa0b4416982cf0e0605bc37549ef830e1e124f6c2550f5d27ae3c281870f6512f60e287b682cf0b54169816682b709440ad84bd045f0b441698033045d27a623b82e493cf0f4c23549e58652))) (q (ReplayFast.packedGroup 6 0x1600280070f25155e3dc81d30e5d120e16b82d90906175c2e582950bbd120e16b82d90fba150c35f42238906088a2aac96b0add08c60198251046109b611a826c83d30cec181409b88ee246a027c04f013607a2119c0330465153e2068442855b0ab436c454d85620bc4042897c88eb05240394325863e0fc428889e106b20c0a13dc321064909161ce827b0489012623a804889df026c2774547828e257a0dfc40d037d061604e8184879b0f344544517805e1e8a212c09b1279046e17f85168093046c024429f83e21a4a04cc099124d061614f842482db06140b645438556224229fc5131385090e43f82430fdd14d60dd892e8a5f0f4c0924519806e00e42d1450f86fe271a285c3b908c2265c2ed4507879e0caa27fc1410c290a0e1448283081a0b2a1c3c669070e14fa1eac3d50b1913d628e808d127d13be151892289db118c222410d87a60432275c88d0fed08b6411881711b207044064051851e07cc028416582ca08b428344dd813a250a26dc09f11b9134608e81230c25133e1e983fc89930f4c08444bd930612f446981c1100d12f60dc81d11021129e01181bb001e0c340d944a388c211641fe444990ae23ac43082511209041e08380b0803f007c2244453886e10b4235444f89fe0b2a1f3c14107cd113614782a7053e175221ec2a90136143a211c27b0835108605186b4822b04542f7441582e6265415a43e386960d34235410f87ba043a1e1c3c30c210f562ba80e30a550f0e29a80e30bd50806410820106050eee3ff801711690e9e1e984790801030629d80c10be90e2e1d98302870f038c2fb438393a6081c0a1863686ef0e1c460436b88c6036a17ec85f04b6243217ac3df02510bce13c826083ef07dc32d427f860209fa060c0e30c9d005e0068017092a125c25384bf01820bd40ae42ef88762622176c9250a26245c49c42cd88f2110c23085da8593006c06f42b587a209ba142c33f11590a0613c84b084ff031447a421784ba085a13bc35704fa06b2139c1d913c909c64cf8513035109ae13e88028487074443e423983b205da10bc39504f2090a109c11b07150196026814100c9083e2fe80e30a85081e2d089d30b51081616d896480f30aac4914051833a101c02888cf03d2137403c84cf03ad07ae131855104c107a617284db04ed079e184818b132507961e9840083c71a5427741e186de077617e833e83970f4c08541c9868e0daa0e2c5c50d820aa435f41c38152003424041b392de05720d8c20913d1020e1e8826a80ff0ed4181403d86fa11aa018c09f00e100be01782d505a219640f7807f0dba00c401e82ff0366021401782d5010624d431e4083805e0b541698656807b00bc16a82d3007a195c018839100fe07bc11c8031072a07bc03f81c5005e0b5420a898f097a191201ec1ef05a60b54018802f00fe070c0d98083038a104418181b1056208d401e81c90d5d071623d82b305d906c60f782d305aa00c4017807f03860b341dd847d05da09e432281b1069611ac1e88656838706cc04181c3038a0ac41dd84150cad0716142845905d9070e159891083670bcc17786b508660ac41dd40a186020f0203fc2d5059e00bc32d404b887a0dba01ec41109a20a1a017c04b014207bc109807f007a00bc22e82cf03660c0c0d284c9003a08443e040a185a601fc167803d005e012c22e81ef0d8a1c1c10682050ac21a7400e898680ff0b4c03f8649007a012c23d81ef01420ac44ba81a506de0722050c04b08f611f40f2407f806200bc025847b08fa07bc01e845b04720eea01ec04b05a20b4c16781ef007a1c0c03f82130d4101fe01e82d1059e27ca01ec031005e012c23d803d07be0ef201ec04b00fe012c01e845d05a20b3c0f7871313b227d203fc2d108fa19da01ec2d105a60b3c381847d0e0900be01e802f0d0d01ee19887b2805f012c017847b08fa00f4018839505fe117422d81ef00f605bc1378913067a0214177828b13d600c41d18453089e0b4422686a50d461a9c314859502360f8c3d9850b07061082017c2cf007a0b440f7804b08b61174018839505a61c0c03d816f0d421b34103856908b607bc017826e807b00f40e1807f009611640188395007a0a14045845b05a60b3c13786c480ff012c0f7845900620e5401e828501060bba01ec04b06020b3c01e82b1057201fc2e585990c3a00d43a2407f806210cc1b784bc807b012c0188433007a01fc16982cf0e0e1c2418086c506de078a03fc04b006210cc23e83c2807b012c0188433072a0bfc22e845908b607bc03d816f042e1324489807f08fa0ad44c4833d13d600f434180a10d3100f64f587b7007a07143c2407f806210cc18082ff08ba116416682cf078623e428889eb0d521aac0f1868880f725cc0f5404b806207bc03d804b00fe072c1ca839103ba079c0b781e10dae09ba0f0c03105a20b3416786ff0d420ed44f089eb065a15aa0eec03103960e5403f82cd03de27840ee869083bf00d431041cb83de01fc0e582cd0e3e06cc376841106060694264827308d5072e0e5807f009601ec01882d1059a0b3c0f786ff04ba1a440b781750d4227ac38f830303be11841e8880a83bf09bc04884c906ae11aa0e5c04b03960b441678672839701fc01881ef03be0a04251839504ce072c13884c883970ddc0e541df80fe00c416681e903c2) (q (ReplayFast.packedGroup 6 0xeb626b83ac8977208406f44b9815e0c0a239c3290a7d0f6612383d888a30fb40b1807e85270214035404f8526013a180c2a70ac1046e180811a882b105440a40d788e61142013c34b01ad005e013801683ff14ec0ff864c855f0a8415785d6896f23944758259108d12d6447883304b62292253c04d12f10aa632982a90b59113630b844d0d110e8e2bf80350b55093612683a311c507f608f81fd0bd9050e33681430b610486090866a84df049c13744978192272224ac3970781124e44380bd0f9d12362db860f027a18c2157c2ab055e1c02073c0e70269121e223854f0589120e27f8600890302742c0444d8d1e18e423885be874323bc1d088e103050a8616f85d90541091612282628543071415082a30ba10a9615282a70b79081610280888833277c20c8427011104c6098815e81cf039c09243d9926e112214bc52f07f10a3609186cd0d7e0a5c2e54123889a0a3208fc4d10246047c2c741238246184a195c3d90655048e091857688d70e2c22141ab835606d2234c7fb038222ca232c8b70fae062c4664245848a098222fc30f0215114e048862501bd10e602684248827105c20981e88207040c0938260885f119c22e83fc883f0c744f1441993be0fe21fdc419137d0f8e08183bc87b7027c0364327885e0c9a1ebc30f01110ea61d480da816f11e405b43a9812e02c21d1c25703050e860c1825b11dd0e6e1a684130605081610283d906050e6612d881e83ff07fc322435d882e0c0a1a4c8090f890d1e01c83a910c10cde1e68820864f10e4044432590962142191c7e50fda06e43f3431384b60964472431182ca05da187c3db07ae0c0a183c37d06f201fc4b642fd88f20fb401e838a85bb0d5c04442db85fa23a216cc3ed07e6022216bc351060508ce05e8232850f277c1fd428391e22572083c327020d09ee14182c484a711e4221424b8a26089a124c9df012508f6218810284670c2419b42318822200a063c0c706b9088e03f806e8407104414341c388f6255a0d0c3a101d5060e0c181a110b6095442241a18492092c426418390b2219a001c00306490596001827a82c7000c1f141618006114a01ec0030079057e001839a82ab000c405412780060e62081c00313c1035e0018202816f000c4f340ab8006060a053c00301ad025e0018322812b000c48f409380062482047c0030a210226001846a80e3000c04b406f93be0ff2021c5e10ac5004617f8340800b064c18e833e8007022404a802907860c4c049806f0f62000c002823d13561d9a002c093000a1d8c3ad871900221ed40b1875d016e0c4404980710e6900460498735006605543ae825104461c9c3af805d0302001c0088753135e032c3b084a70ec9004616c82dd096a070c3b28495134e14d43b040058006119404782d905ba1dec0088137000a088c07689ad0f2e0c043a787ad0e621d64391878f02a2001c0d7803300ba070c3d084950a690016232808f002204dc00180430e8e1ed44d687ad0eb21c8c3c7893302aa00cc054800d000a14842b6404388ca023c0088137000626b439840118022010a038c251125a15b2021c163015626da008c9af017e000c06582230022124c39887230f1e08b43e183a3001e0c3416b40118792010a001c74701fe1ca416c82db00e22514008874701fe1de4019838d02aa1ed41838311014e1d54054800d0206123400180050e35040e16c82dd068e0d242b8877e814f1d1c07f877105b20b6c038894500221d1c07f89af0eee003c3bc87b5060e058438d82d905b601c44a280110f6a062c00284b9090e12dc16c82db008601c44a280110e8e03fc3bc803302aa1ed418383110902029c3a88103017a049a038c0930eb603fc39a40118446107c07f87790e361dc4394877300e205541c6803304a60c3c003815f096e12fc26084d3092e08c411980110efe070c3aa89af133a1dda008c15505b20b744d380cb0eee1d541a48011037606840548164883f088c16c82dd0e6e1c5c39d87250e7a1d0c187824f0302057c25d84f9083e1d344d380cb0e821ccc00881bb05ad107e187841f03a20d140e489b48127024c079874687930fd4094409386261dea021c04301250c4e234809506250b5e01181b28087022404a802905ae1d1c07787270e32008c021852a85af0b5c23480950a3a26b21d1c7230f1e06043cb42d785ae03f407d8469012a0c4c39b42d788d202543a780f906261e02111c2db05ba088a148c31f0161088e18e817883fb17cc08e857e83470c7c1a040718e3606043b9406f85b2155c26e806f0aca161c1458089011e01c2037c58705160224047806f00e2120a037c28b0aae13742c3829108ca117c22283a305b20b5c044808f034607f4037855b0446157c2ae83c90b9d07f616d82d905ba1b0c358861b0d9e07f42b5429185b2155c14884dc8b0f13742ab82d90ace13742ab82d902920a4226ec55709b915c64d387768ad70e8c1dc83c90da1159e46185ac8acb165c2b84093812a024c044808f0ed90a4632982910c95137616b864c807f00fc26e43c9813a04841e445638ac2174414885c88ac30a4c15486d28abf155c16b82d9136115760fe85cd05261b3a241c55705b2120c146c28d05461af2146c5c9051a17122adc55705ae0b6416e86b10d660a4c2e145578ab6155c3cd455b836e1e1a2abc9a90aad) (ReplayFast.packedGroup 6 0xb2a0fbc36d049107d64ef84010676088a0f9c5b7051e16d20f8c43b08d907a645587f5039e224a0c6c3b7084e10c41cc417986da10dc143417783e20a7a075c30101d505861bd832a82ab0a2c0de413588f211aa070c0e10652009c065851301c2047c03981a1058204d2070c0e10196144c0f48984800b00140cc4137873604da09ac22703e612d4442860881c3009c0aa81e102ee032c0cc8219032a26444e880e1026a0584409417782aa039a077c0ef105d05860cc816107ba0e820b0c195033208640bc4155823e23cc01389d4826b0da448b40eb853a04d2070c8d112720382073c36f132202c413f40cd8422082203ec20f0cf9016607582ff1335015e2188288804f015c016805900ae009c0bd815480b3015c02c80cd004e05ec03e40a58a26088202cc057004e05ec05280e7014a032c02b802711e205ec1b7822112c600744aa8058814b0294013855906da0a4a073c21d132205dc2ac40a5804e02942ac407d8036144c03e40a5804e05ec05283b100ae136c0f7802706be044447883f902ba039c481415d92a2030c4ad40e783ee21cc0c6867b066214ba052c0cd07ad015e02b8027014a05ec1c140a580ae009c0bd81a30796089202bc05707620a541924059840e240a02bc02702f608a40c34027804e039c46f80e708f6029402b834107960c6c0b082a900af039c23d851b014a0f2407380a50196033c0f4899709ae0acc479827100ae0e1c06083d500b2057443580b30fb101660ae884706b200dc296405788f6135c15988f3070e144c1f789690892030402b84b1139a0f0c02c810505d6085410681f50a7907a64dd890701b505860b0851e804f009c05241358db20a6c38a40e7814a039c013413382660e1a073c0e709b6039c47887a901ce029409a81558796068c164413581ce029408783f507ee0cec09a80cf051904d605280e7021e00b419d83ef012623541b881ef00420cb41af828b087e0b0c0aa80cb0269055606a850f10e222ec1dd410f920e26ec16440e9884e10c40aa40a78c4a029a00fc2270322007a073c0a501d2103c073834307960252073c0e9081e051c1b680a5025207a406580e681d30aa41b680a502520cec1fa83fb0326032c06783c30a26060c0f982151346043c07443fb814a089c0948997024a0dfc05b42c3939a139c24640f5811603c2079c0f5119621840798882842b0b0c41e88c501ee21da104c21512120834104854881eb03d407f80f710f103d641680f5107d029605283b105290fe605188dc814b0c9405243a185d2058a112c97705920892154c5f307f214e2052c0cb01490a7e14f84c10412190214ac5e913220e8423641358a2613f4113412382460a5409a42a5854a0aa20c1c47303050fe6071864287af144c4f2880511e90b0e161882b01fe2202161c0f301ea21520c1c8f505fe14fa0a1c143040e015c0c141a1858611d2052c3b1014a274448c40a5819e0ec405281a10496274406e41a188da033c09486d512da0374046813707ad02961d880cf03420294194c9910bd20806100824b811a021c03541a182520fe41838328814b0ec413080a5019e04a41fc8307034213d41038513049606642a288be87f30c1c06d43d7840e25a41c343b186da1444094424b91ba092a1d0c45107790e0e1d0817c840f0e0c103432988a204941948506840f120c10343ab8c0a16b409e862c842b084410a868a873b1174276432b82ea0caa1ccc09713b90da61b4891286430c6c0b042ab81560cfa099c133118d0a362058444826b048c190828c8267232c12a88b480af2694258813502660e7402b4295851a0a5415585de855f0ccc06b41c5855e07121b4c4b1134a140a144c3b7084e05944ee4027804e0dba0aec3990376213c12d88fc81fb05741b440f188220a22077c0ef01fa03c441440ef908203bc43d439f922a1fd2119c18b04650e661cc87e886b31f64011880682bb14240ae41d383a60d640e781d111610d663fc81cd0fed0d5607a80ff104d09a61db830284cf0984134826683a7225c44a81d30fe109be2648112821b043408941ff883e0c0c35c826e83e707cc0ff423787f60b1a08ac23704c1044e0898114831b15542c84115822a0e7a0c3c8db031a1f840c387d8831b06340c488e684cf09841318267089d0c3e187810885ef07a41aa8359011d04661d882f70755045608a85748227044c2bb81190bfd0e8618e83408417119c4bd41f78b7618d40a0867e8287050c30441f383ee082c0f9853c83ef07dc2a043218a86175a149c4d30642106212cc431084e0f5a126c08b0525060e1d0818304b209320f2c47d03c90c96094812508fa0f4c1fc41b7911a13ac26e81b70fe5045608e811486470c8c19281c103a2210a283c0af0a0d14ae2958604834f0b740d3452f81ae26e21abc2dd0359044e08e81130af50d4e1a98357012a0772295c11d0b010bce179826285bb0d4c16e423f84f208fa19cc33906dd13060f884c088db02841b74105807a0414053411f823e15d423685fa8a4302dc0924511879a208420c44ff86b20d5416c445187e6114226ec88d0fe1058e0b1836e89af11e4222406f88f201ba269c3cd13b9134623e8226848309042244277938e09dc04444b9857601ca069c0c5097101c603880d3021913063408688897f0bfc19f4245848a025220cc4790831)))) (q (q (ReplayFast.packedGroup 6 0x16c44eb8664815f0d841d740ad82d6001c262409b92fa08d444c409981aa000a032c257042101264108918807f0524379402b88560ecc1064019807e00641ef80490056030c06081f9123217d4327837d06660a12024c4db018100ae04c80bf00ca07bc0158233007e00641ef864d0b5a17d432785810c5a02e4095804901ca0484311409980ca07bc015823300320f7c28982270442006c4aa891902f616b432681f90bea1174231837d06f20264087809b05160a8c22082690c8d026e1168604813300641ef81f9046619342d6802b0ca6026c3de864f0a52160431682af06660d8c0af89b312b204bc1d283c709e5019601680c0805704ec03280c1013200ac0ae406583de08cc00c806502f602b41af803d021e006c4aa809912a2026c32785f50c9a08f41b8833309cd02b609d80d10186030404cc01b12aa0eaa032c233044208a400e851312aa030c1d5403f85ea0066060803f0ca6006c4aa85ad039200b41fc88f103de08f4326809b05ca139425685f50c9e160400c89510186118c09c80ad0a561814072810080330b9427184f1101e138425783ab0c5a10140268471003204bc09680650a0224a404c855309520e3a04dc2a50c9900fe32880af018200142fa864f0b5a16042958605006a07b4316809b005a0fe444581ef0c9a11dc07e803f0266191c32483d112f9026e05780c1000a16b430281ed0c5a01341d585810c9e25e440784e3005a0fe40f7809b0c9902be3288223018217d426d8233015e160416580b50b961714150851903ed02d6165821503ee071415082ac815f03042fa83071232006c28e83ab017200b40f7888b018a02d40648903024a11341e980af043201fc227826284670fe40604223844619440608547003625541d582c9123217d405c82330766034c09242339232151c00d8955075608cc05cc0c9017108ce23c824c84470cdc3284215806a00dc30c40b5816a02f4059886c816b1f8405a87cc8023004425d421184aa21820d0c1ef071206820b1c6470cda0d9c33440ad840e04ec061845d08ce058c0684097885210cc04b400b804602cc056848f001502b60038317016602b2102c4b70626095c48541fd84f20d5a0fbc863017a1f2a0b9c1730329045621d811483eb0e8c30141dd804e10ba087c0270c76043c067803d013e07741d581ed818623c447f41dd848a124c2fa410f8c7600f4087863b06da11e419d89df11f20ff20e4c64f08de194a0d9c24704810686016854a8003062c1848000830f074402d40018ffa00040d94175869e15420a0c175010503ae07582048217240419e8321132102c6048810b0161048648381dd061d04560138437022a088c1b681f5120d0456016842d086e088c04b89dd0436065408a893881fb206427740b9892602ec05c87d48017001c0c0800a80e700f41a0405b83160e14182823305f203f200cc405028210f2007c121013e224c457830d0292112c3fa8073083a016c007889d06b60724437400f801e0d1427d801882f30d5443a883a828718044a6860c8243044c00283a7023d03362c281210c11027e23a817711be027c11480cd000a009c0bc88a3030e07f204fc17711be027c0a1417789b600f20afc93b137101ae1e581a301b500160d08004803f109c05588f8800b05240358005063a0d0419f840b032211e400f406b84220fac0a48073085210cc21d8089015620d41c540058292001423c806b08c2119c1e781f7088501ae0a4824b0972237c23c83fd004e083c1298357081e265c0f6815f02ee088410a81b502fa185a002c149049612e446f81dd068626ec0d681ed000a0a0c113401f80d6007c22141c9925e13ec0e4424d852e04a2124c3ff1319042608483970605091629585f4848709bc08f423d890219320e6c1cd103508e644f88aa839b073424d88e8839b073c0e6881c846f0c740c8823882c30ac411a854d05e2118447b40eb82c21042021c04301d508b6327849f0b0101ae04f802b00d5089610f89988447032c27e415182a2001c242421984360fa2108c4bf077d083e22e84630885045e116832304b6045a106c82105b107ce0f9860282f310ec0bc4209881e094a100c33107c907ce4e785aa83cb142c12941b788d222f20cbc3f50489050e0168579005104ce16f8567054e07ca08bc0f70485039e11b814a80af0b3c16982d50dc500f6067801f803e039c1b684270862015c1c589df0079015e0738133003e10c4213836d0556015c08b8259077e0dfc1cb830f122e24e40ca4117803e039c21d842708620aac02b8133022e0efc11e837f134206dc060405781ce007c0c683b700ae065c4bb84bb044e021c26f413381ce007c213836d05fa04a2073c01f08da007c09980cb0672050c03f834b069a023c073819882870bfc47a80af1281039e2f4899105ae039c28981e5044d04ce14a801e81d7081c463404381d6010c2e585e70532177a070c7d3017a232200fc0e10266007c1b68479004e07d200fc143067617a41b789d105ae0d3401382010286007c19d85e905ae0dbc0998193004e0d3407382610412099c0c14209849a260428181ca803f050c1b7834d067617a416b89d1004e007c100c93108fa0f4c1d4401f9312007a0a1c02707fd04ce013813306da01ba099c201019601cc0a181328403080449883d301cd08064c885e90402) (q (ReplayFast.packedGroup 6 0x27608381048137105c063400b801605e2025c3b90095025e0888242810711e40f2848680f70764110826b05d20c4202dc3b505ed00ce08f8006804b083c4a84017872e00cc1e0400d8252001a005c0fb01f22182003c7d10fea003445780071146224c0e381890196005c4374007800e22b400688af0fea224c01881a310d2002c44d801911261fd40dd8237113900361af80b2800f0034449800700b622ba006c44b000f1fd400388a3004a0cb403d88310341001e0418869065a224c0c5807b019621bc3fa839f017a02a40068001037607a444e82731136001c0b6815103ce09941158247047e229a041c893073e100a03dc8ad0fa21fd44498031030e22ba025c479037d010e0988088807b14840944031807a020c4c880cb009601ec06788f1131204dc10180310085020e01380cf0096020c04d803c8107025c1b6803d0096020c4ee838b072a047c11c801a812f0db4025809681370e7405d409784c609a4041c10f084e020a025c177007a01ec025843b13120b1c4c882cb04ba23c4078404b807a012c08a809702ea112400d4097809600f421b842d0196045404189dd02ee01ec16288f104f6049c11d84fd0a7e07744838194810702ac0b28194809700f42f4804a80f700f403d821f033101ee03d851b007901ee23e847b03c101be173845e80cb06dc00c40618356006202fc4290866022202ec3f91379015e0ed822080ab17ac2cf813d0be1012e065804880670e5c0a380ec8027004c22b402f886a10ac044400f839a0062002c00f000a11d42148027029203441258033005e04a2019c2ff012e12ea017c4ff026900160a48005001e027c1668128804312f400c401f836a006200ac4b7040a019442e40138f0a004c3c880150e8a094411784d50986035438e401580de04b400a82170f4d004e037812d002a085c3d38517002604b40ec801504d60ba41888165044a00f40bd87850e5a1d143db81d102b500563a2872d0f0a02743db87af002601bc096834f021e145400a87850e5a0b4416981cf00be17142e4809b0b8d00563c2874504ae1eba009c78505a20b3c00980150d42054c16882cf00261bfc16882cf0026005435087850e5a1b340e7802f0042007a00ac2d1059e015400985df05aa1bac28b872d04360054366402f8a2e0b4416782d500261bac0ec82d30e0601bc0bd87af04ba020c03d80e902410086009805500de0b4416786cd091604e200fc1210027006439680130f0a074400f802101fa1eda010c72d0f0a07440dd873f0f3e017406787748027007c02a85170f0a1cb4037802f08aa0b5416982cf0b9617742e981d1002614c410d85e30ae617040ab85d704ba25c42d382130bca020c15a814103b203d2009c72d0f0a0b3c02a85cb03a20b542e9852305a6177400f8517029e00840098229025e00f40b782790e961eac3ca81710066001c390401f80aa145c3c2806f05a60b3c07280570436012c2e585dd0b8204e40808157034a076c00f85d7021e0dbc0c680ea8097015c03080190f0a1cb403781cf027204043be81a50095015e02a87850e5a0b5416785d30d66166c02b81cf006e1d22072c0e500aa145c1678229007a040408585ca81cb039439640618e5a0174030874880af0b54167805704be1b7a085c72d0e96017c3df4055821604ac28b810b00aa057411488f107b5042e037810b08761e1439682d1059e057c36681bb13121e620afc06f02160ae40f8410b859e048415c810b0d7e16643a280390c39042e3c2810b0e5904863c2872d05a20b3c08586cc80ab1e1439682d505a20b3c37581210d66074402a827905720aec36f898902e21d2a02ac51705aa0b3c16886eb00aa0f6c1134121859e0b543c2872d02421aca0aec21b0079054e0ab86cc82731e1439681bb039e1e72097c7850e5a06ec0e8803d0f3d04b63c2872d02420062095c1010031026e0b0845b0135043e218836e821707443db41018f0a1cb40e881cf0f7d01ee16882cf0e2601ec3884015802a15a200fc34f01d226241f8801e8137116404d40fd85de01ba074c34f01d20dba037c72d00de039604e878480af0b541678057046a1b7a037c06f0f6d02ee065891880df145c39680e5003206ec3cc80270ed601bc3d987bb01ca01bc01380bb07c204043c881d907fe0b5432f40e5819e1eec01387690ede03ec03782490f1501be072810f0e5a01bc00c810b01fa1e12037c12b004e01bc1b7412b869e0d4409587830eae054c26584ab096504ae00c834f0e5a04860dd8798821f0b5416882cf007a086c0c8821f1116015c36f826d0dd504060bf83ad02cd03f60e787ae81cb1eec3c289ed0e5a093c00c81bb0f3205d43d34033845e00cc24440d585aa0b4c003818102d1033608981cb023d030600d8386817316740ef85d6816b06f400c40b38896006204ec1d1003101de044840d034d006e00d84db0f4a19ac06686690bee04a419987c7107202cc4838824803701dc01681ef0cd2199c2c2809d0036182426d86470b621e9415389e909c6203c47880a30c5e14743d4837902c60b2c1b78864814704f42534077884211f405182f1043a028c00d828b016a01dc23681dd0196037205ac6550c8e237c0e187a50cca09c40ce884e80ef07ec31f847d0cd219b40b1846f016a0f5c03b40b58caa191c05f80c309ee18bc47d83e7033a) (ReplayFast.packedGroup 6 0xc01b8035000e04742fc802f0692008c3e480f90fa6033c3f1400b840e052c000c0e10001000e001827f0016004c23383190022042403f811313a9004e00180df012202a4003400b80160046001842f01b6037c0468087012201c405e400d82360302005c0030016004404880a90075002e00580050006016c24a8097000d002e01a800301b6036406a8091018202a401b8039106d000e0d18043000600dc002803f0016051401a80c90a260d1c060804704c60bb4018801280070a441e9800b0192144c0068931004a2704001400d83460c7c1f580930132002c0a580e9001a0354410801711da022c3d280cd106d002e01a831f007a068c06880c30132002c0238029018100062fc80cb01920ddc4648385116e20043e98465004600040db898b09ee22e40ea80ac808f140c4d682608037156400d4003800601b2022c00309a100fe001807c807b000c039403780060f5201ac003078500c600182be805f000c299402d800614da012c003044d004e0be8193002500760d680b4803706540094015872e0ecc24b401380060aa2007c0c306d6014a006c08f067d000e016800f000602cc1f78007001e02cc1e981128007004c00d800f08ce116c001839107c60054006401389b6003c23389510006081c0a580310252047c009401b801e0f4c09283fe802b0fb41de400f89b6003c00183f9002a02141658057058e09f4044847f003601ec04782f280370fe400a808500ae000c4a881f50296081c41f4015806200840018031043613dc068800f07f2039c165811b0091004e2498012801f00c4007400984c6005406040038012006c1d98003009220840378124803704a400140138bf201544444003806600241d98821000600361e980bc8007002423c8031005e0344164800308010026004811f0012044423c84cf0226002601883f900360024002800d13aa049409483d30026235c206812300321e94432884903a21faa009c37f064d0036002800900620fe4243847900190026018803f0062002401b800c8013006c10d802503de004c00485ab0c7618ac32181f307460a9c02240098032004c0128031003a01440048047121900761ef800c8013004c1fc88d50036009401881ef00a2012c00482e1017600d427284e1098e136401e801d066a167a025c3f911aa00c40f7858f0b1a15bc2be804b08ee06c409e804d0b12138c203880f009e0704252404787f2235401881ef008e163c2c6856f0afa012c23b81b1027a01342c484e1084a101c4a3404787f2235401881ef05c21384257800901fe00d407b85bb0b52247402585b4801307bc1fc88d505c2138c40784e50932011c00485f10146167a028c133054e012c2dd403d8b7616a4025894d0b69007610d801d03de066c0dc818f00ba259a009c3f911aa091c00d821b004a107401881ef0c0618142bb85270a4a16843008611054e053423b81b109ca138427484c709b200f4309804b0c1a050c13a8407033e0144031811900ea1414197837309f2004c2488345062a063a031c025003618142d082a707f2235430881b109c2136401881ef083a091c10d86030aee149c292803d0c26012c0a18063037217ac00487da80eb04641c682fa80c700c4486405182b20d94474403d89ca143410083311366035c1e283c7061602ba00dc03100360144223820f04d600f40d48279056e078c06040518036014423c8063024a0f4c4e3807680c7052427b807513a9014600c801b025205244ea8051056e06a2028c03103a5006e00d8018808b11dc21c401b800a00c4022812907f20884041815502760014018803708f200940f7801b0c22181c2d0860108ee0dd40268051084a18340df87a4803700940028031006e11e400d865d0c6616e42c680a3093a203c26c84e3119e061433a81bf0181006e01281ef006200dc00283f911aa11e44f484e109c6136440780630b0615bc2be8079119e006c0df858880c707bc1fc800511aa00944f484e109b211dc09d8031006e11e403185a90b5e233c2da81bf0f4a0c8a022c03111420062012c019004a001a01bc1470411009601880370252012c0028045028e0092022c3f9091a183c2c586310b6e19cc026829b12f2127425784d9129e233c05f80aa806f00c41fc801b05b6183c1fc8005006202940948479090e032400283f9006e0294018812908f2121c0a3801b0b6e23543188079093a133425084990cf20e042c581ef0a26196c022819b064501160eb80810089029641b8037806e02e203dc17b00f61562042c0210063032c01883f9014901d606a891880df034c164406d8fbe0f52014c03107fe0cec2178449005201b403a4029800e044c1ff833b094610bc1e980b703961324058808500520f5403e8347078501b600a844907b20104171806f0502026a021c0eb07920cec1f58043000e044c13f810880870f2400380ed07d60fc403683971042010a036c3c9000e03b40648513067600c41f5809305220fc405881cb01ba022c0428463092e01b41228277097903b601880d105ee0e5c04c809681d70f24019403b8792001a01bc03b006e00e42d240938766208404940e9882624aa072c50301e503561bc842f06fa01fa063c0d90416036a05ec113000d02ee2c685b9006a1842005c00b01dd02ce08f800c8157144c32d40a9821a047a04fc8530c21))) (q (ReplayFast.packedGroup 4 0x1b544b680db01ba0234043801b013a0f5c02281988017000c0038001000a00fc0058011004e25a406880c1018a07ac032400b8002001c029800f0daa104c0d1400180060fb41f983c9000e001401f80270036002c00880010192144c0c183d703320494020841505ba028401880b4800300040684011806a027c09f85f101c600b2005c0c3028a0342003c003004e001c1e480110036002c068818307ae052c0b9801305b20de4410841501160052009c39306b9002e06183c9001500461f683c9004e0f34015882101a20b6402f80c5081a0072003c00700221b544b6801308f202dc06483a8802700444b686d5000e000c0a580c90a3a036c0468059092d004600180070022005c009803f006a0d1c01b4017804e0d4c1bc809b0295004e0018009018209840088013002e006401381af004100661588024802f0fdc1bf8513012a040c06280c30845004e00183f7004e007c1a98279035e0dfc28980950206030c20d401180060fbc0038009004e0c9c1bc837f0026030400880608027000c0138007028e1124281800907de00d41fb81fd022e0062008c2bd0049001e001802701a2031400383f70022083c129840908a607fc0d98197018100460018027006a0344061820712d203040728260800f000c01380d101861b54129800a8007) (q (ReplayFast.packedGroup 1 0xfdc1f7800900d601a4033833b002223d401b8125068e003406340118012001401f8027014e08c401b801f068e00c4060400f8016032428980030002) (ReplayFast.packedGroup 0 0xc0008032800704a4000c001000e001401f8003006a002c0648513001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13893 : (runProg 6 (evenMask 217) (s13893,get4 s13893 0) p13893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h44 h76 h82 h84 h87 h88 h90 h96 h102 h108 h114 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u86 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90) u114 114)
  have u66 := (R (R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90) u114 114)
  have u22 := (R u86 Z1076 86)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have good : Claims4 f s13893 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6990 u70 70),(R u1 Z8 1),(R u1 Z8 1)⟩,Z2040,(R Z3122 u108 108),(R (R (R Z5521 u32 32) u90 90) u96 96)⟩,⟨⟨(R u15 Z735 15),Z7617,(R u15 Z735 15),(R u15 Z735 15)⟩,Z2342,Z3317,(R Z5753 u102 102)⟩,⟨⟨(R Z1309 u18 18),Z7817,(R Z1309 u18 18),(R Z1309 u18 18)⟩,(R u113 Z2534 113),Z3829,Z5849⟩,⟨Z1822,(R u24 Z2863 24),(R (R (R (R Z5003 u32 32) u76 76) u96 96) u102 102),Z6532⟩⟩,⟨⟨⟨Z353,(R Z7032 u70 70),Z353,Z353⟩,(R (R Z2077 u102 102) u120 120),Z3198,(R Z5568 u90 90)⟩,⟨⟨(R u79 Z788 79),Z7665,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2360,Z3454,Z5779⟩,⟨Z1410,(R u113 Z2632 113),Z3885,(R Z6023 u68 68)⟩,⟨Z1894,(R u113 Z2958 113),(R (R (R Z5104 u32 32) u90 90) u96 96),Z6628⟩⟩,⟨⟨⟨(R u79 Z557 79),(R Z7127 u74 74),(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z2133 u73 73) u97 97),Z3224,(R (R Z5713 u32 32) u96 96)⟩,⟨⟨(R (R Z1046 u22 22) u23 23),Z7715,(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,Z2390,Z3642,(R Z5801 u102 102)⟩,⟨Z1510,(R (R (R Z2696 u84 84) u114 114) u120 120),(R (R Z4855 u32 32) u96 96),(R Z6140 u74 74)⟩,⟨Z1934,(R (R Z3016 u90 90) u114 114),Z5153,Z6703⟩⟩,⟨⟨⟨Z691,(R (R (R Z7166 u44 44) u74 74) u108 108),Z691,Z691⟩,(R (R (R Z2186 u74 74) u98 98) u108 108),(R u127 Z3253 127),(R (R Z5731 u32 32) u96 96)⟩,⟨⟨(R (R u87 Z1181 87) u95 95),(R Z7755 u98 98),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,(R Z2476 u44 44),Z3758,(R Z5820 u120 120)⟩,⟨(R Z1737 u2 2),Z2756,Z4890,Z6420⟩,⟨Z2019,Z3086,Z5186,(R (R (R Z6875 u44 44) u68 68) u108 108)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z6997 u70 70) u98 98),Z161,Z161⟩,Z2044,(R u127 Z3151 127),(R (R (R Z5535 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z746 79),Z7641,(R u79 Z746 79),(R u79 Z746 79)⟩,Z2347,Z3323,(R Z5757 u102 102)⟩,⟨⟨(R Z1389 u95 95),(R (R Z7844 u44 44) u108 108),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u49 Z2544 49),Z3854,Z5859⟩,⟨Z1831,(R u24 Z2878 24),(R (R (R Z5007 u32 32) u76 76) u96 96),(R Z6555 u98 98)⟩⟩,⟨⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),(R Z7096 u74 74),(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,(R (R Z2082 u102 102) u120 120),Z3209,Z5612⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7677,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2364,Z3522,(R Z5783 u120 120)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R u113 Z2636 113),(R (R (R Z4519 u32 32) u96 96) u102 102),(R Z6060 u70 70)⟩,⟨(R (R (R Z1919 u69 69) u97 97) u102 102),Z2984,(R (R Z5127 u32 32) u96 96),(R (R Z6656 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z590 u44 44),(R (R Z7133 u74 74) u98 98),(R Z590 u44 44),(R Z590 u44 44)⟩,Z2141,Z3229,(R (R (R Z5719 u32 32) u96 96) u102 102)⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),(R (R Z7724 u44 44) u108 108),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,(R Z2399 u102 102),Z3661,(R Z5805 u102 102)⟩,⟨(R u86 Z1546 86),(R u49 Z2719 49),Z4864,(R Z6155 u74 74)⟩,⟨Z1938,(R u63 Z3024 63),(R Z5160 u102 102),(R (R (R (R Z6743 u44 44) u68 68) u74 74) u108 108)⟩⟩,⟨⟨⟨Z713,(R (R Z7338 u44 44) u108 108),Z713,Z713⟩,Z2230,(R u127 Z3260 127),(R (R (R Z5735 u32 32) u96 96) u120 120)⟩,⟨⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R (R Z7761 u44 44) u98 98) u108 108),(R (R (R Z1282 u73 73) u81 81) u90 90),(R (R (R Z1282 u73 73) u81 81) u90 90)⟩,Z2494,Z3762,Z5827⟩,⟨Z1787,(R Z2776 u22 22),Z4894,(R Z6455 u98 98)⟩,⟨Z2027,(R Z3097 u44 44),(R (R Z5222 u84 84) u90 90),(R (R (R (R Z6896 u44 44) u70 70) u74 74) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),(R (R (R Z7011 u44 44) u70 70) u108 108),(R u1 Z213 1),(R u1 Z213 1)⟩,Z2048,(R u127 Z3162 127),(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120)⟩,⟨⟨(R u79 Z751 79),(R Z7646 u98 98),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2351,Z3352,Z5763⟩,⟨Z1394,(R u49 Z2597 49),Z3863,(R Z5863 u120 120)⟩,⟨Z1850,(R u113 Z2940 113),(R (R (R Z5011 u32 32) u76 76) u96 96),(R (R Z6583 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u88 88),(R (R Z7108 u74 74) u98 98),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,Z2107,Z3214,(R (R Z5659 u32 32) u96 96)⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z7683,(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,Z2375,Z3596,(R Z5791 u102 102)⟩,⟨Z1480,Z2664,Z4764,(R Z6100 u70 70)⟩,⟨Z1925,Z2991,(R (R Z5141 u32 32) u96 96),(R (R Z6676 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u15 Z634 15),(R Z7150 u74 74),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2145,(R u63 Z3241 63),(R (R (R Z5723 u32 32) u96 96) u102 102)⟩,⟨⟨(R (R u86 (R Z1126 u70 70) 86) u88 88),(R Z7741 u98 98),(R (R u86 (R Z1126 u70 70) 86) u88 88),(R (R u86 (R Z1126 u70 70) 86) u88 88)⟩,(R u63 (R u15 Z2417 15) 63),Z3690,(R Z5809 u102 102)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u113 Z2733 113),(R Z4872 u102 102),(R (R Z6276 u44 44) u108 108)⟩,⟨Z1943,(R u127 Z3050 127),(R Z5164 u102 102),(R (R (R Z6824 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R Z721 u70 70),(R (R Z7439 u44 44) u108 108),(R Z721 u70 70),(R Z721 u70 70)⟩,(R Z2240 u108 108),(R u63 Z3267 63),(R (R Z5739 u32 32) u96 96)⟩,⟨⟨Z1292,(R Z7768 u98 98),Z1292,Z1292⟩,(R Z2503 u108 108),Z3773,Z5831⟩,⟨Z1797,Z2806,(R (R Z4912 u76 76) u102 102),(R Z6496 u98 98)⟩,⟨Z2031,Z3108,(R (R (R Z5247 u32 32) u84 84) u96 96),(R (R Z6972 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u22 22),(R Z7020 u70 70),(R (R Z272 u2 2) u22 22),(R (R Z272 u2 2) u22 22)⟩,Z2061,(R u127 Z3166 127),(R (R Z5552 u90 90) u102 102)⟩,⟨⟨(R u15 Z759 15),(R Z7651 u98 98),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2356,Z3434,(R Z5771 u120 120)⟩,⟨Z1402,(R u113 Z2621 113),Z3874,(R Z5980 u68 68)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R u113 Z2952 113),(R (R Z5025 u76 76) u102 102),(R (R Z6611 u44 44) u108 108)⟩⟩,⟨⟨⟨Z475,(R Z7115 u74 74),Z475,Z475⟩,Z2115,Z3219,(R Z5663 u102 102)⟩,⟨⟨(R u24 Z987 24),Z7703,(R u24 Z987 24),(R u24 Z987 24)⟩,Z2381,Z3633,(R Z5795 u102 102)⟩,⟨(R Z1499 u95 95),Z2671,(R (R Z4849 u32 32) u96 96),(R (R Z6131 u74 74) u98 98)⟩,⟨Z1930,Z3003,(R (R (R Z5145 u32 32) u96 96) u120 120),(R (R Z6684 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z669 u69 69) u73 73),(R Z7159 u74 74),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z2155,(R u127 Z3248 127),(R (R Z5727 u32 32) u96 96)⟩,⟨⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z7747 u98 98),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,(R u127 (R u79 Z2443 79) 127),Z3733,(R Z5813 u102 102)⟩,⟨Z1724,(R u113 Z2744 113),Z4879,Z6348⟩,⟨Z2004,(R u127 Z3061 127),Z5177,(R (R (R (R Z6843 u44 44) u68 68) u98 98) u108 108)⟩⟩,⟨⟨⟨(R u15 Z728 15),(R (R Z7583 u44 44) u108 108),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2326,(R u127 Z3291 127),(R (R (R Z5747 u32 32) u96 96) u120 120)⟩,⟨⟨Z1300,Z7801,Z1300,Z1300⟩,(R u49 Z2514 49),Z3813,(R Z5836 u120 120)⟩,⟨(R (R Z1817 u67 67) u97 97),(R u127 (R u87 Z2847 87) 127),(R (R Z4975 u76 76) u90 90),Z6512⟩,⟨Z2035,(R Z3118 u108 108),(R (R (R (R Z5265 u32 32) u84 84) u96 96) u120 120),(R Z6980 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z6993 u70 70) u98 98),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z2041,(R Z3123 u108 108),(R (R (R Z5532 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z742 79),(R (R Z7626 u44 44) u108 108),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2343,Z3318,(R Z5754 u102 102)⟩,⟨⟨Z1369,(R (R Z7824 u44 44) u108 108),Z1369,Z1369⟩,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z3830,Z5853⟩,⟨Z1825,Z2871,(R (R (R Z5004 u32 32) u76 76) u96 96),(R Z6539 u98 98)⟩⟩,⟨⟨⟨(R u24 Z365 24),(R Z7036 u70 70),(R u24 Z365 24),(R u24 Z365 24)⟩,(R Z2078 u102 102),Z3200,(R (R (R Z5599 u32 32) u96 96) u102 102)⟩,⟨⟨(R u79 Z793 79),(R (R Z7668 u44 44) u108 108),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2361,Z3458,(R Z5780 u120 120)⟩,⟨Z1414,(R u113 Z2633 113),Z4173,(R Z6028 u68 68)⟩,⟨Z1897,Z2965,(R (R Z5106 u90 90) u102 102),(R (R Z6635 u44 44) u108 108)⟩⟩,⟨⟨⟨Z579,(R (R Z7129 u74 74) u98 98),Z579,Z579⟩,(R (R Z2134 u73 73) u97 97),Z3225,(R (R (R Z5714 u32 32) u96 96) u120 120)⟩,⟨⟨(R u87 (R u86 Z1051 86) 87),Z7716,(R u87 (R u86 Z1051 86) 87),(R u87 (R u86 Z1051 86) 87)⟩,Z2393,Z3644,(R Z5802 u102 102)⟩,⟨Z1519,(R (R (R Z2699 u84 84) u114 114) u120 120),(R (R Z4858 u32 32) u96 96),(R Z6148 u74 74)⟩,⟨Z1935,(R (R Z3017 u90 90) u114 114),(R Z5157 u102 102),Z6712⟩⟩,⟨⟨⟨Z694,(R Z7167 u74 74),Z694,Z694⟩,(R (R (R Z2188 u74 74) u98 98) u108 108),(R u127 Z3254 127),(R (R Z5732 u32 32) u96 96)⟩,⟨⟨(R u24 Z1201 24),(R Z7758 u98 98),(R u24 Z1201 24),(R u24 Z1201 24)⟩,(R Z2477 u44 44),Z3759,Z5824⟩,⟨Z1765,Z2764,(R Z4891 u120 120),Z6428⟩,⟨Z2022,(R Z3094 u44 44),(R Z5187 u120 120),(R (R (R Z6876 u44 44) u68 68) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),(R (R Z6999 u70 70) u98 98),(R Z164 u2 2),(R Z164 u2 2)⟩,Z2045,(R u127 Z3152 127),(R (R (R Z5536 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z747 79),Z7642,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2348,Z3324,(R (R Z5758 u102 102) u120 120)⟩,⟨⟨(R Z1390 u95 95),(R (R Z7845 u44 44) u108 108),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u49 Z2546 49),Z3859,(R Z5860 u120 120)⟩,⟨Z1834,Z2880,(R (R (R Z5008 u32 32) u76 76) u96 96),(R Z6559 u98 98)⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),(R Z7100 u74 74),(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,Z2087,Z3210,(R (R Z5653 u32 32) u96 96)⟩,⟨⟨Z917,(R (R Z7678 u44 44) u108 108),Z917,Z917⟩,Z2366,Z3525,Z5785⟩,⟨Z1468,Z2645,(R (R (R Z4740 u32 32) u76 76) u96 96),(R Z6071 u70 70)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u102 102),Z2988,(R (R Z5138 u32 32) u96 96),Z6667⟩⟩,⟨⟨⟨(R Z591 u44 44),(R (R Z7135 u74 74) u98 98),(R Z591 u44 44),(R Z591 u44 44)⟩,Z2142,(R u63 Z3233 63),(R (R (R Z5720 u32 32) u96 96) u102 102)⟩,⟨⟨(R u86 (R u82 Z1109 82) 86),(R (R Z7726 u44 44) u108 108),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,(R Z2400 u102 102),Z3670,(R Z5806 u102 102)⟩,⟨(R (R Z1549 u90 90) u96 96),(R u113 Z2727 113),(R Z4865 u120 120),(R Z6163 u74 74)⟩,⟨Z1940,(R u63 Z3025 63),(R Z5161 u102 102),(R (R Z6744 u68 68) u74 74)⟩⟩,⟨⟨⟨(R (R Z718 u70 70) u74 74),(R (R (R Z7357 u44 44) u98 98) u108 108),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,(R Z2236 u108 108),(R u127 (R Z3263 u95 95) 127),(R (R Z5736 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1285 u73 73) u81 81) u90 90),(R (R (R Z7762 u44 44) u98 98) u108 108),(R (R (R Z1285 u73 73) u81 81) u90 90),(R (R (R Z1285 u73 73) u81 81) u90 90)⟩,Z2495,Z3763,Z5828⟩,⟨Z1788,(R Z2778 u22 22),(R Z4895 u120 120),(R (R Z6475 u44 44) u108 108)⟩,⟨Z2028,Z3099,(R (R (R (R Z5224 u32 32) u84 84) u90 90) u96 96),(R (R Z6897 u70 70) u74 74)⟩⟩⟩,⟨⟨⟨⟨Z251,(R Z7012 u70 70),Z251,Z251⟩,Z2049,(R u127 Z3163 127),(R (R (R Z5540 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z753 79),(R (R (R Z7647 u44 44) u98 98) u108 108),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2352,Z3359,Z5764⟩,⟨Z1396,(R u49 Z2598 49),Z3866,Z5864⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R u113 Z2943 113),(R (R Z5012 u76 76) u102 102),(R (R Z6584 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z7111 u74 74),(R u1 Z415 1),(R u1 Z415 1)⟩,Z2108,Z3215,(R (R (R Z5660 u32 32) u96 96) u120 120)⟩,⟨⟨(R u24 Z976 24),(R Z7689 u98 98),(R u24 Z976 24),(R u24 Z976 24)⟩,Z2377,Z3613,(R Z5792 u102 102)⟩,⟨(R Z1494 u95 95),Z2665,(R (R (R Z4773 u32 32) u84 84) u96 96),(R Z6112 u74 74)⟩,⟨Z1927,Z2992,(R (R Z5142 u32 32) u96 96),(R (R Z6679 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u79 Z647 79),(R (R (R Z7153 u44 44) u74 74) u108 108),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2146,(R u63 Z3242 63),(R (R (R Z5724 u32 32) u96 96) u102 102)⟩,⟨⟨(R u87 Z1167 87),(R (R (R Z7743 u44 44) u98 98) u108 108),(R u87 Z1167 87),(R u87 Z1167 87)⟩,(R u63 (R u15 Z2420 15) 63),Z3697,(R Z5810 u102 102)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u113 Z2738 113),(R (R Z4873 u102 102) u120 120),Z6300⟩,⟨Z1944,(R u127 Z3051 127),Z5168,(R (R (R Z6834 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R (R Z722 u70 70) u74 74),Z7567,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,Z2241,(R u63 Z3269 63),(R (R Z5743 u32 32) u96 96)⟩,⟨⟨Z1294,(R (R Z7777 u44 44) u108 108),Z1294,Z1294⟩,(R Z2505 u108 108),Z3774,(R Z5832 u120 120)⟩,⟨Z1799,(R u63 Z2811 63),(R Z4917 u76 76),Z6500⟩,⟨Z2032,Z3110,(R (R (R Z5258 u32 32) u84 84) u96 96),(R Z6974 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u87 (R u79 Z334 79) 87),(R (R (R Z7027 u44 44) u70 70) u108 108),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,Z2063,Z3175,(R (R Z5554 u90 90) u102 102)⟩,⟨⟨(R u15 Z762 15),(R (R Z7655 u44 44) u108 108),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2357,Z3437,Z5774⟩,⟨Z1404,(R u113 Z2622 113),Z3875,(R Z5988 u68 68)⟩,⟨Z1871,(R u113 Z2953 113),(R Z5032 u76 76),(R (R Z6612 u44 44) u108 108)⟩⟩,⟨⟨⟨Z478,(R Z7117 u74 74),Z478,Z478⟩,Z2121,Z3220,(R (R (R Z5708 u32 32) u96 96) u102 102)⟩,⟨⟨(R u24 Z988 24),(R (R Z7707 u44 44) u108 108),(R u24 Z988 24),(R u24 Z988 24)⟩,Z2384,Z3635,(R Z5796 u102 102)⟩,⟨Z1500,Z2681,(R (R (R Z4850 u32 32) u96 96) u102 102),(R (R Z6132 u74 74) u98 98)⟩,⟨Z1931,(R Z3012 u114 114),(R (R Z5146 u32 32) u96 96),(R (R Z6687 u44 44) u108 108)⟩⟩,⟨⟨⟨Z671,(R Z7162 u74 74),Z671,Z671⟩,Z2156,(R u127 Z3249 127),(R (R Z5728 u32 32) u96 96)⟩,⟨⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R Z7749 u44 44) u98 98) u108 108),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,(R u127 (R u79 Z2446 79) 127),Z3735,Z5817⟩,⟨(R Z1734 u2 2),(R u113 Z2745 113),Z4881,Z6408⟩,⟨Z2006,(R u127 Z3062 127),Z5178,(R (R Z6847 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u15 Z730 15),Z7587,(R u15 Z730 15),(R u15 Z730 15)⟩,Z2327,(R u127 Z3293 127),(R (R Z5749 u32 32) u96 96)⟩,⟨⟨Z1301,(R (R Z7810 u44 44) u108 108),Z1301,Z1301⟩,(R u49 Z2524 49),Z3817,Z5839⟩,⟨Z1818,(R u127 Z2849 127),(R (R (R Z4980 u32 32) u76 76) u96 96),(R (R Z6516 u44 44) u108 108)⟩,⟨Z2036,Z3119,(R (R (R Z5266 u32 32) u84 84) u96 96),(R (R Z6982 u70 70) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R (R Z6994 u70 70) u98 98),(R u1 Z91 1),(R u1 Z91 1)⟩,Z2042,(R u63 Z3128 63),(R (R (R (R Z5533 u32 32) u90 90) u96 96) u102 102)⟩,⟨⟨(R u79 Z743 79),Z7636,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2344,Z3319,(R Z5755 u102 102)⟩,⟨⟨Z1375,(R (R Z7836 u44 44) u108 108),Z1375,Z1375⟩,(R u49 Z2542 49),Z3845,Z5855⟩,⟨Z1828,(R u24 Z2872 24),(R (R (R Z5005 u32 32) u76 76) u96 96),(R (R (R Z6551 u44 44) u98 98) u108 108)⟩⟩,⟨⟨⟨Z366,(R Z7056 u74 74),Z366,Z366⟩,(R (R Z2079 u102 102) u120 120),Z3201,(R (R Z5606 u32 32) u96 96)⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z7672,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z2362,Z3498,Z5781⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R u113 Z2634 113),(R (R (R Z4377 u32 32) u90 90) u96 96),(R (R Z6032 u70 70) u74 74)⟩,⟨Z1911,Z2966,(R Z5111 u90 90),(R (R Z6636 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z588 u44 44),(R (R Z7131 u74 74) u98 98),(R Z588 u44 44),(R Z588 u44 44)⟩,(R (R Z2135 u73 73) u97 97),Z3226,(R (R (R Z5717 u32 32) u96 96) u102 102)⟩,⟨⟨(R u87 (R u86 Z1053 86) 87),Z7717,(R u87 (R u86 Z1053 86) 87),(R u87 (R u86 Z1053 86) 87)⟩,(R Z2396 u102 102),Z3651,(R Z5803 u102 102)⟩,⟨(R u86 Z1534 86),(R u49 Z2706 49),(R Z4859 u102 102),(R (R (R Z6151 u44 44) u74 74) u108 108)⟩,⟨Z1936,(R u63 Z3019 63),(R Z5158 u102 102),(R (R (R (R Z6726 u44 44) u68 68) u70 70) u108 108)⟩⟩,⟨⟨⟨Z695,(R Z7168 u74 74),Z695,Z695⟩,Z2189,(R u127 Z3255 127),(R (R Z5733 u32 32) u96 96)⟩,⟨⟨Z1235,(R (R (R Z7759 u44 44) u98 98) u108 108),Z1235,Z1235⟩,Z2478,Z3760,(R Z5825 u120 120)⟩,⟨Z1782,Z2765,Z4892,Z6444⟩,⟨Z2024,(R Z3095 u44 44),Z5188,(R (R (R Z6891 u70 70) u74 74) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R (R Z7000 u70 70) u98 98),(R u1 Z200 1),(R u1 Z200 1)⟩,Z2046,(R u127 Z3153 127),(R (R (R Z5537 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z748 79),(R Z7644 u98 98),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2349,Z3325,(R Z5759 u102 102)⟩,⟨⟨(R Z1392 u95 95),(R (R Z7848 u44 44) u108 108),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u49 Z2547 49),Z3860,(R Z5861 u120 120)⟩,⟨Z1837,(R u49 Z2920 49),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120),(R Z6563 u98 98)⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),(R (R (R Z7102 u44 44) u74 74) u108 108),(R (R (R Z402 u68 68) u70 70) u88 88),(R (R (R Z402 u68 68) u70 70) u88 88)⟩,Z2096,Z3211,(R (R (R Z5654 u32 32) u96 96) u102 102)⟩,⟨⟨(R Z940 u23 23),(R (R Z7679 u44 44) u108 108),(R Z940 u23 23),(R Z940 u23 23)⟩,Z2367,Z3566,(R Z5789 u102 102)⟩,⟨Z1470,Z2647,(R Z4751 u84 84),(R (R (R Z6083 u44 44) u70 70) u108 108)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u102 102),Z2989,(R (R (R Z5139 u32 32) u96 96) u102 102),Z6672⟩⟩,⟨⟨⟨(R u15 Z621 15),(R (R Z7136 u74 74) u98 98),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2143,(R u63 Z3235 63),(R (R (R Z5721 u32 32) u96 96) u102 102)⟩,⟨⟨(R u86 Z1111 86),Z7730,(R u86 Z1111 86),(R u86 Z1111 86)⟩,Z2401,Z3680,(R Z5807 u102 102)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u113 Z2731 113),(R Z4870 u102 102),(R Z6164 u74 74)⟩,⟨Z1941,(R u127 Z3045 127),(R (R Z5162 u102 102) u120 120),(R (R (R Z6774 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R (R Z719 u70 70) u74 74),(R (R Z7389 u44 44) u108 108),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,(R Z2237 u108 108),(R u63 Z3265 63),(R (R Z5737 u32 32) u96 96)⟩,⟨⟨(R (R (R Z1286 u73 73) u81 81) u90 90),(R Z7764 u98 98),(R (R (R Z1286 u73 73) u81 81) u90 90),(R (R (R Z1286 u73 73) u81 81) u90 90)⟩,(R Z2501 u108 108),Z3764,(R Z5829 u120 120)⟩,⟨Z1789,(R u86 Z2788 86),(R Z4898 u120 120),(R (R Z6476 u44 44) u108 108)⟩,⟨Z2029,Z3101,(R (R Z5225 u84 84) u90 90),(R (R Z6899 u70 70) u74 74)⟩⟩⟩,⟨⟨⟨⟨Z262,(R Z7014 u70 70),Z262,Z262⟩,Z2050,(R u127 Z3164 127),(R (R (R Z5541 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z755 79),(R Z7648 u98 98),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2353,Z3372,(R Z5765 u120 120)⟩,⟨Z1397,(R u49 Z2608 49),Z3868,Z5865⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R u113 Z2946 113),(R Z5016 u76 76),Z6595⟩⟩,⟨⟨⟨Z471,(R Z7112 u74 74),Z471,Z471⟩,Z2110,Z3216,(R (R Z5661 u32 32) u96 96)⟩,⟨⟨(R u24 Z977 24),(R (R (R Z7692 u44 44) u98 98) u108 108),(R u24 Z977 24),(R u24 Z977 24)⟩,Z2378,Z3620,(R (R Z5793 u102 102) u120 120)⟩,⟨(R Z1495 u95 95),Z2666,(R (R (R Z4815 u32 32) u90 90) u96 96),(R Z6120 u74 74)⟩,⟨Z1928,Z2994,(R (R Z5143 u32 32) u96 96),(R (R Z6680 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u79 Z648 79),(R Z7157 u74 74),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2153,(R u63 Z3244 63),(R (R Z5725 u32 32) u96 96)⟩,⟨⟨(R u87 Z1168 87),(R Z7744 u98 98),(R u87 Z1168 87),(R u87 Z1168 87)⟩,(R u63 (R u15 Z2421 15) 63),Z3699,(R (R Z5811 u102 102) u120 120)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u113 Z2739 113),Z4876,Z6308⟩,⟨Z1977,(R u127 Z3056 127),Z5173,(R Z6836 u68 68)⟩⟩,⟨⟨⟨(R (R Z723 u70 70) u74 74),Z7577,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,Z2318,(R u63 Z3270 63),(R (R (R Z5744 u32 32) u96 96) u120 120)⟩,⟨⟨Z1295,(R (R Z7788 u44 44) u108 108),Z1295,Z1295⟩,(R u49 Z2510 49),Z3793,Z5834⟩,⟨Z1808,(R u63 Z2814 63),(R (R (R (R Z4926 u32 32) u76 76) u84 84) u96 96),Z6503⟩,⟨Z2033,Z3112,(R (R (R (R Z5259 u32 32) u84 84) u96 96) u102 102),(R (R (R Z6977 u44 44) u70 70) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u79 Z335 79),(R (R (R Z7029 u44 44) u70 70) u108 108),(R u79 Z335 79),(R u79 Z335 79)⟩,Z2065,Z3177,(R (R Z5555 u90 90) u102 102)⟩,⟨⟨(R u15 Z765 15),(R (R Z7662 u44 44) u108 108),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2358,Z3451,Z5775⟩,⟨Z1408,(R u113 Z2623 113),Z3879,(R (R (R Z6011 u44 44) u68 68) u108 108)⟩,⟨Z1873,(R u113 Z2955 113),(R Z5038 u76 76),Z6615⟩⟩,⟨⟨⟨(R u15 Z518 15),(R Z7121 u74 74),(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z2130 u97 97),Z3221,(R (R Z5709 u32 32) u96 96)⟩,⟨⟨(R u24 Z989 24),Z7710,(R u24 Z989 24),(R u24 Z989 24)⟩,Z2386,Z3637,(R Z5797 u102 102)⟩,⟨Z1506,(R (R Z2694 u114 114) u120 120),(R (R Z4851 u32 32) u96 96),(R Z6136 u74 74)⟩,⟨Z1932,(R (R Z3013 u90 90) u114 114),(R (R Z5147 u32 32) u96 96),(R (R Z6688 u44 44) u108 108)⟩⟩,⟨⟨⟨Z688,(R (R (R Z7163 u44 44) u74 74) u108 108),Z688,Z688⟩,Z2168,(R u127 Z3250 127),(R (R (R Z5729 u32 32) u96 96) u120 120)⟩,⟨⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z7752 u98 98),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,(R u127 (R u79 Z2447 79) 127),Z3738,Z5818⟩,⟨(R Z1735 u2 2),Z2750,Z4882,(R Z6412 u98 98)⟩,⟨Z2015,(R u127 Z3063 127),Z5179,(R (R (R Z6851 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u15 Z731 15),(R (R (R Z7592 u44 44) u98 98) u108 108),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2329,(R u127 Z3296 127),(R (R (R Z5751 u32 32) u96 96) u120 120)⟩,⟨⟨Z1304,(R (R Z7811 u44 44) u108 108),Z1304,Z1304⟩,(R u113 Z2530 113),Z3823,(R Z5840 u120 120)⟩,⟨Z1819,(R u127 (R u87 Z2850 87) 127),(R (R (R Z4991 u32 32) u76 76) u96 96),Z6519⟩,⟨Z2038,(R Z3120 u108 108),(R (R (R Z5267 u32 32) u84 84) u96 96),(R Z6984 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z6996 u44 44) u70 70) u98 98) u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,Z2043,(R u63 Z3140 63),(R (R (R Z5534 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z744 79),Z7640,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2345,Z3320,(R Z5756 u102 102)⟩,⟨⟨Z1376,Z7839,Z1376,Z1376⟩,(R u49 Z2543 49),Z3847,(R Z5857 u120 120)⟩,⟨Z1830,(R u24 Z2875 24),(R (R (R Z5006 u32 32) u76 76) u96 96),(R (R (R Z6552 u44 44) u98 98) u108 108)⟩⟩,⟨⟨⟨(R u24 Z369 24),(R Z7095 u74 74),(R u24 Z369 24),(R u24 Z369 24)⟩,(R (R Z2080 u102 102) u120 120),Z3208,(R Z5608 u102 102)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7673 u44 44) u108 108),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2363,Z3517,Z5782⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R u113 Z2635 113),(R (R (R Z4379 u32 32) u90 90) u96 96),(R Z6052 u70 70)⟩,⟨(R (R Z1918 u97 97) u102 102),Z2977,Z5123,(R (R Z6655 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z589 u44 44),(R (R (R (R Z7132 u44 44) u74 74) u98 98) u108 108),(R Z589 u44 44),(R Z589 u44 44)⟩,Z2136,Z3228,(R (R (R Z5718 u32 32) u96 96) u102 102)⟩,⟨⟨(R u86 Z1058 86),(R (R Z7723 u44 44) u108 108),(R u86 Z1058 86),(R u86 Z1058 86)⟩,(R Z2398 u102 102),Z3654,(R (R Z5804 u102 102) u120 120)⟩,⟨(R u86 Z1535 86),(R u49 Z2707 49),Z4863,(R (R (R Z6152 u44 44) u74 74) u108 108)⟩,⟨Z1937,(R u63 Z3023 63),(R Z5159 u102 102),(R (R Z6736 u68 68) u74 74)⟩⟩,⟨⟨⟨Z707,(R Z7169 u74 74),Z707,Z707⟩,Z2229,(R u127 Z3257 127),(R (R Z5734 u32 32) u96 96)⟩,⟨⟨Z1274,(R (R (R Z7760 u44 44) u98 98) u108 108),Z1274,Z1274⟩,(R Z2479 u44 44),Z3761,Z5826⟩,⟨Z1786,Z2767,Z4893,Z6448⟩,⟨Z2025,(R Z3096 u44 44),Z5189,(R (R Z6893 u70 70) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R Z7009 u70 70),(R u1 Z201 1),(R u1 Z201 1)⟩,Z2047,(R u127 Z3154 127),(R (R (R Z5538 u32 32) u90 90) u96 96)⟩,⟨⟨(R u79 Z750 79),(R Z7645 u98 98),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2350,Z3351,(R Z5760 u102 102)⟩,⟨(R Z1393 u95 95),(R u49 Z2549 49),Z3861,Z5862⟩,⟨(R Z1839 u44 44),(R u49 Z2921 49),(R (R (R Z5010 u32 32) u76 76) u96 96),(R Z6568 u98 98)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u88 88),(R Z7107 u74 74),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,Z2105,Z3213,(R (R Z5656 u32 32) u96 96)⟩,⟨⟨(R u87 Z961 87),(R (R Z7680 u44 44) u108 108),(R u87 Z961 87),(R u87 Z961 87)⟩,Z2368,Z3589,(R Z5790 u102 102)⟩,⟨Z1471,Z2653,Z4762,(R (R (R Z6084 u44 44) u70 70) u108 108)⟩,⟨(R (R Z1923 u69 69) u97 97),Z2990,(R (R Z5140 u32 32) u96 96),(R (R Z6675 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u15 Z622 15),(R (R (R Z7147 u44 44) u74 74) u108 108),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2144,(R u63 Z3239 63),(R (R (R (R Z5722 u32 32) u96 96) u102 102) u120 120)⟩,⟨⟨(R u86 (R u82 Z1120 82) 86),(R (R (R Z7736 u44 44) u98 98) u108 108),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,(R u63 (R u15 Z2411 15) 63),Z3684,(R (R Z5808 u102 102) u120 120)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u113 Z2732 113),(R Z4871 u102 102),(R Z6168 u74 74)⟩,⟨Z1942,(R u127 Z3049 127),(R Z5163 u102 102),(R Z6818 u68 68)⟩⟩,⟨⟨⟨(R Z720 u74 74),(R (R Z7429 u44 44) u108 108),(R Z720 u74 74),(R Z720 u74 74)⟩,(R Z2238 u108 108),(R u63 Z3266 63),(R (R Z5738 u32 32) u96 96)⟩,⟨⟨Z1291,(R Z7765 u98 98),Z1291,Z1291⟩,(R Z2502 u108 108),Z3771,Z5830⟩,⟨Z1796,(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z4910 u32 32) u76 76) u96 96),(R Z6495 u98 98)⟩,⟨Z2030,Z3106,(R (R (R Z5236 u32 32) u84 84) u96 96),(R (R Z6961 u70 70) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u22 22),(R Z7015 u70 70),(R (R Z270 u2 2) u22 22),(R (R Z270 u2 2) u22 22)⟩,Z2051,(R u127 Z3165 127),(R (R Z5542 u90 90) u102 102)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z7650 u98 98),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,Z2355,Z3380,Z5768⟩,⟨Z1398,(R u49 Z2610 49),Z3873,(R (R Z5960 u68 68) u74 74)⟩,⟨(R (R Z1869 u68 68) u108 108),(R u113 Z2947 113),(R (R Z5024 u76 76) u102 102),Z6600⟩⟩,⟨⟨⟨Z472,(R (R (R Z7113 u44 44) u74 74) u108 108),Z472,Z472⟩,Z2112,Z3217,(R (R Z5662 u32 32) u96 96)⟩,⟨⟨Z980,(R Z7695 u98 98),Z980,Z980⟩,Z2380,Z3632,(R Z5794 u102 102)⟩,⟨(R Z1497 u95 95),Z2670,(R (R Z4838 u32 32) u96 96),(R Z6128 u74 74)⟩,⟨Z1929,Z2997,(R (R Z5144 u32 32) u96 96),(R (R Z6683 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u79 Z660 79),(R (R (R Z7158 u44 44) u74 74) u108 108),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2154,(R u63 Z3247 63),(R (R Z5726 u32 32) u96 96)⟩,⟨⟨(R u87 Z1174 87),(R Z7746 u98 98),(R u87 Z1174 87),(R u87 Z1174 87)⟩,(R u127 (R u79 Z2437 79) 127),Z3703,(R Z5812 u102 102)⟩,⟨Z1723,(R u113 Z2743 113),Z4877,(R Z6311 u98 98)⟩,⟨Z2001,(R u127 Z3057 127),Z5174,(R Z6837 u68 68)⟩⟩,⟨⟨⟨(R u15 Z727 15),Z7581,(R u15 Z727 15),(R u15 Z727 15)⟩,Z2319,(R u63 Z3272 63),(R (R Z5745 u32 32) u96 96)⟩,⟨⟨Z1298,(R (R Z7789 u44 44) u108 108),Z1298,Z1298⟩,(R u49 Z2511 49),Z3794,(R Z5835 u120 120)⟩,⟨(R (R Z1814 u67 67) u97 97),(R u127 Z2846 127),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),Z6504⟩,⟨Z2034,Z3115,(R (R (R Z5261 u32 32) u84 84) u96 96),(R Z6978 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u87 (R u79 Z346 79) 87),(R (R (R Z7030 u44 44) u70 70) u108 108),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,Z2074,Z3195,(R Z5562 u90 90)⟩,⟨⟨(R u79 Z786 79),Z7663,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2359,Z3452,(R Z5776 u120 120)⟩,⟨Z1409,(R u113 Z2624 113),Z3881,(R (R (R Z6012 u44 44) u68 68) u108 108)⟩,⟨Z1879,(R u113 Z2956 113),(R (R (R Z5062 u32 32) u84 84) u96 96),Z6623⟩⟩,⟨⟨⟨(R u15 Z519 15),(R (R (R Z7123 u44 44) u74 74) u108 108),(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z2131 u73 73) u97 97),Z3223,(R (R Z5710 u32 32) u96 96)⟩,⟨⟨Z1023,(R (R Z7713 u44 44) u108 108),Z1023,Z1023⟩,Z2387,Z3641,(R Z5798 u102 102)⟩,⟨Z1507,(R (R (R Z2695 u84 84) u114 114) u120 120),(R (R Z4852 u32 32) u96 96),(R Z6139 u74 74)⟩,⟨Z1933,(R (R Z3015 u90 90) u114 114),(R Z5148 u102 102),Z6695⟩⟩,⟨⟨⟨Z689,(R (R (R Z7165 u44 44) u74 74) u108 108),Z689,Z689⟩,(R (R (R Z2184 u74 74) u98 98) u108 108),(R u127 Z3251 127),(R (R Z5730 u32 32) u96 96)⟩,⟨⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R Z7754 u44 44) u98 98) u108 108),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,Z2454,Z3756,Z5819⟩,⟨(R Z1736 u2 2),Z2753,Z4883,Z6416⟩,⟨Z2016,Z3071,Z5183,(R (R (R Z6864 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u15 Z734 15),(R Z7595 u98 98),(R u15 Z734 15),(R u15 Z734 15)⟩,Z2338,(R (R Z3316 u96 96) u120 120),(R (R Z5752 u32 32) u96 96)⟩,⟨⟨Z1307,Z7813,Z1307,Z1307⟩,(R u113 Z2531 113),Z3828,Z5843⟩,⟨Z1821,(R u127 (R u87 Z2852 87) 127),(R (R (R Z5002 u32 32) u76 76) u96 96),Z6528⟩,⟨Z2039,(R Z3121 u108 108),(R (R (R Z5510 u32 32) u90 90) u96 96),(R (R (R Z6987 u44 44) u70 70) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13893 ok13893)
