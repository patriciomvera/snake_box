import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s30614 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 801732000116785190) (lf 57349)) (node (lf 1826959) (lf 864774696439644184) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385855918146) (lf 1135043453861691468) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577781959) (lf 882810542673657912) (lf 16577781959) (lf 16577781959))) (node (node (lf 84122371432583) (lf 3228009) (lf 909828285167910968) (lf 84122371432583)) (node (lf 31338833158153) (lf 8265105201110486532124) (lf 31338833158153) (lf 31338833158153)) (node (lf 63228026200147) (lf 1004392885984198664) (lf 63228026200147) (lf 63228026200147)) (node (lf 111225898279995991999184976) (lf 1004423676470984774) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 720655664502898824) (lf 16107044931) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103366039732372) (lf 105564793733166) (lf 103366039732372) (lf 103366039732372)) (node (lf 8120885273) (lf 1004392886789505044) (lf 8120885273) (lf 8120885273)) (node (lf 68727732084845) (lf 6936804508817045258248) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101715631349897) (lf 7895990169053459496976) (lf 101715631349897) (lf 101715631349897)) (node (lf 16980091037) (lf 8855401021365870575662) (lf 16980091037) (lf 16980091037)) (node (lf 778327) (lf 122606553301028) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 8707610881700160389140) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3359055) (lf 882796793409601574) (lf 1204363)) (node (lf 15100813469) (lf 9298086838244058185752) (lf 15100813469) (lf 15100813469)) (node (lf 44535388921869) (lf 8855446074954330406990) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846266603) (lf 122607895478328) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476770955) (lf 3195253) (lf 8707746011679214305340) (lf 11476770955)) (node (lf 1433647) (lf 15033172008) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 74773770788872) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867123) (lf 111058459811914) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 12013723795) (lf 981897979403911246) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 12885524544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 81370236452884) (lf 121510733373595) (lf 121510733373595)) (node (lf 1139548160517701820) (lf 8117306059743079727116) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12550627475) (lf 8043735258429244735504) (lf 12550627475) (lf 12550627475)) (node (lf 9445602264933595545760) (lf 9298167921729048674362) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 876645) (lf 105014501179430) (lf 876645) (lf 876645)) (node (lf 3178773) (lf 6936723459416915230756) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3178841) (lf 1062940779310055462) (lf 9463472261)) (node (lf 1315106069458231330) (lf 981870486713860124) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 59929625468941) (lf 9150666041026793046100) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091627) (lf 1062972120223285308) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86321394720901) (lf 3441023) (lf 1062957271447371844) (lf 86321394720901)) (node (lf 7583686673) (lf 1116998268757737512) (lf 7583686673) (lf 7583686673)) (node (lf 7852499029) (lf 1004396184787566604) (lf 7852499029) (lf 7852499029)) (node (lf 16577880247) (lf 122609640210514) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670547) (lf 1117024657037197347) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622839) (lf 16912449612) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 860280998322323492) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 828739304229896204) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230805) (lf 8043483061248158040088) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115943859833552900) (lf 8855401031261475225664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 882798990016897066) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 801730900605157412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 846774593460338738) (lf 4765048839)) (node (lf 1035923583015338118) (lf 8265006121918684200988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843434573) (lf 9298276025712291807322) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 107764958167108) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892722831) (lf 548904) (lf 7785480272) (lf 13892722831)) (node (lf 16308986035) (lf 1117009263874179112) (lf 16308986035) (lf 16308986035)) (node (lf 990909030104334484) (lf 122604942393356) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712122552) (lf 12818743400) (lf 16712122552) (lf 16712122552))) (node (node (lf 14429659287) (lf 1008885487810969616) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150620029098) (lf 123159932829786) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103053766869) (lf 105014366961700) (lf 139103053766869) (lf 139103053766869)) (node (lf 8657838145) (lf 1062926485121794060) (lf 8657838145) (lf 8657838145))) (node (node (lf 221199) (lf 100065759117336) (lf 221199) (lf 221199)) (node (lf 14430036103) (lf 1117009263874179148) (lf 14430036103) (lf 14430036103)) (node (lf 7315693637) (lf 882803389875388466) (lf 7315693637) (lf 7315693637)) (node (lf 3506487) (lf 8707755005684329529380) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 548869) (lf 3162439) (lf 828753596270444582) (lf 548869)) (node (lf 2214830097) (lf 954846689524023320) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 8855392031758801862734) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642281) (lf 1004413779926663224) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10268778629) (lf 3178861) (lf 101162049732664) (lf 10268778629)) (node (lf 7046897705) (lf 9150593952646429409308) (lf 7046897705) (lf 7046897705)) (node (lf 102157552558725185994768402) (lf 1004403881100640264) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140753663541484) (lf 1062972120894373958) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662154376) (lf 16912769148) (lf 87970662154376) (lf 87970662154376)) (node (lf 31339772698647) (lf 123156980039726) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120967193) (lf 1004396185324437524) (lf 8120967193) (lf 8120967193)) (node (lf 68726792364093) (lf 7231970428395444469768) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 828746454143238280) (lf 963849490866470928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516151) (lf 8855392018564662329398) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 1004400584578973734) (lf 1827031) (lf 1827031)) (node (lf 3211529) (lf 828743702276407316) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 909818391173873702) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 9150539907251877609496) (lf 12953329809) (lf 12953329809)) (node (lf 59929625469003) (lf 9298276019115222040654) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 1004411581171810364) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476885643) (lf 3342709) (lf 990895278289190972) (lf 11476885643)) (node (lf 131403384971431) (lf 864786790262095912) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 74774576095240) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 120952655151184) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 1117005968225271886) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558553) (lf 119859653066816) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675162) (lf 1004418175557320724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 7231871351402665394188) (lf 1007727) (lf 1007727))) (node (node (lf 1286173) (lf 8855401004873196158992) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 1080969471202000960) (lf 581699) (lf 581699)) (node (lf 843843) (lf 1004418176765280294) (lf 843843) (lf 843843)) (node (lf 3326229) (lf 7748380198661611896868) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3293529) (lf 882798990822244394) (lf 10000375941)) (node (lf 15369281669) (lf 95667980976156) (lf 15369281669) (lf 15369281669)) (node (lf 44535523139655) (lf 9150566962934502342742) (lf 44535523139655) (lf 44535523139655)) (node (lf 131957302051044) (lf 891820484734795844) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 85771571798154) (lf 10939924496) (lf 1062957271984472132) (lf 85771571798154)) (node (lf 7583834129) (lf 123151745384488) (lf 7583834129) (lf 7583834129)) (node (lf 7852433429) (lf 1004403881369075724) (lf 7852433429) (lf 7852433429)) (node (lf 66528440393833) (lf 115456506323026) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 117108525703317) (lf 7895891089861657165840) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526425) (lf 131955220676686) (lf 12953526425) (lf 12953526425)) (node (lf 53332555702301) (lf 860288694903832612) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958079) (lf 846753701128798220) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682637) (lf 783709901133512728) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276495052932) (lf 9298167925027583557696) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925315) (lf 1004411579963850794) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 7748461263454904713252) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 1062947375842721842) (lf 13355786375)) (node (lf 31338833174565) (lf 1008892084881031196) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843434513) (lf 9298276037806919712880) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 1062957271447494724) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706439) (lf 10939367464) (lf 1062970465587101788) (lf 13892706439)) (node (lf 12416606373) (lf 1080981565829988392) (lf 12416606373) (lf 12416606373)) (node (lf 135804116164807) (lf 990868890211549196) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 129750157590623) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 100065222246416) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 136354475212896) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890928797) (lf 1004418176631062564) (lf 123709890928797) (lf 123709890928797)) (node (lf 17249050817) (lf 1062926485658894348) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319063) (lf 113259898847256) (lf 1319063) (lf 1319063)) (node (lf 1622212) (lf 1080981565829988428) (lf 1622212) (lf 1622212)) (node (lf 6778560549) (lf 909824987639660594) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 1062939679261327396) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3162443) (lf 828753598686363686) (lf 286739)) (node (lf 4362346521) (lf 1080947480969445400) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173398212802) (lf 8265105228598277226574) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13282196226605860028456) (lf 1004423675531460664) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1006739467) (lf 3309933) (lf 990893080071340088) (lf 1006739467)) (node (lf 10994736874783047434250) (lf 12214255656) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410953392339) (lf 1004411577682149384) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679251) (lf 122609103142986) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 116559171977292) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 105565330604086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549304248956272664) (lf 860290892853379092) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 139105067180221) (lf 1062924286098735112) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1946378251) (lf 7822347307946563190800) (lf 1946378251) (lf 1946378251)) (node (lf 1564855) (lf 9150593966940080570422) (lf 1564855) (lf 1564855)) (node (lf 8657838161) (lf 1004406082137194534) (lf 8657838161) (lf 8657838161)) (node (lf 3178765) (lf 882786897804951572) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3293521) (lf 1062940778772955174) (lf 2483101701)) (node (lf 319523) (lf 9150548914451132366872) (lf 319523) (lf 319523)) (node (lf 59928820162629) (lf 9150548947436481200212) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930667) (lf 1004418178241675324) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1155085) (lf 3219847) (lf 1062952873401057340) (lf 1155085)) (node (lf 1071961176664260750) (lf 864791188308672552) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852433491) (lf 1004384090159480844) (lf 7852433491) (lf 7852433491)) (node (lf 13724936103172250566740) (lf 129749620613200) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 83418980732527781374738436) (lf 1008923975214694486) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279136281) (lf 138551351017536) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555817045) (lf 81370840555540) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 747674511742386188) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 8855419019271705673744) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630403) (lf 8043708263219759530048) (lf 1630403) (lf 1630403)) (node (lf 942115) (lf 91266445205542) (lf 942115) (lf 942115)) (node (lf 3522845) (lf 747687705881919524) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 8707773023381373927466) (lf 13221666949)) (node (lf 30239321546759) (lf 117658213859356) (lf 30239321546759) (lf 30239321546759)) (node (lf 100949364644899552838074382) (lf 9298167937122211463254) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 107764957970500) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 1008895936393117712) (lf 1062960569982255178) (lf 3154255887)) (node (lf 1369155863667081232) (lf 981897974504865832) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 64327135043605) (lf 882810539720867852) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131113) (lf 1062970465587028060) (lf 8121131113) (lf 8121131113))) (node (node (lf 14295408773) (lf 85771570872336) (lf 14295408773) (lf 14295408773)) (node (lf 1116998273120780440) (lf 119860995244116) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 68725718491165) (lf 882810541331480612) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067569) (lf 882782499758440460) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730837) (lf 83567984312344) (lf 121508719730837) (lf 121508719730837)) (node (lf 12027736550504854511682) (lf 1008919572671742028) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1597603) (lf 1004418177033715754) (lf 1597603) (lf 1597603)) (node (lf 3244337) (lf 8117414159328276348964) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 846777891995222072) (lf 13356032135)) (node (lf 2751782921) (lf 7896134290838605381660) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192721) (lf 105014367084580) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 122608700784708) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 12483584058) (lf 1140957193) (lf 1140957193)) (node (lf 12013838485) (lf 1080987063388209192) (lf 12013838485) (lf 12013838485)) (node (lf 1108007568553951382) (lf 1062954524816015372) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 6051198663690790535176) (lf 16980599019) (lf 16980599019))) (node (node (lf 3825410069) (lf 113259361976336) (lf 3825410069) (lf 3825410069)) (node (lf 12953559227) (lf 138555109113976) (lf 12953559227) (lf 12953559227)) (node (lf 1008927827197329564) (lf 90166933315620) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 17248952545) (lf 738671708118220820) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269911) (lf 123155503644696) (lf 1269911) (lf 1269911)) (node (lf 1622152) (lf 1080983764853276748) (lf 1622152) (lf 1622152)) (node (lf 129757741613220) (lf 1004423675128807474) (lf 129757741613220) (lf 129757741613220)) (node (lf 3375425) (lf 990882084955062308) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 8707709970787567370278) (lf 1204357)) (node (lf 6510092321) (lf 8043708241229526974488) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 8265123242996786741326) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 1062954527768805432) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885804043) (lf 3457393) (lf 7453367414664683094076) (lf 2885804043)) (node (lf 1053944579064422562) (lf 13825065000) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410819158163) (lf 945830694914506760) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 111057654505546) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 123156241842252) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 105565599039546) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 891794096455729172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606910172) (lf 6125057699778824273932) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10537361555) (lf 8855364976076177129488) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 9298113878533520130106) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1153045214564941984) (lf 891817740720455718) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293453) (lf 81371645935636) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3227987) (lf 990883184466690086) (lf 4630618117)) (node (lf 1368227) (lf 9150593950447406153752) (lf 1368227) (lf 1368227)) (node (lf 59928820162573) (lf 9150566961834990714964) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429734148749317144652) (lf 122608163815484) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9887797112474236461066) (lf 3539325) (lf 909834883848290372) (lf 9887797112474236461066)) (node (lf 3154452497) (lf 1008908577555300392) (lf 3154452497) (lf 3154452497)) (node (lf 64327135158341) (lf 860278797688422412) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 990907373118521426) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046451145187332) (lf 1008926174237950042) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279021593) (lf 14630469708) (lf 66524279021593) (lf 66524279021593)) (node (lf 51133398294605) (lf 81371645861908) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056439) (lf 7231952416195958210572) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280084) (lf 702645107438092312) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953940565911115702338) (lf 9298086860234290741312) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990885) (lf 105014501474342) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 7748398213060121411620) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3244381) (lf 1062942977796407338) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 138548935098396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1071978770998050958) (lf 8855446081551400173658) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449927727) (lf 1004418178778546244) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301985295) (lf 10939990040) (lf 1062964968028782672) (lf 5301985295)) (node (lf 12550856883) (lf 1135020364117164072) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 1004411577950584844) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121032761) (lf 129755190755432) (lf 8121032761) (lf 8121032761))) (node (node (lf 5838921751) (lf 864770297587630096) (lf 5838921751) (lf 5838921751)) (node (lf 32439015923739) (lf 119861129461846) (lf 32439015923739) (lf 32439015923739)) (node (lf 105181121531399715324264476) (lf 1004411579561197604) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8658034785) (lf 909804095912099852) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615939732) (lf 1008889885857480728) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14430101703) (lf 963886874261880908) (lf 14430101703) (lf 14430101703)) (node (lf 7852597349) (lf 1062972119015325738) (lf 7852597349) (lf 7852597349)) (node (lf 3309875) (lf 7453367401470543560740) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740061023700435124228) (lf 3309923) (lf 882806687403638840) (lf 9740061023700435124228)) (node (lf 57727112241161) (lf 8265096193911231774748) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716473473078771728) (lf 1004379691844468744) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584194665) (lf 122608834707526) (lf 7584194665) (lf 7584194665))) (node (node (lf 82209907356971112272592904) (lf 15033720928) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12684927125) (lf 1135039055815114792) (lf 12684927125) (lf 12684927125)) (node (lf 8120885333) (lf 76973599350796) (lf 8120885333) (lf 8120885333)) (node (lf 16846315707) (lf 738665112659066888) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715094462601) (lf 131951059927056) (lf 101715094462601) (lf 101715094462601)) (node (lf 139100906021021) (lf 7896071250339426730030) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135030266232471708) (lf 1062939679261450276) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3162371) (lf 6789149498030877360148) (lf 3162371) (lf 3162371))) (node (node (lf 1237135) (lf 7084333434206809341976) (lf 1237135) (lf 1237135)) (node (lf 58829174317131) (lf 1117015860944044108) (lf 58829174317131) (lf 58829174317131)) (node (lf 7047274535) (lf 97864320278578) (lf 7047274535) (lf 7047274535)) (node (lf 3522881) (lf 1062939679798427684) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3260741) (lf 8707664934791293583398) (lf 90117)) (node (lf 8191210140627507527822) (lf 7896071238244798824472) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99739700883462732043010058) (lf 7896161339924160348238) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781927) (lf 882806688410271800) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731907719) (lf 3260777) (lf 909828286778523704) (lf 9731907719)) (node (lf 57728185999397) (lf 8265123215508996046876) (lf 57728185999397) (lf 57728185999397)) (node (lf 63228026216531) (lf 860278797419986952) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541484) (lf 108858631249990) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 79724123619464) (lf 16107724912) (lf 79724123619464) (lf 79724123619464)) (node (lf 103366442385556) (lf 11677564974) (lf 103366442385556) (lf 103366442385556)) (node (lf 8120967253) (lf 860278798225293332) (lf 8120967253) (lf 8120967253)) (node (lf 68727329366109) (lf 828737105206640648) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6789122479188201341064) (lf 864770298393133072) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1135012671898730652) (lf 8265123225404600696878) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778319) (lf 860280998456541222) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 747678909788897300) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3457359) (lf 8707745999584586399782) (lf 1335435)) (node (lf 10805780625) (lf 7896161310237346398232) (lf 10805780625) (lf 10805780625)) (node (lf 51132458688581) (lf 9150593980134220103758) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726091) (lf 882810542942093372) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 3228021) (lf 909830484191166524) (lf 13624254603)) (node (lf 3154468903) (lf 16107044904) (lf 3154468903) (lf 3154468903)) (node (lf 8043744303020015894674) (lf 122604674154504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528306159701) (lf 122609103437898) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161207443) (lf 1008919577168183374) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 113262583201856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 122605479264276) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060608667254972) (lf 738667311682322444) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 14698111123) (lf 8265096187314162008080) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231151776) (lf 9150666026733141884986) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942181) (lf 91265841102886) (lf 942181) (lf 942181)) (node (lf 3195157) (lf 7231871364596804927524) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000343173) (lf 3211609) (lf 828755796904312874) (lf 10000343173)) (node (lf 10773348921001831055364) (lf 1008892084880736284) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100344827939109294114947084) (lf 9298239993616737894484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 105015977869372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 702640716170477700) (lf 3473791) (lf 107759924805700) (lf 702640716170477700)) (node (lf 4362412049) (lf 113254932774952) (lf 4362412049) (lf 4362412049)) (node (lf 6241820693) (lf 801717705861644300) (lf 6241820693) (lf 6241820693)) (node (lf 16577781975) (lf 1062964968028889170) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408787) (lf 1135043453861691459) (lf 14295408787) (lf 14295408787)) (node (lf 106115288719513) (lf 117661569302606) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725987057749) (lf 1004396186398179364) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023647) (lf 8707691942095406694412) (lf 2023647) (lf 2023647))) (node (node (lf 103914386186381) (lf 8264843990133075312664) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369674949) (lf 9150548936441364922432) (lf 15369674949) (lf 15369674949)) (node (lf 1892547) (lf 882810541734133802) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 8707664933691781955620) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 8707709977384637136946) (lf 9597689991)) (node (lf 1035927981061849222) (lf 954848888547278876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523155985) (lf 9150666047623862812768) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194287) (lf 107759119622212) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222795) (lf 1597480) (lf 129750157590608) (lf 11745222795)) (node (lf 102816619585683) (lf 1135023662652096552) (lf 102816619585683) (lf 102816619585683)) (node (lf 120960574849172) (lf 945860934504169484) (lf 120960574849172) (lf 120960574849172)) (node (lf 140754200477880) (lf 7785480287) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12282159251) (lf 1080943082922639376) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 131956025983066) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733455517) (lf 90166329475108) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050873) (lf 76973599227916) (lf 17249050873) (lf 17249050873))) (node (node (lf 778267) (lf 102264782405656) (lf 778267) (lf 778267)) (node (lf 127008023109831) (lf 1135023662652096588) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315693605) (lf 1004410480989077554) (lf 7315693605) (lf 7315693605)) (node (lf 3522871) (lf 909817291662245924) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 90119) (lf 3211591) (lf 8117396146029278461990) (lf 90119)) (node (lf 4362346525) (lf 963853888912982040) (lf 4362346525) (lf 4362346525)) (node (lf 129207314800843) (lf 9150539936938691559502) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196226605860044900) (lf 101161445752888) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10268844169) (lf 3195245) (lf 1062950674377605176) (lf 10268844169)) (node (lf 7046766601) (lf 9298167905236374257692) (lf 7046766601) (lf 7046766601)) (node (lf 102158438002440724053245970) (lf 1004406080123928584) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17181843694) (lf 108859436556358) (lf 17181843694) (lf 17181843694))) (node (node (lf 1204243) (lf 1080959579020197934) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 131953073193006) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549304248956272724) (lf 1004400583371014164) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 114852675792889672658288700) (lf 846751502105542664) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 828750302635278472) (lf 1008885487811264528) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516143) (lf 9150539923744552026166) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 860288695038050342) (lf 1827023) (lf 1827023)) (node (lf 3260681) (lf 828743703081713684) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3211601) (lf 8707773021182350671910) (lf 1089541)) (node (lf 15100813457) (lf 8043744270026546003992) (lf 15100813457) (lf 15100813457)) (node (lf 51132458688525) (lf 8043744303011894837332) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 1004413780195098684) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624369291) (lf 3252619) (lf 103361072988220) (lf 13624369291)) (node (lf 131403384938639) (lf 1008901980485435432) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 122604674252808) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389332) (lf 122610311200848) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7748434236364146507923) (lf 1135020366734786638) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 123158187999296) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 990873288258060308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 747674509326467084) (lf 1007711) (lf 1007711))) (node (node (lf 15944730714125) (lf 9150548910053085855760) (lf 15944730714125) (lf 15944730714125)) (node (lf 614467) (lf 1116998268757835840) (lf 614467) (lf 614467)) (node (lf 843811) (lf 990896932522786854) (lf 843811) (lf 843811)) (node (lf 3375389) (lf 8117315080136474017828) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3342681) (lf 882798992432857130) (lf 11074117765)) (node (lf 125355399856260) (lf 100066027552796) (lf 125355399856260) (lf 125355399856260)) (node (lf 100949364644900102929465414) (lf 9298140915524447191126) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 138554573168874) (lf 1004411581708681284) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 85771370446980) (lf 927831143100301328) (lf 1062958371496099910) (lf 85771370446980)) (node (lf 1369129474180055056) (lf 131948912148520) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 64327672045637) (lf 860290892316508172) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147449) (lf 122609640308818) (lf 8121147449) (lf 8121147449))) (node (node (lf 117108257235077) (lf 8264825971336519286800) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711688377) (lf 136353267253326) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 1004403882979688484) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 846753702739410956) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719763613) (lf 819738698689347608) (lf 121508719763613) (lf 121508719763613)) (node (lf 1630279) (lf 954876376337989708) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 93464864358442) (lf 1925283) (lf 1925283)) (node (lf 3162411) (lf 828752498369429540) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 1062947375842918450) (lf 11208351879)) (node (lf 22542605918217) (lf 1080949679992700956) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192781) (lf 122604673818632) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 1062972120760156228) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892968591) (lf 131952334995496) (lf 120954064535644) (lf 13892968591)) (node (lf 12416606357) (lf 1117010363385823272) (lf 12416606357) (lf 12416606357)) (node (lf 118211661586583) (lf 1004423672578670604) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 129757338304620) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 102264245534736) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311931) (lf 138553498501216) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 990896932388569124) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249018097) (lf 6125057704176870785044) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319055) (lf 116558433779736) (lf 1319055) (lf 1319055)) (node (lf 13289160840) (lf 1117010363385823308) (lf 13289160840) (lf 13289160840)) (node (lf 15906676933) (lf 97862910869554) (lf 15906676933) (lf 15906676933)) (node (lf 3506491) (lf 8117513238520078680100) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 7231970444888118886438) (lf 77978150488493595035746308)) (node (lf 6509830169) (lf 1116976278525280280) (lf 6509830169) (lf 6509830169)) (node (lf 981897982089117834) (lf 8855401038958056620110) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1925227) (lf 101162049593400) (lf 1925227) (lf 1925227))) (node (node (lf 1812045835) (lf 3342701) (lf 1062950674377801784) (lf 1812045835)) (node (lf 10994736881380117200906) (lf 12482723880) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605092925651) (lf 1004413776705437704) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679219) (lf 945866978798223434) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570224147) (lf 116561319460940) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956256280) (lf 1004406080929234964) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 141304224653533) (lf 74774576168968) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3959660571) (lf 7896134284241535614992) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 7822284280641524072506) (lf 1564847) (lf 1564847)) (node (lf 106390194929471084095471648) (lf 882810541465698342) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195149) (lf 81370840432660) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3342673) (lf 91267250389030) (lf 4630585349)) (node (lf 352291) (lf 8265123213309972791320) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 9298122900026426048596) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 1004423675799896124) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42333143965709) (lf 3391869) (lf 103361878491196) (lf 42333143965709)) (node (lf 1071961176664227982) (lf 1008906378532012072) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933397) (lf 860277698176778252) (lf 5704933397) (lf 5704933397)) (node (lf 8121147447) (lf 129757338239056) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046451145187346) (lf 1080981569252753494) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 35737953443865) (lf 13825065036) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555817037) (lf 122605479460884) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105583) (lf 7231889365801174908940) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 8855446040869469945872) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 8265069192104676802624) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 122606687420454) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 6789167521225479897124) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 93465468338218) (lf 13221798021)) (node (lf 56628540153895) (lf 123155772080156) (lf 56628540153895) (lf 56628540153895)) (node (lf 113813078204559) (lf 9150666042126304673878) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211047) (lf 107758515519556) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301739535) (lf 1080943082922598416) (lf 1062960569982451786) (lf 5301739535)) (node (lf 1466419) (lf 1008919572671741992) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 882782499154460684) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528306077753) (lf 1062972122370768988) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7822122132367603810436) (lf 7895909104260166680592) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1531963) (lf 123159530176596) (lf 1531963) (lf 1531963)) (node (lf 105181121531399715726983244) (lf 882795693293994020) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8658067553) (lf 8707745985290935238668) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730829) (lf 927825091356852248) (lf 121508719730829) (lf 121508719730829)) (node (lf 12027664488512300269574) (lf 1080977167783411788) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8929278100447367282850) (lf 1004423674591936554) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326257) (lf 846766896878944292) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1122313) (lf 3195235) (lf 8707709980683172020280) (lf 1122313)) (node (lf 7046766631) (lf 8043708243428550230044) (lf 7046766631) (lf 7046766631)) (node (lf 12396716473473078771788) (lf 122610311200831) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856946281) (lf 909835982755938374) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361882121) (lf 12886237248) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685090981) (lf 1117015860944044072) (lf 12685090981) (lf 12685090981)) (node (lf 1108007568553853078) (lf 1062926485121916940) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 6125057697579801018376) (lf 16980599003) (lf 16980599003))) (node (node (lf 3825410057) (lf 116557896908816) (lf 3825410057) (lf 3825410057)) (node (lf 139101174472891) (lf 7084369475098456277038) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976811344028) (lf 90166933577764) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17248952513) (lf 8117306064141126238228) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269903) (lf 131951596797976) (lf 1269903) (lf 1269903)) (node (lf 1605768) (lf 1117012562409111628) (lf 1605768) (lf 1605768)) (node (lf 1892455) (lf 122607492726834) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 8707854084876131860516) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 846767997195878438) (lf 1138823)) (node (lf 10805813401) (lf 8265069170114444247064) (lf 10805813401) (lf 10805813401)) (node (lf 44535388921925) (lf 8855419053356566134862) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742763) (lf 1062950674377728056) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3482023) (lf 882808886426894396) (lf 5033517067)) (node (lf 1053937981793255562) (lf 14227767336) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605361377491) (lf 1004418174752014344) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 122609103339594) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 131948912148547) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 123157785346106) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 1004411578487455764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606910140) (lf 6789140486433576091660) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10537361547) (lf 9150512881256066826256) (lf 10537361547) (lf 10537361547)) (node (lf 106115557171361) (lf 8265105217603160948794) (lf 106115557171361) (lf 106115557171361)) (node (lf 1153045214564941984) (lf 1004411579695415334) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326221) (lf 6272640672762163413028) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3277139) (lf 8707854085975643488294) (lf 2483200005)) (node (lf 1400995) (lf 9298167903037351002136) (lf 1400995) (lf 1400995)) (node (lf 59929625468997) (lf 9298140914424935563348) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788193594314408012) (lf 1062952873400721468) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 9887797112474035109892) (lf 3359103) (lf 8707773037675025088580) (lf 9887797112474035109892)) (node (lf 7583686697) (lf 105558217064488) (lf 7583686697) (lf 7583686697)) (node (lf 46734814781461) (lf 1004393985764278284) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 1004423677276291154) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657363) (lf 1117012567442522202) (lf 86321931657363) (lf 86321931657363)) (node (lf 11511056563710617518104) (lf 15033172044) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 68725718605909) (lf 122605479559188) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 7453313345080875483148) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280076) (lf 85772107743256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953868503918561476612) (lf 7896161332227578953792) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1876163) (lf 122606687518758) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 8117333094534983532580) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3277149) (lf 93466273841194) (lf 2617368583)) (node (lf 100617059360903) (lf 7822257242551085383708) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998018190) (lf 9150593986731289870426) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449731119) (lf 990899676537126980) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956875) (lf 13087473688) (lf 120953259130960) (lf 9731956875)) (node (lf 12282388627) (lf 981901273039798312) (lf 12282388627) (lf 12282388627)) (node (lf 120960574963908) (lf 909804096918732812) (lf 120960574963908) (lf 120960574963908)) (node (lf 17181909238) (lf 129749620686943) (lf 17181909238) (lf 17181909238))) (node (node (lf 10268893331) (lf 79169937801232) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 123159664394326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890978005) (lf 909832139095752740) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034753) (lf 8707773006888699510796) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615939724) (lf 1080947480969150488) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15503843527) (lf 981901273039798348) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 105014769909802) (lf 7047258181) (lf 7047258181)) (node (lf 3326259) (lf 882795692287361060) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740061028098481635332) (lf 3342691) (lf 882806689014251576) (lf 9740061028098481635332)) (node (lf 3825541157) (lf 8855392004271011168284) (lf 3825541157) (lf 3825541157)) (node (lf 12396716473473078755344) (lf 666607518017028104) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 8657969261) (lf 945864779774967878) (lf 8657969261) (lf 8657969261))) (node (node (lf 79724190736521) (lf 15033983072) (lf 79724190736521) (lf 79724190736521)) (node (lf 103366442500260) (lf 1135043453861691432) (lf 103366442500260) (lf 103366442500260)) (node (lf 5839167513) (lf 122604942688268) (lf 5839167513) (lf 5839167513)) (node (lf 16846250203) (lf 8707601867903835865096) (lf 16846250203) (lf 16846250203))) (node (node (lf 88520954912905) (lf 136349106503696) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559197) (lf 1080959575597350958) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 1062972118612672548) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 7231871355800711905300) (lf 3187075) (lf 3187075))) (node (node (lf 1564823) (lf 7895990173451506008088) (lf 1564823) (lf 1564823)) (node (lf 58829979623499) (lf 1135030259721961548) (lf 58829979623499) (lf 58829979623499)) (node (lf 6912794663) (lf 122607492825138) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 7231889380094826070054) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 801732000922091558) (lf 155653)) (node (lf 1318945) (lf 9150449835259330035736) (lf 1318945) (lf 1318945)) (node (lf 99740291179273090748661770) (lf 8043735292514105196622) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 1004410481391730744) (lf 15503777959) (lf 15503777959))) (node (node (lf 84122371432581) (lf 3309929) (lf 945857082321141816) (lf 84122371432581)) (node (lf 57727112224777) (lf 9150566931048665137180) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618214931) (lf 1004393985495842824) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541484) (lf 122608834904134) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662170764) (lf 16644333688) (lf 87970662170764) (lf 87970662170764)) (node (lf 1499191) (lf 113261375242286) (lf 1499191) (lf 1499191)) (node (lf 6510256153) (lf 1004393986301149204) (lf 6510256153) (lf 6510256153)) (node (lf 68727329366077) (lf 8707691939896383438856) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 720660063086346376) (lf 7896071233846752313360) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 532543) (lf 9150449851752004452406) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 1004396186532397094) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 765693307493105684) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597579) (lf 3490127) (lf 882796794214907942) (lf 1597579)) (node (lf 12953329817) (lf 8265096191712208519192) (lf 12953329817) (lf 12953329817)) (node (lf 59928551710789) (lf 9150666037728258162766) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 882808887433527356) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3277173) (lf 8117477222917199183932) (lf 11476787339)) (node (lf 3154468879) (lf 16643981352) (lf 3154468879) (lf 3154468879)) (node (lf 8929188018558074372242) (lf 1062924286098661384) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329415253) (lf 115455096930384) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013756563) (lf 1008919579315667022) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 116561118134336) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 945860935041040404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 8707601870102859120652) (lf 1056863) (lf 1056863))) (node (node (lf 12550627467) (lf 8043744265628499492880) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231119008) (lf 927847081589702720) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 876647) (lf 122606687223846) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 7453232293481722200100) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3227993) (lf 846770195413827626) (lf 11074084997)) (node (lf 10773348921001831055364) (lf 1080949679992406044) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100344827939109294114897932) (lf 8265123247394833252438) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135039063399416036) (lf 103361878417468) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 702640716170477700) (lf 3506559) (lf 1062957271447568452) (lf 702640716170477700)) (node (lf 7583834153) (lf 116553870311464) (lf 7583834153) (lf 7583834153)) (node (lf 7852433477) (lf 1004400582834143244) (lf 7852433477) (lf 7852433477)) (node (lf 16577650871) (lf 1062972121699680338) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657349) (lf 83572547584016) (lf 86321931657349) (lf 86321931657349)) (node (lf 136902151184567) (lf 119860592590926) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555767837) (lf 860285396368900132) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023615) (lf 828739305035202572) (lf 2023615) (lf 2023615))) (node (node (lf 121506572230797) (lf 9150287705672744402968) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295801989) (lf 8265123235300205346880) (lf 14295801989) (lf 14295801989)) (node (lf 1892515) (lf 882798991828877354) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 7231952429390097743908) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 882803390479368242) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 963856087936237596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192783) (lf 9298240000213807661152) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943823) (lf 122608700686404) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706443) (lf 95668450738216) (lf 1062964968028962898) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 981902372551442472) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 945832893937762316) (lf 1761367) (lf 1761367)) (node (lf 17181909176) (lf 14966227048) (lf 17181909176) (lf 17181909176))) (node (node (lf 14429642899) (lf 1116971880478474256) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 136354072559706) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766813) (lf 945860936114782244) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050865) (lf 1062926485121990668) (lf 17249050865) (lf 17249050865))) (node (node (lf 86441664369572614215221262) (lf 105563317338136) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8486466157489704943750) (lf 981902372551442508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564549) (lf 891810589130145842) (lf 7852564549) (lf 7852564549)) (node (lf 3277113) (lf 8707773020082839044132) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155655) (lf 3227975) (lf 828753597881057318) (lf 155655)) (node (lf 6509830173) (lf 981868287690899480) (lf 6509830173) (lf 6509830173)) (node (lf 120410416439435) (lf 9298113889528636407886) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282160193960349040680) (lf 945860937456959544) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 684626317392527492) (lf 3244397) (lf 101162855039032) (lf 684626317392527492)) (node (lf 57728185999369) (lf 9150666010240467468316) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020455122562727954) (lf 882780300131205128) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17181843692) (lf 122608835002438) (lf 17181843692) (lf 17181843692))) (node (node (lf 1543675923) (lf 1080969474624847936) (lf 1543675923) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 136351119769646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549291054145634328) (lf 860288693830090772) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 114852675792889672121417788) (lf 846751503716155400) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 828750302635262088) (lf 1080943082922934288) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1581247) (lf 8265123229802647207990) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 1004403883113906214) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 846758100785922068) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3244369) (lf 909818391979180070) (lf 872488965)) (node (lf 15101075617) (lf 8265105198911463276568) (lf 15101075617) (lf 15101075617)) (node (lf 59928551710733) (lf 8265105231896812109908) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 103360469008444) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 3449251) (lf 1062952873400860732) (lf 13624500363)) (node (lf 855780147877691534) (lf 1080959575597105192) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820755) (lf 860268902083624972) (lf 6241820755) (lf 6241820755)) (node (lf 13724918087124272316500) (lf 6980100176) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1220629) (lf 1008922875703066708) (lf 1220629) (lf 1220629)) (node (lf 31339772715033) (lf 131954281152576) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956382669815962) (lf 1004423673115541524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 747674510937079820) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537051025429) (lf 9298122862643030704144) (lf 33537051025429) (lf 33537051025429)) (node (lf 680003) (lf 7822347334334842257472) (lf 680003) (lf 680003)) (node (lf 942187) (lf 1004423674323501094) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 747687705076613156) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 8707746001783609655338) (lf 13221601413)) (node (lf 1368103) (lf 105563585773596) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465358) (lf 8855446079352376918102) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554371817700) (lf 909834883244310596) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 85771571798148) (lf 954852740864573456) (lf 990902974870585418) (lf 85771571798148)) (node (lf 1369155863667130408) (lf 136347495530536) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 51132995510293) (lf 846753702135431180) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926621122665) (lf 120953259155548) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14295441557) (lf 8855121781696298680336) (lf 14295441557) (lf 14295441557)) (node (lf 16711622809) (lf 138552290541646) (lf 16711622809) (lf 16711622809)) (node (lf 51132995575837) (lf 860290893927120932) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105473) (lf 7453367388276404027404) (lf 2105473) (lf 2105473))) (node (node (lf 103914386137229) (lf 837753097467265048) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687948871) (lf 963883575726948428) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990851) (lf 122606955659306) (lf 1990851) (lf 1990851)) (node (lf 3244331) (lf 8707691955289546227748) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 97864320352306) (lf 13355835527)) (node (lf 57727112241189) (lf 1116978477548535836) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750395921) (lf 105012756471820) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040714415) (lf 107764958265412) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 11678277678) (lf 129750157590632) (lf 1187857)) (node (lf 12685041829) (lf 1008926169741606952) (lf 12685041829) (lf 12685041829)) (node (lf 1108007568553951430) (lf 76972794044428) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 5460866824533992112136) (lf 8255135803) (lf 8255135803))) (node (node (lf 1253401) (lf 105562780467216) (lf 1253401) (lf 1253401)) (node (lf 68723570860061) (lf 136355548954736) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053717661) (lf 990882084351082532) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249018081) (lf 6272631656766815633428) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564833) (lf 117657945423896) (lf 1564833) (lf 1564833)) (node (lf 13289160840) (lf 1135024762163740748) (lf 13289160840) (lf 13289160840)) (node (lf 15906676901) (lf 122607492530226) (lf 15906676901) (lf 15906676901)) (node (lf 3522875) (lf 945846088681275428) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 846767994779959334) (lf 1106053)) (node (lf 4362346513) (lf 1134990677303197720) (lf 4362346513) (lf 4362346513)) (node (lf 1053955576127045770) (lf 9150548944137946316878) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449976939) (lf 105015709335608) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885787659) (lf 3285391) (lf 101162855235640) (lf 2885787659)) (node (lf 102816082649227) (lf 12885426216) (lf 102816082649227) (lf 102816082649227)) (node (lf 118211795902611) (lf 74773166686216) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986896947) (lf 1004418179181199434) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570256915) (lf 117658683621452) (lf 5570256915) (lf 5570256915)) (node (lf 101717107859607) (lf 131953610063926) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 882786897200971796) (lf 1794139) (lf 1794139)) (node (lf 141304224653501) (lf 6051198665889813790732) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6107144219) (lf 8043708236831480463376) (lf 6107144219) (lf 6107144219)) (node (lf 4362575929) (lf 8265006138411358617658) (lf 4362575929) (lf 4362575929)) (node (lf 140752589668572) (lf 882796792805621798) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244301) (lf 1062930883168305172) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 945847188192903206) (lf 1409392645)) (node (lf 417827) (lf 9150566928849641881624) (lf 417827) (lf 417827)) (node (lf 59929625501773) (lf 8265123246295321624660) (lf 59929625501773) (lf 59929625501773)) (node (lf 110016824881924623630630988) (lf 103361072848956) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9887580933094851559428) (lf 3416479) (lf 1062952873937961020) (lf 9887580933094851559428)) (node (lf 8781505959233624260750) (lf 1080963973643681832) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995625029) (lf 738667311078342668) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798647) (lf 7785406544) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981044251920580612) (lf 1117010363385823267) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023593) (lf 14227767372) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057755) (lf 1062930883168428052) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 765688907835981836) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569869) (lf 9150593946049359642640) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728707) (lf 8855365002464456196160) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 1062954526560845862) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 7231889378995314442276) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3539291) (lf 1062942977796210730) (lf 1105927)) (node (lf 56628540137479) (lf 131951865233436) (lf 56628540137479) (lf 56628540137479)) (node (lf 1071978770998051014) (lf 9298239994716249522262) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584211023) (lf 122608700489796) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723147) (lf 1080953530431176720) (lf 111058459885642) (lf 5301723147)) (node (lf 11289920813158002606098) (lf 1080977167783411752) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510330785941) (lf 1004410478438940684) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131065) (lf 120954064461916) (lf 8121131065) (lf 8121131065))) (node (node (lf 1237015) (lf 9664004112) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 131955623329876) (lf 33539064487979) (lf 33539064487979)) (node (lf 105180088500219139439820828) (lf 1004410480049553444) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8658067521) (lf 882782500563746828) (lf 8658067521) (lf 8658067521))) (node (node (lf 6936696433977169445004) (lf 954846689523728408) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027736546106338197510) (lf 1117005965339246668) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 122606955855914) (lf 1876069) (lf 1876069)) (node (lf 3162419) (lf 8707709969688055742500) (lf 3162419) (lf 3162419)))) (node (node (node (lf 22541666230281) (lf 3228003) (lf 846777892800528440) (lf 22541666230281)) (node (lf 31338833174537) (lf 9150512887853136592924) (lf 31338833174537) (lf 31338833174537)) (node (lf 12396644407632502292496) (lf 129755190755423) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 70926084186217) (lf 1004413780866187334) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5435957261) (lf 13087801408) (lf 5435957261) (lf 5435957261)) (node (lf 12685090965) (lf 1135030259721961512) (lf 12685090965) (lf 12685090965)) (node (lf 9076798001593970114710) (lf 1062972117002059788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 6789140484234552836104) (lf 16980598971) (lf 16980598971))) (node (node (lf 84122774184073) (lf 117657408552976) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685107357) (lf 7822257252446690033710) (lf 12685107357) (lf 12685107357)) (node (lf 1135030266232520860) (lf 122606553202724) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17248821441) (lf 738671709728833556) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564827) (lf 136349643374616) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 1135026961187029068) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 1062947375842844722) (lf 7986815079) (lf 7986815079)) (node (lf 3440961) (lf 1062939679261524004) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 7453367402570055188518) (lf 1204359)) (node (lf 10805813393) (lf 8855364980474223640600) (lf 10805813393) (lf 10805813393)) (node (lf 51132727140427) (lf 9150566958536455831630) (lf 51132727140427) (lf 51132727140427)) (node (lf 7181262891) (lf 1062972119954849848) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3506545) (lf 8117450201319434911804) (lf 9597722763)) (node (lf 1053944578863022218) (lf 14362001448) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410953375891) (lf 990866691188293640) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 1062960569982378058) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 138546787221539) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 131953878499386) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 909808494965243924) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 7231862344203410636812) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12550643867) (lf 9298086833846011674640) (lf 12550643867) (lf 12550643867)) (node (lf 869299194305118368) (lf 9150566947541339553850) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 140752589668512) (lf 909832139229970470) (lf 140752589668512) (lf 140752589668512)) (node (lf 3457297) (lf 6567788577942053109796) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3293523) (lf 1062940778773151782) (lf 4630683653)) (node (lf 1466531) (lf 9150666008041444212760) (lf 1466531) (lf 1466531)) (node (lf 51132458639373) (lf 8855446078252865290324) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788191944845590604) (lf 1062954528037240892) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9887797112474236461060) (lf 3383707) (lf 990899676335702084) (lf 9887797112474236461060)) (node (lf 4362461201) (lf 1008911876090232872) (lf 4362461201) (lf 4362461201)) (node (lf 64327135158293) (lf 860280996711710732) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 115461539561554) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876947) (lf 1080987066810892384) (lf 10268876947) (lf 10268876947)) (node (lf 12953526455) (lf 16107044940) (lf 12953526455) (lf 12953526455)) (node (lf 51133398294557) (lf 860278799299035172) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 828739302619283468) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736230924) (lf 702645109854011416) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11953940561512599404548) (lf 8855392024062220468288) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876131) (lf 860290894329774122) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 765702103586127908) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764852231) (lf 3293533) (lf 1062942978333311018) (lf 4764852231)) (node (lf 819750800901554310) (lf 8264979100320919928860) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8781650092016033906830) (lf 9298167939321234718810) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194347) (lf 1004423676336767044) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956871) (lf 1116999920173121560) (lf 1062970465587003472) (lf 9731956871)) (node (lf 16308953267) (lf 1008922871206674472) (lf 16308953267) (lf 16308953267)) (node (lf 120960574963860) (lf 1004413776973873164) (lf 120960574963860) (lf 120960574963860)) (node (lf 140754200477880) (lf 129757338239080) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10268893319) (lf 927820693310341136) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550600218) (lf 131955757547606) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 909817291058266148) (lf 139103322218715) (lf 139103322218715)) (node (lf 8657969249) (lf 990868890010124300) (lf 8657969249) (lf 8657969249))) (node (node (lf 270351) (lf 1116976278524985368) (lf 270351) (lf 270351)) (node (lf 13893165191) (lf 1008922871206674508) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 122606955954218) (lf 7047258149) (lf 7047258149)) (node (lf 3359031) (lf 882795693897973796) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740061028098951421958) (lf 3178857) (lf 8707746009480191049784) (lf 9740061028098951421958)) (node (lf 2751766537) (lf 9298113862040845713436) (lf 2751766537) (lf 2751766537)) (node (lf 1728595) (lf 1004384089891045384) (lf 1728595) (lf 1728595)) (node (lf 7584194641) (lf 1004418178912763974) (lf 7584194641) (lf 7584194641))) (node (node (lf 88520417976457) (lf 16107044899) (lf 88520417976457) (lf 88520417976457)) (node (lf 103366442500244) (lf 100067235512366) (lf 103366442500244) (lf 103366442500244)) (node (lf 8120967255) (lf 860277698713649172) (lf 8120967255) (lf 8120967255)) (node (lf 16846119099) (lf 738665113464373256) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715631349909) (lf 138548129792016) (lf 101715631349909) (lf 101715631349909)) (node (lf 16980123837) (lf 8043708253324154880046) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 105014367256612) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 747678907372978196) (lf 3219847) (lf 3219847))) (node (node (lf 1826967) (lf 7084369463003828371480) (lf 1826967) (lf 1826967)) (node (lf 58829979639883) (lf 1117024657037197388) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911047) (lf 860290895269298232) (lf 16040911047) (lf 16040911047)) (node (lf 3178821) (lf 765703203903062054) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 7231952430489609371686) (lf 286725)) (node (lf 2214830105) (lf 927825091357147160) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233316286277107722) (lf 8265096221399022469198) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642343) (lf 1004411580903374904) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731907717) (lf 3342697) (lf 990893079265935416) (lf 9731907717)) (node (lf 3825541129) (lf 9298140883638609985564) (lf 3825541129) (lf 3825541129)) (node (lf 102158438020456222141603906) (lf 1004400582565707784) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175186156) (lf 1062958370959122502) (lf 16175186156) (lf 16175186156))) (node (node (lf 87970662170760) (lf 16644595832) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339772796967) (lf 116559910174766) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120868889) (lf 860280997248581652) (lf 8120868889) (lf 8120868889)) (node (lf 68727329235005) (lf 828737106011947016) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 828750302635278484) (lf 927820693310636048) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 516155) (lf 9150512902146787754038) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 860285396503117862) (lf 1827035) (lf 1827035)) (node (lf 3178761) (lf 828743700665794580) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3539279) (lf 909818389563260966) (lf 1335443)) (node (lf 15100813465) (lf 8855392002071987912728) (lf 15100813465) (lf 15100813465)) (node (lf 42336231399437) (lf 9298239990318203011150) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1004410481660166204) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3309941) (lf 909830485801779260) (lf 13624270987)) (node (lf 7449468967) (lf 16912449576) (lf 7449468967) (lf 7449468967)) (node (lf 8929206032956583854226) (lf 1062972116733624328) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867109) (lf 122609640030288) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161240211) (lf 1080977171206242382) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558569) (lf 117660629778496) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191345281055680184474) (lf 945837291984273428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007735) (lf 738667312487628812) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 8265105194513416765456) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 1008911876090331200) (lf 565315) (lf 565315)) (node (lf 942183) (lf 945860936248999974) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 747687703466000420) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 7453367404769078444074) (lf 13221568645)) (node (lf 1315106069256880132) (lf 1116978477548240924) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1695823) (lf 8855419057754612645974) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416036) (lf 122608163913788) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 79174300680324) (lf 3539327) (lf 107759925002308) (lf 79174300680324)) (node (lf 7583637521) (lf 117653516156968) (lf 7583637521) (lf 7583637521)) (node (lf 5704818709) (lf 860288693293219852) (lf 5704818709) (lf 5704818709)) (node (lf 2039929) (lf 115461539659858) (lf 2039929) (lf 2039929))) (node (node (lf 10537345173) (lf 684626313297985552) (lf 10537345173) (lf 10537345173)) (node (lf 136901614297241) (lf 123159127523406) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725987057741) (lf 1004400584444756004) (lf 68725987057741) (lf 68725987057741)) (node (lf 1958111) (lf 7231970430594467725324) (lf 1958111) (lf 1958111))) (node (node (lf 88521223348365) (lf 10200875032) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369543813) (lf 8855446067257749012544) (lf 15369543813) (lf 15369543813)) (node (lf 1990891) (lf 1004410480452206634) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 828752496758816804) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 97863514849330) (lf 11208302727)) (node (lf 2751782949) (lf 981870486714155036) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412305) (lf 9298276029010826690656) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943791) (lf 1062957277017636932) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 105564055535656) (lf 115456506396754) (lf 11745222791)) (node (lf 12685090995) (lf 1008923970718318632) (lf 12685090995) (lf 12685090995)) (node (lf 5839151175) (lf 1004418175020449804) (lf 5839151175) (lf 5839151175)) (node (lf 2056315) (lf 129755190820972) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 95667175669776) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (node (lf 139103322218709) (lf 945846088077295652) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050849) (lf 76973599424524) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319067) (lf 10201169944) (lf 1319067) (lf 1319067)) (node (lf 13356277897) (lf 1008923970718318668) (lf 13356277897) (lf 13356277897)) (node (lf 7852564517) (lf 1004411580500721714) (lf 7852564517) (lf 7852564517)) (node (lf 3359035) (lf 90166933454884) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 8707691956389057855526) (lf 155659)) (node (lf 2214797329) (lf 1008889885857775640) (lf 2214797329) (lf 2214797329)) (node (lf 129207314768011) (lf 8043744299713359953998) (lf 129207314768011) (lf 129207314768011)) (node (lf 13282196222757368004648) (lf 1004418177973239864) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1138699) (lf 3260781) (lf 945857083797553208) (lf 1138699)) (node (lf 1400875) (lf 11677319208) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222074355730) (lf 1004410478170505224) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 111057050402890) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 113260637044812) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 138550143057966) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248285167640) (lf 1004403881905946644) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 139105067180253) (lf 74773770665992) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269787) (lf 1116971880478769168) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 9150566945342316298294) (lf 1564859) (lf 1564859)) (node (lf 6510321745) (lf 860290894061338662) (lf 6510321745) (lf 6510321745)) (node (lf 3326217) (lf 8707709960891962720276) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3260753) (lf 91266445082662) (lf 1409359877)) (node (lf 303139) (lf 8855401009271242670104) (lf 303139) (lf 303139)) (node (lf 51132727140421) (lf 8855401042256591503444) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941613) (lf 945860937725395004) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 990895279094595644) (lf 7453250302387237781643)) (node (lf 1071961176664260774) (lf 1116988373152940072) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704933445) (lf 666609717040283660) (lf 5704933445) (lf 5704933445)) (node (lf 13724936101522781798484) (lf 14966128720) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 46731190542357) (lf 1117009263874179107) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136297) (lf 136352327729216) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 105013293416468) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 8707610877302113878028) (lf 2105595) (lf 2105595))) (node (node (lf 33537319477269) (lf 8265123208911926280208) (lf 33537319477269) (lf 33537319477269)) (node (lf 1614019) (lf 7896134310629814681664) (lf 1614019) (lf 1614019)) (node (lf 876611) (lf 105014501376038) (lf 876611) (lf 876611)) (node (lf 3490077) (lf 8707610890496253411364) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 909820588586516522) (lf 11074183301)) (node (lf 30239724216359) (lf 10469605404) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 9150593984532266614870) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554573168868) (lf 1004413780731969604) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1171471) (lf 954870333050617872) (lf 111057654382666) (lf 1171471)) (node (lf 1369155862459121680) (lf 954876376337989672) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 64327672045589) (lf 1004406080392364044) (lf 64327672045589) (lf 64327672045589)) (node (lf 8658034805) (lf 122610311299164) (lf 8658034805) (lf 8658034805))) (node (node (lf 14295474325) (lf 9150269686876188377104) (lf 14295474325) (lf 14295474325)) (node (lf 136902151184537) (lf 117661971955796) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725718556701) (lf 1004406082002976804) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067577) (lf 882782498147827724) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572181645) (lf 864774695634141208) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834057990151) (lf 981897974504865868) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990819) (lf 945860936517435434) (lf 1990819) (lf 1990819)) (node (lf 3326251) (lf 828752499174735908) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 8117414170323392626744) (lf 11208417415)) (node (lf 3825541159) (lf 7822347314543632957468) (lf 3825541159) (lf 3825541159)) (node (lf 62127843418129) (lf 122606552866852) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855513644349823500462) (lf 107759924928580) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973581) (lf 12215148598) (lf 1140973581) (lf 1140973581)) (node (lf 12685041813) (lf 1080983764853276712) (lf 12685041813) (lf 12685041813)) (node (lf 999917328870719638) (lf 122604942589964) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 6051162634893771505672) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677893641) (lf 9664299024) (lf 1677893641) (lf 1677893641)) (node (lf 68723839311901) (lf 138554572243056) (lf 68723839311901) (lf 68723839311901)) (node (lf 1135030266232520916) (lf 1004423674189283364) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17249018049) (lf 6789140490831622602772) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826977) (lf 119856968712216) (lf 1826977) (lf 1826977)) (node (lf 13289160840) (lf 1008926169741606988) (lf 13289160840) (lf 13289160840)) (node (lf 15369543845) (lf 1004418177570586674) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 8707809048879858073636) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 846767996390572070) (lf 1138821)) (node (lf 6509830161) (lf 7896134288639582126104) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173196812426) (lf 9298122896727891165262) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255283307) (lf 101162049855544) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033271307) (lf 3441009) (lf 1062950674914705464) (lf 5033271307)) (node (lf 837765199679471754) (lf 622632) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605361361107) (lf 122604673957896) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332403) (lf 1004423676739420234) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570453523) (lf 119857706909772) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669479) (lf 136351656640566) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 1004410478975811604) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104127525053) (lf 8707529812508821061644) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6107389979) (lf 8265069165716397735952) (lf 6107389979) (lf 6107389979)) (node (lf 8657575993) (lf 8265069188806141919290) (lf 8657575993) (lf 8657575993)) (node (lf 123709958095008) (lf 1004410480183771174) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260685) (lf 1062930883168501780) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483134469) (lf 3195219) (lf 8707809049979369701414) (lf 2483134469)) (node (lf 1351843) (lf 8855446045267516456984) (lf 1351843) (lf 1351843)) (node (lf 51132727140365) (lf 8855419056655101018196) (lf 51132727140365) (lf 51132727140365)) (node (lf 13429788193594314408036) (lf 103361073111100) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887797105876965343236) (lf 3506557) (lf 909834882237677636) (lf 9887797105876965343236)) (node (lf 4362461225) (lf 1116992771199516712) (lf 4362461225) (lf 4362461225)) (node (lf 64327672045651) (lf 1004392886252634124) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 14966227024) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046450943836164) (lf 1117010366271782998) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023577) (lf 14362001484) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332555816989) (lf 1062972117538930708) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 8707628891700623392780) (lf 2105535) (lf 2105535))) (node (node (lf 85837127537679366701088780) (lf 9150666003643397701648) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1613893) (lf 9150512907644345892928) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 1062972118746890278) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 765702101975515172) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3178845) (lf 93466273644586) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 136349911810076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 999912930287337614) (lf 9298276023513268551766) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584210991) (lf 945863680263340100) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723143) (lf 1080943082922860560) (lf 115455700910160) (lf 5301723143)) (node (lf 11289920815357025861650) (lf 1117005965339246632) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 117112149942421) (lf 891789698409218060) (lf 117112149942421) (lf 117112149942421)) (node (lf 8658034745) (lf 122610311397468) (lf 8658034745) (lf 8658034745))) (node (node (lf 3691192343) (lf 783705503087001616) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232299) (lf 136353669906516) (lf 67624059232299) (lf 67624059232299)) (node (lf 105181121531399715726983196) (lf 891802892548751396) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658034801) (lf 8707754992490189996044) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 963853888912687128) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504384708614) (lf 1135020364117164108) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726437) (lf 1062954526829281322) (lf 7315726437) (lf 7315726437)) (node (lf 3227955) (lf 846766897684250660) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9739988966106397196292) (lf 3260771) (lf 7453367412465659838520) (lf 9739988966106397196292)) (node (lf 57728185999399) (lf 7896161312436369653788) (lf 57728185999399) (lf 57728185999399)) (node (lf 12396716465226540220432) (lf 630578720997998600) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129722695761) (lf 108858027147334) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435957257) (lf 14362632278) (lf 5435957257) (lf 5435957257)) (node (lf 12416491669) (lf 1117024657037197352) (lf 12416491669) (lf 12416491669)) (node (lf 6510272597) (lf 105012756643852) (lf 6510272597) (lf 6510272597)) (node (lf 16846315739) (lf 738665111048454152) (lf 16846315739) (lf 16846315739))) (node (node (lf 101715094462613) (lf 123154966773776) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091067) (lf 7822284274044454305838) (lf 16980091067) (lf 16980091067)) (node (lf 1135028616763703452) (lf 1062954526426628132) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9482761497348356702400) (lf 8707601874500905631764) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1826971) (lf 138548666662936) (lf 1826971) (lf 1826971)) (node (lf 50033081294923) (lf 1080987063388209228) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047274567) (lf 1062972119552196658) (lf 7047274567) (lf 7047274567)) (node (lf 3506497) (lf 90167738957860) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3539277) (lf 882796791798988838) (lf 1597575)) (node (lf 12953329821) (lf 9150512885654113337368) (lf 12953329821) (lf 12953329821)) (node (lf 59928820162635) (lf 9298140911126400680014) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040960235) (lf 105015709433912) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403029131) (lf 3178869) (lf 882808888037507132) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 14630469672) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605092909203) (lf 1004423672310235144) (lf 133605092909203) (lf 133605092909203)) (node (lf 1126035163082014898) (lf 1062972121162809418) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 14161191059) (lf 138551552344140) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 136351925076026) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439131) (lf 1004413777510744084) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513899808129212) (lf 738667310071709708) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698127515) (lf 7896161305839299887120) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231151800) (lf 9298140900131284402234) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 1004413778718703654) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 6789149506826970382372) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3342675) (lf 91267250585638) (lf 4630814725)) (node (lf 1351717) (lf 10469310492) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 9150593983432754987092) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314358860) (lf 1062952873400983612) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 86321394720907) (lf 3408255) (lf 107759119499332) (lf 86321394720907)) (node (lf 7583834159) (lf 1080969471201902632) (lf 7583834159) (lf 7583834159)) (node (lf 6241820741) (lf 765688908842614796) (lf 6241820741) (lf 6241820741)) (node (lf 16577880279) (lf 115455701016658) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108257235091) (lf 1117015860944044099) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639129) (lf 16643981388) (lf 12416639129) (lf 12416639129)) (node (lf 51133398229021) (lf 1004393987374891044) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056383) (lf 8117396131735627300876) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 7600761203478323494936) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 8043744292016778559552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925351) (lf 1004406082405629994) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 8707628904894762926116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764917767) (lf 3342685) (lf 828760194950823986) (lf 4764917767)) (node (lf 1035927981531652258) (lf 9297996768450533867548) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 53331750412365) (lf 9298239996915272777818) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 107759119401023) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745239183) (lf 1335336) (lf 129749620686928) (lf 11745239183)) (node (lf 12550824083) (lf 1080980466318344232) (lf 12550824083) (lf 12550824083)) (node (lf 117112082825364) (lf 76972189941772) (lf 117112082825364) (lf 117112082825364)) (node (lf 140754200477880) (lf 7785480255) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12282175639) (lf 981863889644093456) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648939) (lf 136353804124246) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977949) (lf 1004413778584485924) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969217) (lf 76972793921548) (lf 8657969217) (lf 8657969217))) (node (node (lf 778273) (lf 95667712540696) (lf 778273) (lf 778273)) (node (lf 15503909063) (lf 1080980466318344268) (lf 15503909063) (lf 15503909063)) (node (lf 7852630117) (lf 1004403883919212594) (lf 7852630117) (lf 7852630117)) (node (lf 3424567) (lf 8707745998485074772004) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740061028098951421956) (lf 3211625) (lf 882806689819557944) (lf 9740061028098951421956)) (node (lf 7046766629) (lf 8043744272225569259548) (lf 7046766629) (lf 7046766629)) (node (lf 50033618231379) (lf 738665112055087112) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584161873) (lf 990900776048754758) (lf 7584161873) (lf 7584161873))) (node (node (lf 720655664502898824) (lf 16107462768) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101167016476820) (lf 102266258800686) (lf 101167016476820) (lf 101167016476820)) (node (lf 6510272537) (lf 738671709124853780) (lf 6510272537) (lf 6510272537)) (node (lf 2072701) (lf 747672311913824264) (lf 2072701) (lf 2072701))) (node (node (lf 101715094446217) (lf 783705505100316688) (lf 101715094446217) (lf 101715094446217)) (node (lf 139101174472861) (lf 8855392014166615818286) (lf 139101174472861) (lf 139101174472861)) (node (lf 778331) (lf 90167738884132) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 747678908983590932) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 9150404799263056248856) (lf 1564815) (lf 1564815)) (node (lf 50033081278475) (lf 1135039055815114828) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911015) (lf 846777891391242296) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 7231925408891845099558) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p30614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ae2c3852a8b2f16142cb45958b0a16522cdc5850b3547fe1d891fea3f70d1c8fd51db8bda46228e7c3b523b5174611d91ce803f174400f437f843e0dfa894c589225144d61c89134a43f198c345521d913e1ab2158c25d04c617fc15847b58f6a079290dc11f223a47040365219807a0efa90bc137115b46cc1df47df915a1f7a90ac06b0405446e88d82d4a427482c35652118446041a907c6ad241b0efc905c805114d48260878ab6a40f087c1d15205844a0e8a901c7a7114d48062f583c885571d2c1558202a3ff01c430283e4a3fb039c0718028877f0e9c1df51fb87221af40af831e8b33159c2cc498788d6261a8fcc4c9098a3dea8fbc39301be447a3d8c7fb0f6147d628184f915cd2ac6283850309f228b24fec65f0cba174a18dc39102be0c6a4e7c9fd1562273c19589ca95630cdc1988ab093fb0ce4197833513f946c62f791b0a3e71cc439c8718956f0e9c01e813523660efa4ffcab713fd47a68f48a56a3e3162436183df09e547be2c490fb23ba1b0c27951ed844e061a8f5c3b30c5a174a8f4cb2f06d22c7a00fc5c3003e098a1b1c38f06c5479e0f381f103052e16022806701191f3e30d80950b660a4443d87ef0f9d2ade5c2833306522ada5c2cac1065a2e12029c053079127fe4ff89dd064e28128f2c11f094d478e8ec91dca3c3007404651df9ade12b46b451dd80ce098a8edc5870b1212828ecc6030bfe1d2a16ac23505a912961da811f0949475e37a8362a3ab0ed425251d38bda03328e8c5f700b2183c03d88850f1b21843c64365871e0d928e7c62d015a0a72159c393056547361c6821f0739472e2ed860ea39319ac33385d28a1f139c28743bb874e0eea8e3c233012a0a4a2cec7710b390e963ba83a4a38b176c1df51c397e22ffc29a8bf6a383058427851bf807246e28dec1e703e206128ddc23301360a4a8dcc5e1078120164308804a36f079c0f8818a8f4f21843d351b586721ab28d9c8070f531fbc3d451b180a6033287dc60521f511662c280e108b146be3ba822d074546b606f810486ff0dfc8d5c769074546a63aa8398a34f15f43ae84710b25469611483a2a3470e9c21885e1077946862ef87050c79467e2f1861b0466025412382910f961eea8cec7d50f41466e1d8858b0b120f92125c22b049546563ba9194a333026c14851978d26132408786af22360b5a3eac8af0fa9042659d863316d5040e08481eb020546562c2822d0b3906360708100831306240f4818ca32704a4254430f87120c3a8c8c033077a01dc8c7c7890ffd463601983bc80db0ec403680eb07c9462e18990faa313012c06651878146104a8c2c58902d200a40cc8202930f11c42328986836f15f42c981b7230721943d6c8b50f591bbe37886ef0ba54606114824b81be041a066c2370495032606480170199098611c8260a2ff028c20a50fb847243ea8bec38d0ede0d141d25177a2fa43048bb90b6a2fb45f421384251ec145f6868843f1eb145ee1c683a4a2f3065428d5177885a10947a751198b1603ac88c51758146105a8b9c3b10566116403883e4a2e31bdc24b8528a2df45bc860843d1ec145be21d84411e9d42f6818843f1e553d767ae90dd087e42f28b6c7f710d721b4435516b8452041a8b4c049223a00a28b3c15f044a0d0c0c551658b0a15a42cc516381be08a407f514d8b66453431e516189a2043c09b42458bba09122fdc5fb00c20f5a8afc223031545763de878991621e228adc6630d11456611787bb04891b9623e84da8dc31b9439886e0a2af074c0655155911a1efa8a9c2850485454638184410c79453e13f8242a29b22244578870a2971c0c26786ae848f08bc01b8246a293186431c5147845e091a8a2c61b0c71450e382863aa283086c0c3513f877a44f631e913b90022236455888ca27303f406151378e0a1aba89ac6c502d60c7a408c811115e1ff2899c17b02ea080a898c5e5007a13441e0512f8b9a16e41e4512d897a044409b512b8bce091a894c6c502d613c2893c137224b1f043d2c8950f49448e3308688a24318942e980250539447e33182b28f070284061462b83de07a4278874b092618ac2e9468d8b0a167231fc3b30f0518ee31f85a10c751a1e34387330d191e0e31680ad08291df62ec87890f1a1df43c188a1110a1ab42d3860ea23b046c08c8202a2371f54457889ea23319b422c5117872619b4159511587260ac2391c58b0cda1172390c7210e5e1c8a883c0090006441a889c58b08b1202645788108ef71dec4045111800e00042fc82568f9722bc3e5510f800e000c30d8290a21b0584101483b8c361864823477f8efe20ea885c009000217dc1ea487f8efa21fa884c60f0b4e1aaa405c77d1015441e30c8404a20b1b443075103902222bc44451018bde17b486242ad87260ab23e3c8af0f8d43fe3eb87cd91561f323cec5f90c1d193e434889b0f3905a60b281690051192e32785b70c95059e0b381630051056e0ae815b00510e8e1c683a2a1fb1bcc0cf8528a1f701c413150f98a0a140c27b8a30a1ef19fc33e9092a1eb284c5fc84ff17d5090e1178242a1e719f433f90b0a1e31cdc39a806b00de080a78acf150a0613e46224f1598b613dc6244ef1809a0f22777c3a7098e0eea776ceef1dda00b40188f149ddb3bbc77880371dd93bbe017803500763bba877c2190731) (ReplayFast.packedGroup 6 0x176c1de52bf832a146295ec1f30a554aee203844ca5731244894522b81d648aa95bc0b7256b1e6c40352b38c1e4ac643f87fea55f013490052ad808646fc01452aba37e0232954c1f3020d4a9e115859ca54b1eb40dd52a3a1f60fc2950c12100514a7e06d8104a53b08ac3b3868ca5370f7422d529987b20fa2427c84f10c94a5e0dd92958f5e1fda949d26f077d4a460f5868c85c7096c1718028a51f019c014528d8ee646922b5c7670ad546160609184a4f3064c93c528b8332066c014528982c213ca93cc36d24f146ae11491aaa50f02ec31e879b11254a1610f877307454a0e307928190fe1ef293fc19306d206ea93ec54b0ea6164a902c769240949ee0c992798dd60d7293bc625053144362c4910ca4eb1dcc34552738e1a22943f9521b828a04ec01451a78eba486c8d35271855a0acc333829ca4df1f14403451b8dda0fdc28d526d82ce0c82935c0d9089d458637e852c8e1714b429584910af119663758193070e152c3a9820d0afa218c43287e70f5a22941ae835b037206ec386870b22c2025430d8693021e02cc31c88890f961f54438829105aa1ad432c8876a4d3088c07f526782be0c7a329c7d510e20b5435a865310ed499602480c4a4c7037408352618e1a22e63d888b8a4bf0384083525d8dda0d7292dc15f064149661ed85d2a4af019c1305255a436164a929c2210d19067e0cf852aa4a307cc080524f8fde22da923c20d248d493610d814903ad492e1ec8456a4931d04279479f8f3e1fda918c0df222915ae2b59230a48f469c8c181baa48b05840968184a487037c9165241a2da164a91fc01b053948be3b0922ea47b010491dc0a3019548e6379852aa46f089c34652358456166a919c22b0d1948c6110859aa45f0ccc429522d8cc64452915c66d222948a63bf8802a44f07e40c5521b8e1a229443251ef871a0e928f1c8050f6d47163c28862a37f018c0328202a37308948bd51a983ca21ea8ccc66108b5465e00d808ca3231794907518d87b213ca457c6e9115d45e6330868aa2e700f4907516f8cc60aba8b0c70b0bbe1c32315c23b0c5545461c9921aa2970e4c8b942ab87260aaa3e7c2330f9d44fe1d3913ea213176488442b184720ac2895c23923c5448611a9196836f08340db50ef874e46427aec23923dd3bbe11d912093ff177c8a549cf8bbe4542463d16f1eb916662c28598918b10fc8df48c3806647121e4c3b3079123064e789fe917b0e148d448b5874e46e2459c3a7231922c630e9198915f15fc8bc48ab807644aa44dc5e7228d0916117824490db00f48b046b98d721b6a430c5dd229d0a4e1198292852308cc1484409875610222c9c57d0b250f461d483d087af0ea41eb431187120c4212cc23104b1095e1188256880b0eac202430d87120c32120c22f04810b5e11a82d690a70e148774399870a0e621dec3a707791fee01e8eee87730e9c1dc43c1874e0f02245c3ad09150f4e1d483d287ab0ea41ea4487875a121a247c3ad091d12261d684888a3715fc28d444d8b0611323d9c7fb0f651fe63fd87f88fdb1fec3f647e38ff61f8a0f2c86d03c91ebe43687ae904b21b441247ef90da214a3cfc86d0f3d004e3f780128fa71fbc3e947c58fde1f123cdc7ef0f351e3e3f7878e8fb71fbc3ed478190c21e0242ec86110b92126430884890632184418479990c21e6241ec8611079226644d88989047226c41148a5916a22ca427c8b5109d207645a881c8fd322d43f44877917a21da3c2c8bd0f09213645e884c904322f441047e7917a1f9a3eec8bd0fb9225644a88a490b7225442d4847912a211a3f2c8950fc921664558858905b22ac4164815915620523e8c8ab0fa11e564558794908722c4421482b916220aa438c8af10e11de64578778906b22bc41a472d91861cb245fc8c70e5922ee45f872c90f72314396487991821cb243bc8bb0e5916ce43b85b290eb21d42d9487390e616ca438c8710b651ee643d85b28f6f21e42d941e58f6e07923d9c7b903c91e163d981e480271e1400947818f02004a3bcc7790025489602884d924410d6e1c3835a86bb0e1c1ae45198afe1462228c58308a1112e2c1844a889f160c22744038756100a203c3ab080d10061d58400891b0eb42465201875e48022cec5850b390e9611683a4a3bb08e48ee4ef1875e3bc2029c3af00a547062c491c0a3d708ec8f551d7871e475a8f2c3b523c9462e302918aa34f085c8d351bb8c3a46ea8d6c2292359461e1d99186a3271a748c95175876645d2898c3a72261488e2f18246a2cb08848b2517f876645fa2fdc3a90bf544be026912ea2e3161c8b8511f8726447a87ec56521f90abe1c982ae856b0e4c15a445d8b16117214bc23b052d0a6e11d829a853308ec14c45258b0e1492910c3af079110661d9841888270ecc20944118766104222bc58b08ad11562c5845488b7162c22d431d87220c72190c39106410c8e1c8832289430ed42504361871e0d82131c23904c5097e11c825e84cb08e4132429d84760a72254c3b50951128e1da84a284bb08e412e44f58b1213d2279c58909e513c62c484f0863f0e4418f42e5847a0b9214fc23b053d0f961d883e4882b0ecc20a44178766105a253c3b5094d13b62c484ec89df1624277439f871a0e7a1d0c38d07410e761c6839c8a5b161c29645298b0e14a2293c5870a4d)) (q (ReplayFast.packedGroup 6 0x122a98fc7370e8a1b7a98ed1470d5a22543e05319808e488298ac7370e8a1b6a987c39107264c36033825c8fbb1f743f85307a4de090a97dc23b04720aba97bc6eb0e194b1e059820903754986399868ca2bb07ac88945b38efe16ca8adc161030943c63a08684a19b01140144f11844a0e72546c0310502179c51dc07b22ba090a4e9c057006601ec8c783ba939b069c37e852881bb1d8c36f408581b60374014408183360664042808100510d6e0c986eb06b5272e11692c68b9314cc1fb845f2199056635b8159062111761b68b1c803f08a41c680df235a007c88a82ad0e660e8c8bd837b25ed039e2a581ba803f007c3f5915b25f2039c08443a58e624c5a00fc01f01cf08a406f91ad01424c541c689cc803f456c3f58b670fd608a45d180df235a028498a82a9051e08ec97c838d003e0d248bd83a5073a1cc439a836706f60dc45b4829d0b7e16dc2e48625260e462497d926101ce4c6455c88bb15e9007e11480df235a028498a845d13a61d4451d833d071a272c1d19181003e028411d804100ce477487880290b7e068414e49cb8452037c8d680a1262a11744e98751139628ea45dc6eb070e1d445218ab315a649ec35988ba94771fac1148ba301be46b40509315047602c41c6917b074a0e74398837b06e22da414e85bf0b6e172498391891476290c55c8207151a15445644a3b86723c0a4e9c7eb25f20e344e983a516d5274e3f591ad01424be419e89d3053a0dc48d78b6a93a71fac1148ba301be46b4050931525f216fc2db862504c647748c4801501960dec8d78c6715ea1824788445d8fd608a406f91ad01424c5497c838d08ba28ec4e6d1af074a272e1bd8371067a4c3a22ec7eb071a117419e83a513e1117622e82291746037c8d680a1262a272c4e6829d0c4a4c824e6c7eb0452037c8d680a1262a0e341b891af0746270c060819d21e1272e3f5822901be46b405093150352272c14e8371235e27c24e5c0a1261911763a887eb0452037c8d680a1262a0aa41478ba3071a27744ec91af074a0d9c1bd8371067a26e42e889cd21f6272c22e83870dd649ec35989d311771fa42c188ba8fd708a45d187eb263a0d244e38229263a0d245d187eb25f24c8c992931f13ed4c9698e834904522e8c8ad87eb13e54c8e98e834904522e8c3f5915b13e608a406f91ad01424c5498e833d21f60d245d187eb22b64be432593230c1227d2991d0df25ca11944f4532181420a744fa85bf0b6e18248ee91891e214c7e31989e69e233c4413e8ff4a63b08a406f91ad01424c5411d917b073a1cc41b8829d0b7e17249839180a6334c6c78153118bd20efa930c38d22d2498413148bb8caa22ea983c04100ce4c5c8ee52fb86e217441bd822901be46b405093150552117406590fb009249860af92f297470d2c3b7917a951b0db493047eba5f62e8c8ad87eb0a124c443a982130452037c8d680a1262a0aa412680b116da295c2a58a8d06e20e8c1ce872f067a43ec58b8157167e152c96c846b10ce21943ef881d08860fd422e830d16960b4c1fb8363034e2d92546ca8d260d4bee11480df235a028498a838d01820dec8e683a3067a1cbc39a931923012e8e8ad850926224bec5b64a8d963e0db452b47eb8a124c441098229235a028414780b1064a45ec1ce876f0ee60d9c1bd8371053a16dc3129189154a4c6c97d8a8d1746152c93d81930fd54c6e144827b1fe94c1e58f926114ad3c0e781828b04fa3f2a781cf0304fe3bd28add1ad0142456a950c6eb24a943c600f87350e5e43c4101826325424c1a988d2f926220dec8e6834b0a122dc298cc01f0476019c8ee80290b7e066414e92a104054c4611480df235a028498a82a904764c4419e80e722f60e743988371053a172498b804123014c5e0b3802905b60c7a98ac2b30e660e8c1b89270a62346b406f822926220e8c39982b323020e3439a8041003e08ec050806700524c0c87d876f0e624be428484ff09da315a989c16909e54c468d680a101be0dc4938930f853a4c362df8263002a032a8b4c0a1047645a2985c0a1019504260848b66a6130cc40ab86b30621425e84b90930daa43b284bc6d10db2425a950c23b052a4a841b152bf8a02141c616435d83260db4375835c8dd31ba495f53078b7e0a72982c50921e94c0e093812304054c0624884eca5ff050c01452fda4ce057c1778186a5f718cc59f515b8ee64a341b8829d0c4a456a97cc37d23554bde19e82b125eb005400d80caa5e70d240c152f1844215a42cb52efa5de26d422f899aa5df11b42318c22a5db0e3c0ce8202a53703a4330929aa5d706741b252e982920612973c46b08ca2f5296fd2df18c526de9738c63136e119c61252e7a5ce11c42348c22a5cf26d4232899aa5cb19b4075845a861f056418752e381424b82959d2b307794b86312829a86bb1f9c1ae52df97fa117c61247eb8fd606ea073c0e704b60aca96ec13f029600a2061c04101854b6e24884f0a59719b496552d9841a11ac93e52d78dd21c3296ac7eb03712a2696a8a890aa22fe296ac54b0a8e29b2969c82310d14b460b584f2a59f0b1c55247e38fc622fa92ac75324a94b368fe82b2a59703ac159430f8d6e0c3a964d1190ba248aa963c7750b354b1639787330a564b0e0f99112973b1bac3748b9c8fd71ebc3f5526183261bac93081baa583) (ReplayFast.packedGroup 6 0x34347068dfd007a13449068e5095fb331c1768cbd05e22ddc99c8afd19a2388c14b8d251b852bf657e8cad1a220a5c6928d0695fb1cdc317873f0e36338c57e811109a200f46788cca95fb0e3414b8afd1b7a1c141ca8b3095fb044434884d1007a07ec1c9838d05462bf49978b0095fb0e441c98afc99e339446c388a699c7338c71782971a4a373a663c2e905da33dc7218e1f052e34946ed4cbd997a33c41748e1905da38f414b8d251bad32f68ed8cbd05d2331a65ec2ed199649dc6928cbc96ef09140fd8393071a39b42f285df1aa2399c17682e924ee388c7008b771b8539b61228e6d0bc207ec1c9838d1afa3b9c17682e924ee390c70f8b771bb5091612285e90bce39b2763c4b326893af60108019018d398600c8021018934be1e08269a27618e2122ce6104d209148e58d2f007e4ce475e8ee11d8e090a8e5c26703f544de0858ab69cc309147304ec78d2212f408887bb0f861f0441a87a7112a122c09a85010d59394625e8691226d09a69bf85c705d60bbc1348cd11ca23802165c2a3072a0b2a728c29f1b86388c692c1fb07260e345bbc2a3072a2c02134c2eb26723494134803f2526226a4fcc1fb07260e341ca82a313f205345bb4269807e07ec1348e1e853f0e3c1c9829e84d309a49b74d25898a12bc763424583f609b4728803f1a4a0bac12287bd10fe07ec2fc91caa72f1b4c3564d259ca24ce49cb8d25095e00fc0fd826d27334a4c12253979ca200fc0fd826d048a1f0c40284c7077d39460fd826d04821ef443f81fb0bf209b4306867f1ca1273e30d89cea72b145c2035155a2aa18e29c9c5f70cee18329c8c67f0c194e3e34581050cfe03d44cc538d822204d29b3d36704854e2e0e680caa713043c0888d45267235929c3c03f26dd4e162df864ca7072a3c15e8a94a70316fc32251cb9236472a9bfc38f07220474172537d85920b045bb537b8c4645fa9bcc1cf02a54dde2638cfc869b0d34371537589a248229b9c05900f54dc625583bea6df4a4c121429f81420a7a9b6c095016d4dae43f860ca6d3451c9b3c7c3100a0ef29b2c6790c194d8e20f8638a6c31eec120535fa50218329aec61b10e1364e3e28daa83f707ec1c883931b260972982c4e517ce4c145054d9383f6019c6c9535b89ca282c9acc50917cd4d5e07a898ca6ab1f14122535380324882272c4e521ea13f42808a0ea6a30a14122534f8a12311265cc5d919714a0e0878134a3a30f5c2458e158efe203a6dcc5dd1b6b4a0c1224dab806209126d0c4ff18b536760a681849b272dcc1f84d3d8a0214244d349b59356253c27f89b49a07176436891d099731a4c9a04b7387220e4c302807104c9246e48d86d90daa3b8248dce150da2387a193c62322e907ee39f81f516e6340c48d8dab064e364c0288da103f610d421b841d1b6a32e46ce85eb0146188c910841709ae14a20fdcb731a060c9c6c9873703da246c2cd8da100a236ac0fd87451a7a48840a684d709e2163c5f38a0f0a0236be36d90f49a7b0c9c6c98da112361cfc3a487370bd636bc3418db50e3219dc5ff891b1b561c0c6dc4327923636ac193842f1b410c9e48d8dab064e132c6dc4327864e34f401f85e9266b0f046d3c8071b331f148a3491b864e34f448d8d930bd200fc8a387c3100a0ef448d8d931b422dcc6818433083632e46ce8d838092320e0e7923a923736845b98d030e921cdc3a28051244a13649008db90b6e36d46d786830cee246c21c841f197236748ba851d1b4e1b6c25886d11881246e6d08b731a06136402892011b6a36bc33b8d831b724cd43a487370d0648942ea83271a7a08bc48d86391112224c43887c50bee09046cc828519054d363dd87c30f7e20243cc888d080a02dc2348638a69705cc03d53498f861e6405d5343a526451a99ec5f707a12dce9a18b729b1f14748ba4d8b8136187420346378cf218da5b9d33d064e34f401d934b0f761f0c3e087d50f4e225409b813526922dcc6dc4d878f4e4d125b9cb7304164cd435786ad06de1d5419b8d8f0732362c3fa82e70fbe361c98482d4a6930c9c9a48d3ca6970c9c69e803b228e4d262ee8daea68f074c1c1534582e204d29a1c4c91b714d0636884c90d594cfe36886ac96e70e3454a8daf064e09fc69e49f987220e4c1c68b73066227e299ac693266a361a99ec111021e369c99c8d86a67714042455339871e0e44094869d05c94cde3118644a66b0e3c1c8868f0d220b940948da6a64f1b543564d838c364c9c6c150ff8006001414990ff05ad4c7e37f86448aef14742bb4297871e0e4c14b43279b724cd46c58391263e4cdc6d786d3162e0c9c55253379b724cd46c5838d165e1b4c6d7531fa63e4cd617982e905ee363c6dc8d871a064cd465c93372362364a99bc1b10d26043c1d384d110da1e843d287d510060b5c46283551b6a360c93bc38f072649da99acdb905e6363c39f87490e6e476c6d786851b6a1c6c33c870516dd4cce349810f265e0b543ec87d50f4e227c09a83370d594cbe1958329265d4cc69018134a36b1a4c087933105aa1f643ea87a7113e46d409a5331865a0cbc997c13524061ab2996c5d7265719e431c5329812a02ea993c38f0726184c30c829f015a36728e3c61b238d4c963ca87be99070f9c641429781420a5a892c03b026a449412153238bee472a990c699022e))) (q (q (ReplayFast.packedGroup 6 0x34ca8cece6d233943c642187fe9e2b16242c58c0308ce267a3f5c7eb1dcf1d1c39a868a9ccf161c2c591871c3e33bc21f8edc934f16142c4858b1cce269c4c4845f1325399e2c4858b1cce119c2368bcc9ccf16142c4858b1822118c5f347eb8b0a16242c58ee70fd63abc4c38c1108d2269a3f5c7eb01da399c0458ca30b0e16240fe81ef0b16061478a8e6507de00cc8ff8db300ae01dc3c7880721e239b4615919d895e3b02878c4ab077e17947724f158b12161c2c28c4517ca1cd43a186db1e2a30ac0a484d914fe15247674e678fd607f42c2858903de161c2c590f118222f9c1fb8e9b230e104470f808b19de16dc76e8441087e399c76750f19dce16242c590f108ca11ac5e650f18fd607f40f7808b21e20612893c4d11dc943c63f58ee70eba16242c3858b21e2461c74d919d07ee449c298853717b2052453251278b16161c8c38e9b233a0fdc058812d0b123b3c0e7912714c94676058812d0b12162c5e685331d9e073c5389127832a06da878c9fb0fd53b9e2c285890b1631346098be908be3aba733ce65244a06124fdc20103de27ea711c2010b1207bc2c5846508e227ec4c94a03840216142c481ef0b1630446268469134e27ee04581008fd716243a387350fd6388c51747eb8b12275c2c28a2d0e8e080416382bb058a25244fd8a030fd64452711c6850b16162450b85871456387c5058cc587ee3a6a65bc4ab095e39b467345b18b6233bc2ed8cfb098a1b44700920f007e388c65b8cc5199d38062c485870d1e1a446738cc9823e12a2662c5db1cce0bc46648cc505121a4c70086ad112a220a2d8ccef0bb632c401e84c7077e201c40187ff0f8a225443f8cfb0da238041448cc9197233141749341196e16c44554e6d8b12161c7364ee189a233ea736c11f0945399e17b82e9196233ec662803d09a22bf6349810f077e1ff440388030faa1ea457e4e43876a464a71ec30505a938be66c91ff1975388e01f803d196e0be46584e1f8b0e162c70cc623082138362c285870e2e15ba700c5db0b12162c9918cd923fe1e7465d4dfd8dfa069c1b24d2f8c32178469746978d2e1bac16b434f844a0d3c8bd4ddb86ee475a6ebd2b10c1909de36c82770c1d373e14593649a7b079c92849b59a7a26d26e1c5d9268136f61a9829c85971e9c41e82ca9b0f19c498f4d7d812e10ac9ca4d77812e18649a64d6ba1e21b6a6b2c48b001a0f5a6b0c35f0539356e2f39349228d35462ce864a9a9b1b442854d498c4a19326a2c6250c9135060d89127228d349631184149a231aac319860a9a1b1b443054d078c5a105a67ed281048533de3e2922299e310e433b863899c710e407980bc99a310e44c64ccb850a36aa663c6190cee4d8a5cfc0970c322e7a65ec7c1112a4d02659c31304c52e7e216840497331ea409a4b93815602b41b24b9187ca01a41f949f9822e0b5c4fc9146971700840654b758a3a479257ec89505ae21b452fc36d0d5d296e2f3869304860b544fcc7d50f750a5e08b8296912317a401f91468faf17a439fc03f26850a5e34c848c848b188c32641f583ea35446598245052d0e3e5cf8ba10a6e297a14bcd45112233f41c782971a81166e44a888e871f35f426286930bca353439f838f0e6e0d543eb8005022e35944fc86af114e20141e0859b039e053c38e8b988b3735341aa873f071e1cdc0f68a5b09aa35ac38e859b14be15245d04a5b83f60e3c1c982a316e927e61c7838d0e0e35ac0e784d514b60dbc5c947d786aa1a4c16b87d90fae1f5441e87cd113e1abc38287071aee35ac8dd8d5b064e145428e848d1ac9224609683008fb70b5c3ed87b8848b07d46a882451a9235144fc838f071a0bd467e8d7d021e00f43498891114e1e9c09b81a915fa0e0a448c5e5007a0e3c1c686af0dfe22441c14afd9afa1a4c2f2803d0dfe026690686ae80b708c404c805b002527e617a9376848b09142628d7c848b09142f28d7c8e8b043c01e8135233a0b52122cd45048a33f40fd830713f2045c6b28d6115fa35f4192873703da0e443a284d51ad6166c36f86d50b1e2e424fccd7d03f60c1c4fc4b778a3a0c9a57ec3250e6e0e443a28d7d0dbe1b545c549f98d260b543ea889f264d0916096832505fd07d61228afd03ea35f2448c1a9242d0a7e402913083eb091499c8afd16ee32cc6a881f526fe33f41c7839105ca042c6b284b90d220a7c356803d1122200c1df4891807a1e943bf82cba67604d214fc03d097248320fad3391aca12e434885c7053e35044488d7703ea0b2c357889f106a123428a91751ab6026c30e8cbc8597171c2dc86ff0c9907d64488d772672003c9c48cfd05d60bbc6a48d4d0b8e0a7c6a08d6509721a440fa89f90d5907d645487d3113e012414f8d4103f61cfc0fa8cbd0c3a356c05183270a52073c06280ed04de0b2a65ec7cb053e350465681fa9123171c14f8d412672359425c869103f6186c448800f271233f41778d4d0e0a1abc44f87cb195b0a8c14848918b8e0a7c6a0861b2672359425c8691197a33f41778d4d0e0a1abc44888a3107a22342468cad234132f62e393391aca12e43488cbd114e1abc37f8cc6997b1a4465e4cc7871e0e3438287031a9a4d1c6b54891912218f42188d60997b12ec41e8805091a44c4656c515084a45d46ad4afd997a0bc45bb933905da0ba46638afd1c02) (ReplayFast.packedGroup 6 0xcc45987fd101210142248e8523fe36cc11880570ef1441e61d84e10f223a6c2c583ff0cfa302261dcb51224e39925a8c5850b0e441c61d856f0ae2472c5a84da78e7a1cd42c285870ade4cbc2b84a878b16161c6028585186a1d1c39a8eaf0d062a1a61dd1071b4e3b0477284e10c5e1e4474d873d0e6a161c7678719096e145c3818c3aa20f369c7608ee509c218bc3c88e9b0fd61cf439a85850e86161c36d8b5109b23b3c38c85170e06318427e8c5c96a32d446d3c4e11dca177c1d787911d3618641d58a070fd607f42c481ef0b0e464c8778df31a6608d4349810f1b4e12ac2698ecf030a10a44ff83e7113e229c742880910e21e9c1e691070269369e2c385890946473c3cbc5b926a513863cb8a07029a3b942708ecf1b4e39942f28797095616242c38d33227a0ed48c992091be544f62708ecf1b4e137c3cb4e398b6a4e126d3c7971dba4d8c2698b519c723b02270c7911d36281c0fe858503de162c2708e6516a206141f38eaf1d0a35d620e858f08922f425a8c4e11cca1e4474d87eb21de3b0428b913d083a3aba270c52f0f2e1e4474d8a07076e108c0a68e651dca12ac2c485871a66138401e9131076a464c4038df30f524a0a3cbc79719de3b742c485871aea3b041da91931cda128c8e78df31a660064085868f0b723b945a88ecf099e488473285e5156d2d462c28587255e2d442b785711cca1bfc0d485e50d5e480c4364d758f2e33bc76e85850b0e3b943488d751d9e4abc2b785711cca1bfc0d481cf0bca12e4699803d24a204e26bacee50f223a6c3f58517096e4d12543c465186d1e5e76e8ee50f2e3b3c543933b1cda3b049b18e6509721e4474d93471aea179c01b8da726994d8e2f59224a69b109c1e04da7806e179c6d353479cda3b0434887911d36281c2c28587009e480473284270072179425c83c11006225435786ff028e15ca9a2c5850b0e30d439a87430db613f461c533b950e4a1e0a68a06950f3b942c485871a6600d45438b511c1a4a1c1da919309a637cc732810f141e44c2943ce0d1d82137c71cca070fd607f40f7933b030938360588b998b0a07bc0fb85870ae238340ea4b518b12161c25584d1097a399476092010032128a543c7911d36108475747979dca1e4474d809708564d145438d33036602ec3cb87a517312a1e9a287911d3610ac2978ee5012e161c9438e650bca132c95888070f3602ec0da8e39150e3b0428b84db16a14d1601a80391a664a1c7325335829a39b2943c7911d3610ac3f590ef1d82145c89ec7350b0a1d0c2c386db17de161c27e8bf2a1df135c7364b99806a06cc2678138950f39b426b82f9095639946ba80390bca4cd23c8c7911d8229f62c485870b16104c20880210b8e12a2507cb99100d1e462c3858b0f22461c67749c181da43ba3c8ca07138234cc0a38a07138234cc70f8edd0f22283c767913d029a1fac2c38a7d05f238e253ec709036a29f423f8a86a27b27046998e1f141e1e4439e87350e3f0be438f4a0f938234cc70f83ad0b0a161c50781d1250e15c437f84ab09b244f473252878b0a161c2ba4a0f9dba4d0c6ea861b1c72283c9a484ab268a13647328ee5118a44ec8d04a0f8e7a1cd438d4791a686375404a8a07138234cc70f8edd0c3616142c38d750bc600dc3c8814d268e4d342b886ff1dba06a45079286a69b4d1c0a693498b0a161c2b753479c723b74058873d0e6a07bc0fb8ecf0e3e076c38481b514b14d16220843f1d9e13647324791938234cc70f8edd0b0a161c3c88441087e3b3c73281d1233b13642b84791806e387c76e85e32686375404a861b233a1e443cd87990f96224c3e182910c720aec12153438b0e162c056862d0831467601b8e1f1dba4db48ce8e652686328c0798eaea6871fac99dc4e707ce3a128cec3ad233a025430d80370bc623143fe88070f961f1414882b9048527064e093399c3e3b724e0c9c1006a044409683ad140e1fac0fe81ef030a139c2598e8502621e941f38803118a39924e0cee503663b3c0d4812d140e1fac0fe81ef097a4ce40c284e71d0a0f9c7578e650862270299cc5850b0e4a4e37f8574a4ef16142c38a3307ee4a4a519c5850b1649da503ca33140e3aba507c5850b0e15bc2b88edd0e7a1cd45078e65264e3a6c2168cef265f074c38d53278b0e162c2098411002e16dc9104a0f9cce109474d4a078e8e1cd42c28683140e4c9c5078461146d4c9e22f84651421281e2c2858b1436281c2358a1c81af035406b8778a64722543554a339c3e3a6c3f587350b0a1d0c2c593230db628cc1fb9277943613f450f4a338b0a161c51987eb0e6a1d0c36d9276a6471fac39a85850e861b6c27249c18b12161c01e85e52262201c40187a9112a04d4357810b02221a3c2548ec0937f161c2c589bd13820fdc4df531f8b12161c72152b1887a0f02949ca3324ef13f451a5251a4061aba4e2c73d0e6a1c620ecc1ef03ee161c51a85370a6227145148381029e076290bc5350a6628528ebc73d0e6a0e0438e513d8b0e162c8c384110826387c67786130b7e006c76e919b1d0a0ea42f08e67227a2312711c1fd03de022c0c54cc58b12161c2c28c450b1630445f391871989280e2c4858717ca14d45f649fb8b12162c5018e23182627ec23389a8a3971cf439a922503a217ac38d519d89723b92893d19d224e)) (q (ReplayFast.packedGroup 6 0x7bc0fb84cd1a5a347c0eb8a6c9a6716242c585f90bee34148ff8d1a94db10ac69d84070e6a16143a186db0da237cc29eca6d0a6e2fe2266c4cd0a7a34cc6ea842b21de1cd43a185870db605247328517095a30e2732cecb09822f820a4c5850b1237cc87a8bf9029214dc5364df38b0e2fca6eac4cd0a7a34cc21590ef080e1b442c285871d96145c5f785890b0e13f45f24daf8da21b647104d33880e3a8c6b286d11a65359639a87430db534ce2c28e91086e163c5fc4b8f8b12162c2fc85f71b3e47fc73a4a338b5a16946b24485890a0f3c3bc493b8b12162c2fc85f70dcb365c8ff8e4a8a7b133420387350e861b6c3728e4f1ce21304368853d1a66365c5198d9703fa16142c487430b0e30e46248c5b1276136c27f9193146a378c191817f171e0c1c7024a338bf208c436884c10bb20eac28b8e591cda3324519868f1af934ce73886d1098217641d585890b0e162c8ff8e4b0bee34cc28b8e59076a464c7368cc91bc628cc34782351afb21c490e4d3383fa16142c487430b0e30e46248c5b1276136c27f9193199228d42e0817f063e477229ec4071ce213043a187350db616242c58c8f005a14f46cb91ff07dd14f673886d10bb217e413c80570c1e2214441878d112a01ec42a853d09b51b963a187350db613342038d330da233bc3724d33880e34cc2fc85f7198934ce20384bf1d461d0c39a86db0dca34cc66485c11afa36861e583e89afb16242c58b911d1934ce2c285890b0e136c7658517186a13f46154cef8072176c2c285870b4e17e42fb8cc519de132c26d92b1187230fc4018535264533be01c8e6d0956484c9584cc58b12162c6dd91ff1d191b9621e80390bb60e9c2c485870dca3a8c25f92b10ffa20246628cef076a464c7368dfb046a21c45f98a338b0a16242c583fd1846305429b84ff14ea05245194cef8b0e136c7658517187133262c48587199133162c485870b5a1a3c6be8cc91d951b9601c85db0b0a161c26592b11006225437284db187230fc29a86b08dcb132c2ed853d8b12161c08f84a90d1e1ab2266c4070b12161c74b8ed7012e176426684ab0a7a331472e86e51d760ed48c98df10d261b4490746e59d2e025c26684071dae14f43728cc5880e3b5c2ec87350e8643bc75d86db0da2281c1d585850b12161c2c58b5109ce3a048ff83e71b5a327c118805704f2183c43e88850ef21e342428da100f52d462c485870b162a1e6248c1507ee2faa29ec4ab140e00040028039005a397464f90ef07ce3aec740869109ce4742266ced71d2e101c7368ebb0a7a00e42668e5c8a7b3b5c7368ebb0d22101c2ec8e97012e2d445438ca31cba12e421385890b0e162c5ec8bdb17960f0424283fd0a7a1ff2651c05124012d467368ebb1da610b476b84070e6a1d0c36d84b10da22f82266c4b109992a1e11782351ade0bc46f84a078b12162c2fc85f7134336b48ff8e808a7b20241d584050ef221c402a83cf140d13862c285870a7a2a1a266ceab012e0eac2c4858b09c226842668e8093433aac05882010b1207bc2c3858b23fe0f9c6d68101193e08c402b82791e2a00b4079807913421e1c242877889c33aac05882010b0a16240f78c2d09ce3a041f3810109c2327a543c54517dd091e2ee8246941f21fc3054a078be6466c74049c18b0e162c8c349a38e122fb242ac8550b0a162461884ff187d21562c285890f23142495f44e181e6268a266c4e70892300a25ac69124a244b2203c4071cca13347338e9b08363aba203ceaf099a101c677842108721382203c4cd080e1cd42c487430b0e162c8c38e9b083e107476e8ecf255e134c3c886db096a3b0465183f707ce3a142738cc510a3142460a4791880e13643c847ed8946473c00e85c123351e460b78d328d2f06a494944cd8d2e101c2c2858909991a5e203816d0e6a16142c487431b5d138699c8e9a899b14049ac405b8d261ea42f283a710da043c35786ad040e065434b82d705aa150428c836d02ae214442a87df0fda1ecc984805b24f512d620387350b0a16243a185870db6120c6d08c48890716142c485870a024d3a203c7911d36138430c8b511cca10942418ecf099a3b0428b84b50fd63b94348848d001e0014203881111691fae212861910721dfc40a8803080e000c45a44cd89063b3c27087911d362d4473284250b12161c1da91931be61fac699803d099a043c50788b48fd74cd45034483950e120c76084d5227a34ca241c7911d36120c04d8dd50476025c677808f00162a1c2708b511cca17842128a070fd6441c69981490296139c74283b125ba01a465189c10189441e241800f0006441c40387a9150e12ac09a51378b6e0a72241d1070ffa202454384ab09c21e4474d8b511cca109430c8407226e34cc89e84831d8144f65a88e65007a441c40387a9150e12ac2c48587076a464c9418df28907120c7575137a50e2a1a893c0692335441e54384ab09c22d4473285e10f223a6c61dc42507712a1e2708b511cca178431787470e6a16242c38eaf0d0630ec543910709063b0473684a3226e34ca241c4e116a239942f087911d3610943f584850906449c651913d0ffa0ee289ec4e116a239942f087911d36109430c83ab0b12162c404840508923a148ff80691b66466c11885f310e1449e2708b511cca17843c88e9b084a18641d585890b16) (ReplayFast.packedGroup 6 0xe46e984410bae12fc1de8803112a0e3c6ee854f8e061aaa1c7c68f19923744348838e899b076c20393430a9e1a3c66484cd071f0e3c76b454f8902076c20385d70e7a1cd43a187190db616bc2a78cef140d153e1d3861b0466153c4388ed70ffa131446245af8c3608cc2eb893b1cba39c42208703128645322a7c43f00720e9c30d823310ea21c48a687950ffa4ca42a788c4899b186c11985d7099a0e9c2428a071d7612e434891e31189133630d82330bae396449d84cd1cb912060ed8480899b0eb422087030d224532240c4070da21202242c3a70996273c89d88c489033b5c2039343071d11fe30d82330bae0e9c1de87fd100221c444686070c710e3e22085d71ce2377401c83bd0c362004446932a83b702c420387350e864c9c26c86db071e3b5c22081db1dae16142c481f71be643d4926853c871f4c9c058840703b61d0c39a86db0e7a136438c84070e8e1a14100858503de162c08289b71d561c0c33c8c6883b70bdc6d741018012001c05884071a6e35ec08085db03b639aa080c407000e34dc0048d7b14fa3b149a18dd908fe02c42c3858b0822184c0ed8e6b007204043fe83bf09723baa080c2330201076e2c3858b082216dc9a192251da6376439e87350b0a07bc0fb85871dd61c6417c82f106ca39040ed8df706aa1c1c1c7447f8b12162c2fc85f71ccd04061d6810110e109a626c93268013001c70f8407048e1ef443f827f0bba001c0048d3326ca34da004c7470e6a1a142038009048e1efc44687bb006e177411785890b0e162c53e84130822023c00d86130b7e466c134867926562d745b18b491202110475d84851d0109a63e285dd045e3b1474483ad0bee1ee4080c6911dd50026203800909b2161c2c584130822006c2df919b07d102d65508a9d09fe271a004c2470f7e22343e18799006e17742c285870b16104c2b8856f0822023c0d486ff0c2602d407a86371d65001e20384cd0202001c11785dd006e0024123826908fe1cf439a871b269111fe2c285870b5d09a63e18805095613641df8e4f1cd610b430c80971a363b3c25584d91e29002620382470f8222543e1880500124d8c01b85dd1a3616142c385710ade06a437f8269128e3a54751869109721aba134c2470f7600dc2ee822f0b0e162c7278e59127639c41d580970d2221c46ad83fb07f22d12004c40709564d8c01b85dd00120efc40387c5048d002601b85dd127639c413f86d11b69001e266810104d200e40039363240639c2003c4070e8e1cd434280390056346c23f80071ad244f472c40078902175c01c8009000e393c49d8619085a4cac444887123a31a4473844818bae00b400085850b1213647048d5f19021864216867907ce4cac6ac85f7090138262f780528903139c2408c4c88ff48246bd4269899a040468d840704d211fc7048ec51af61a4402784b123a24826735913d89b244f28e8c6d10bb2483a8e5c2f91c813826266873508fe040420381ef0e86472c90184271abe0be41d18e2b05ee382436e91d0a4071cd49b181ef1aaa0be41d182f91c4e101c39a874305ee1b7470291d1872a1b4c59751cb8e6a101c23f87430da2441e36d8b3e817716142c3856f0aea12ac0d483c1256a02ea23fc4cd020209a4775847f1d453b066c08e4785f2391a23fcec1084e11fa760d3631ce111fe04b84070bb63adc1de80f5256d09a608084cd080e1d1c39a862f0d0a09a423f84ab09b23a8c8838e7088ff346c76586790b12161c5aa8b5d08fe2d8a134c7470e6a18bc3428407099a040468d82691d823a546af804f0cf244f472784b916a944f62f792209d83101c2eb8619085a3b043cd889326553b0621680970b0a161c05d81a90ae1283e2c28587100e20043cd8ec08b5f07442b84269880e133408084ab09b209a42eb85a50b5e18647278679118a25063688a0f0ffd09a6266810109b212ac20385d71a36250474a8e4f075a19e421f8269118925063a18735099a040436d84d909561d1c3178685080e346c1d5842d220e175c72c893b0d221b449958679111225044385107885a19e46974f1587561eec3e18805269a3964738893b0d2221c2772c5d71d6e331476eccc7089222244048b9e9d9f16142c387c30f7e1e64760c88d017618f4757c1a90dfe15ca74dc5f900ae09e412b4e8585f21c6a733ce8923fe36da706c5db0bb239c26eac6250539346e26a8e6c9a0b17e42fb8a6d9a7e47fc6ac4947884e0ef2080cd1f0202348c2248d230162101c3a382010e6a07bc2c5938e8f6f08d443886931a751206444888b0ef621fc1eb84fd0c15040668f80b1040207f42c281ef1a36120468b83e718fa0614691810101e610844a389a709fe262a240c4cd1a3e29b42c585891a3647fc68282310756101c69985db0072109c73383bd100a383469b86190f6e1a3c8e78d2909023752733c4071a36347c21380390bb6162c2c491ff1a0a34cc25583c10ffe21fc13991051a75399633c86349bab347c203858b0b12346c8ff8d05046234cc21380390bb60f0440283ab0f6e200444687ff10fe19e431a860b0d4234ea536cd1b080e07f439a85850b1207bc3a1858714da345c1f381851a761b6c3688c5b189213fc51a4a6d9a76025c2138039080e176c1de87fd1012100c3ff887f1a661cd42c287430b0e1b4436d860b18b6119469144cd8162)))) (q (q (q (ReplayFast.packedGroup 6 0x142468517140e073c8ce489b807e4e6243ac4e503a21c7c0ed85f90bee16a436c859f0b4e43bc7368cc5127612ac3edc03f241d13962fc85f70b521b643a187350dc607f42c481ef0b0e162c0968171030e23742728111021e1e348c987b99bce47fc6c444e583fa07bc09681870bee17e42d481710e861cd437186d90b0a28e42c48a3109ee161c2cf85a70b16139493b8b8f230e218466280350f2b4cc49a0478d8b12162c6d491ff1cf91e0e2cf85a7272d16ae2c4858b192247fc64245a98b12162c70391ff1b190e3e11787db10e200148ac41cd8b0e0c9c0ed8049039a1e5439e81f71136101c66285d903a216242c5838f23fe356473a8de71b9208bc1d586930c3a21cc43f86851cf10e3e20381d1198a16a42ec81db1a7e367c6cd8d891b0a08bc1d5919b0c3a17046648da9071e0d5417a8d908b5317642c4858b0b5647fc0338d591cea379c6e48c91045e0eac349861d050a16a22d5c5d91a7e367c6cd8d891b0a08bc1d580690d2618743e78c850b53364c3dc41cd8f2a076c0e88007080e161c2f985ab0b52167c2fc85f70e3e33144308327171e21d46cd8d892336015400d80690f9e32140188dab0f761f0c3c6880500f203b40e68d8501361de408b8da921de39b49b8893a839b012439e81f70c4a0a743c181cd06c521d602484070e7a16240fb858b23fe21d444dc62501420a749c5836290eb17dc6f38587064e2e3c2d385a51b92026c17a8e2906aa0a4c87f87cb0f76226a430c5890b1638ba3e7c26d050a32123dbc5c70b7219323cac2eb03b51c7e2c4858b1a091c2611982a311611c1e02b8a3a8ce7139c62445b18b623352266c27f080d0e8640387c510c1076e69d86730b0e001c65883a11a6e0c9c68f83ab080e074468085dd045e34cc69181db1a2e17ac266887310fe1a162ee827f272113361d08d370e8e1cd4309868b0c91076e2c383271a3e177401f841b03b50e860038cb10b0e162c1d081d11a0208bc20385dd1a4613346998d3b0ce60eac439887f0cee343233ac5870b16028c20c44cd8c32186c68f93431a110e868c38d1e83b70ef440387c5229d07461d081d103b6476c69b41db8c5e0e842c581d10b0e34ec8c38d1f03b6101c39a87430db61b4417984cc8ce716242c386910d26181e6948e431a15076e20383a103a2076c39a87430dba34ec68786d30b0a16242c3858b230e347c8ed8d37099a074c06491b11a2e109471190f4899b34dc69d873d0e6a161c2c58d130e361c146148c6107ee30021d0c1d10096076c11f84070e6a16140f781f70e86161c68d81cf099a387c9b182f905e20bdc2b885750196383436e8ddb074212ac37f801b014236bc8f48ec11c6236fc71586910d620eb4119861d113e21c42f985f7233638a2266c1db03a2073c39e87350b0a161c7428574890b21f430541d183b6001c20387350e8632c42428cf50bae074466c8cfb1c02181c36d86d10cf21332303ccfb080e074466c8d1b19ce1cd42c487430db61b442738481896230c20e8c48519ea101c67d858b0b1247fc65d86070bae346c67383ad1c0212c4240889f03a21b4435541d18b0a161c37f87050ae6074466746078bf2175c68d8ce7075a12ac26c8cd519f61b4470084810ffa21f444f8d11077112062fc82310bae21c4240861919824d0c66e44cd8bee346c67383ad0b1212ac273860b126a21f43bd8835146621c2242c5b126c63352240c2330bae4d720edc73d0e6a076c240871f0902076c24284cd1dd63b5c3848e46899b1334381870723951336769870505f238ca242c48103b61d1c39a8685080e1d0c17b86dd090a19e47758e1d0da62dc2242c4cd0b0a161c62f848518c913367698ed71c2219e43698c68890b14cc8e1448183b6001c203873d0e6a16242c3858b196234cc69b8d2d0bae34ec38c8703230e347c1d586190852247448f8bf50a2e34a48c98d0b0d2621d44468e6483b7001c0ed91db196111fe2998c60871f045c34c87da83b70be439e87350e3a1d1c39a81018d16192a003c0071c3e076c0808007080e1cf439a87431a761b6c368838f1a5a1c64220870318010e3e69d86d12686342430d82331a66175c1d9838f095611fc2698d29075a1a446be447f895616242c38d1709be0e9c46291930ffa1edc685438fa68634242eb93271a2e00e42408269898a0efa0edc1010012001c9a1840703b6350c1348d6f071e35548778d6923be36042eb86d10d22273c2cd854e871f12146c04269a686350c30d80950bae09a46aa8039017710fc05d41db880e04042eb80072686161c2c581db071e346c266847f1b8e24ec72c82330c360eb443987cf10160a842098411003616fc8cd8e4b09ce17ec1308d9688ff101c003810103b60e3c2668d1b268611fc30384af1ba1181e9a186071bb918de318860a8c0f175c01c843f077a200c44a93430b0a161c36886ab0e0a1bfc6df81d10ae911fe20381010bae00e421f800703b60e3c1de8801111a201c3cd87fd0f960e9c266852f0e6a15ec3a185870466025430d847f238e02dc89f93290c7221c436d838706a62e740c9836d041219cc33a85f5037216be3d888be899b346c2d684cd0b5e1a4434c82f11bf516be2eb8039087e4d0c6e88095017744fc37f80ba899b346c8e88e588903186c04a843f0072283a1c7c1db080e4d0c24084cd1b8e) (ReplayFast.packedGroup 6 0xa4262fc5e5077d313e28e84168b9b173c2e6816900520f842794c398d8a4b425cec0a1013a44525ccc59325a6113a5c7c2210b2d2d4610d92e8968b189c20c4a85850e3c0a228c0d90cb6114212bc5f904ad05768ec826302ba4852536c58b01c2080a51dc6c726b528e642c8838946b43e451c90f909f6313a332c6650ba528ce050829c941f1ccc39d8718940f1d8c36d434f8ede0d3a4dfc22b0209251e0ca893b841a06ea49ac20b24fd24be20f891f88922f4a3cbc797094512d601d84b4923b3a8c9a18ddc91871a4c16a48619c3e3b4c21c8eaa8f2b16242c385490a6e2f92299c5850b12161c5328a7f0a662a02372c835091516ce2739320885b09fc6b440bb80120f2c1f480bb1b3e002439a8743085a32ec3ca8dad0db61b942d987eda55e369a3cac0bb1b3e1e54004442d8176367c004842d0f2a36b23edc16f137d10b6003812d016202ec6cf80090e6a1d0c2168db717321b6c37285b2885b001c02980bb1b3e10b400487350e861b6c3728be10b67134c3ed8b50817700241d481492686361411989c11976001c02987ed1c3e36dc2eb861b01764c9c2698dbb1b52044427386910b66122a05dd3431b0a387c6db861b138232ec04a8007006a02ec6cb47ed938232ec003812d1b5a16140f781f7138232ec0eb81b31b4a163c21b8a688fb7139c6d447958b0a162c6ba8da48e3f043c349911b19711b963688dba8b3f1184569405380a6130e26384c91ce1014e25580530b7217bc8e786e50012014c25585b9239e130c2f58da7264e12cc2cf40538956014c02392011de24c9c2648ea319f63b94775459f8bba339c74a8ea71dba3b12029c4ab001216242c380531de2167c9a984a28b3f167c64d84bd1955167e0968eed0b3e1b962598d688b3f1774142816f26e61e243de91528987130c2598eba80a712ac02943ad83aa1c6c2b940098012176466240098fb60ebc662871f075a12ac37287b903a2167c00485ab005e05bc3ca47db8b860eb425580090b561b943dc81d10b3e05bc55b43ad8dca1ee470483ad00120fba1d6ccc50fb61e3437287b903a212f43ed878d001216ac14583ac8fb716242c387ec875b0eb436883b10e3e162c2c491ff0e6a1d0c36d81490c1e162c6058587187224bc00485ab029221f44428871100a0ff44618d9f264e170a3dcc5890b1629b2372c0090b5600c42ee9153198a00242d582850bba05243de887f2209170e2c4858b0dc9167e088810f0b861e3434e859e8b8716242c3810b022212a43c641cd82921a12004c0090b8616242c58cc50bb21c7c0e691ff07ce365c36884c50f7204b40e887db1a7d1ee666284c50e3e45cc0ed471f8b12161c34886930f1a464c2cf41cd839a35641178d9b00ce33142ec80090b8a170c2e085bf02921c7c48e800703b621840218cc90cea1e3473a83ad10e218746e480a10052042c08e87b90b3d24760e68d59198a00ec2ec827f197a090a38fc87d04fe17640a49104839b00242da80450199002689381cd0b3e4c7c38f878d0b5200246ac81d1198a1b4c48e91b11c95247634885db007a12ec9074009839a167c38f85a905061774117931f0f1a0eb48938149123e37240048861138239d430e8cc50d2221c49b04009839a167c38f85a90506177498f878d001200dc48e491f839a167c38f85a90506177498f878d224e366c0338239123e001c0ed8861008604740508029075e392c01f82430f86201449a84af078124d69a18e75083639e248fc1cd0b3e4c7c3c6871f0b5200ec14185dd123b090c3e187a711bb04447634855897a1ab20e6d1271b36019c0fe874305a6073418f82628f734d0c73a83ab014213963ea823510e20b5c3098dbc839b449c6cd91dd24ae073466285d91b361a4c27287d5113e4d023c1c5dd04fe33f434241cd82921d1c100800703a221846ac85dd222a39e40e693430d0a3a2473a8881111a331a38fd127128d167e2c4858b0f71139618283131bce043c16a41d9807a0efc3fe87d5021e0b549848ab6829317dc2fc8783198a052449d891d1286074438f4149829217dc2fc8cc50da21d0c39a86db0f0613942cf81d103b61c7c0ec814d02fe2b8414285aa83b328a426c81d88b3f05242fb85f9198a1b443a187350db61e0c27285f3025a167c42a81d909a628a20ecc587146a161451c8a0703b2485a42ac1fd03de061419f83e723ba366a2cfc1490bee17e466286d10f06167c2d386ad114e1e9c3c6811111ba04d438f80350bde462443041498e861cd436d878309ca17dc2fc85f310aa24d40a4812d02de247c26f85ab07ce251e6cd8067196505262fc85f7126a1e343a187350db61e0c42a8cc50da2139439e8587000e07440ed88610e3e0bd40a78943127613644e08a070e3a2e3c28b8149150a154463049438da2167c2d387da926b17dc2fc8cc50da21e0c2cf85a70b12161c1da9193123e07440ed871f21de1f6c49d491f8bee17e466286d10f06167c2d386ad113e1f542f9816f0b56247449d83e71b36379c8ee810f1c792476368859f0b4e45ca46ec03b026921d60e785708f0717dc2fc8cc50bee17e425884c109921e345038d1b03b513962fb85f910ea1e3427284b1198913962fc85f710ea1e342d484e503a21c7c14181db000e21842cf85a70b0a161c44d893b13822e3c6628783113e22a441a87c50486)) (q (ReplayFast.packedGroup 6 0x194a45dc5b70b6a1d2469e80ff14da037c33742538e761ccc38d82531176230c5b787051fed230e12980bd8cfa3f9a05cc0bd000602e245dc2531fa521ee8f1913090ef2a9c0dd82c5234a2cc23d5c43116791c06319865286b30d644b682c512a91ad64a2867b8a1225da329cb21058a2a5a1acc2c705922a52129c73b0e661c6c17b85ef0b6e1cec399825310ee0d646d982c516de11741b78dbf14a90d66859909f1f1a00f42688359154634bc15b90a7161619b48bf8f4b087e2cf21acc2c5154e18cc54b42538e761ccc1d181e704a636cc6d38d8c84a71ccc1d1822903d6079c11285b70e761d1c8598253154627cc4bc807505723c34585824905d20cf469f8d8506c648fc156425385ee3e342f7909f0e660e8c11481e7040a481c8d785d50ca219f433d81bb0c661c0c38091310ffa200c44a83590c6241146cd901704621f542f7909f05ee3e3426883a71c6e38d42db85d50e760ba419e906106c61a4c0878653053221c435688c305ae218c33682530b2622ea1acc2f71f1a38dc71a82e901de41820ddcaa7058e25f2077c10f0d26186c119867b0cfa134401e83a70c661c0c38091310ffa201c3ea865310e21ea446182d710c61eac35a886d026a0d642c9887b02ae06ec0f280ef12ed21de5968b310c662c8200ec1a521620074399839f21260e543a087330dba425c59746d381be0ab200ec1a5216200747fa438593e60d2c14fc50916d9076643488990d01007639d87330e3643b400e8b6f08ba0ba41b181e7033a0e8c52a836f1659007617b8f971b6644042db873b0e660b1415d82c7003a0ba483581d9074636246c641d9960225b433680df16460ab40ec8f65164218fc21390d283b3043c3498a3306a6437c16b8461053e1f6200ecdb30e66366c6d59059003a363458c835520d506960ec838503491b2615e8b0a870b19e4399839f165a1cec32887410e361b745b78b6d070a0e5422e870506de29549758aa31b3609cc80843858cf22a8c3aa83850cf20a2414582c31bfe41d478089790d921c04045887713e61fc410888bc834b1ccc0ec839f0e8206947ea8fcd072a1b8c36c8b2e834b1d0439986dd0e761c6c1cf86d31b9206946da9097154936d61398289201d06963a087330dba1b4c39d871b0b76366c1b281a5034236d4144828b1e0a01149474dc988ba372430482c5165d372654a8aa706d62a4a369d0b520e61b4c1448aa49b77037c10e81069b2f10c421c8f1c9b273f6c21f8f1e996702840634b938cfe3fa20ecc1d9172619e45518273051616dc659873b0e8e1ccc38d8b6f08ba1c147d88efd1b26365a659c7330e823f5c36d86d116d92e4e0ec8b930cfe32ca5c9cfe903b31cec39985ef0e3636ec33f81d9154609cc1458b3d08622e4c5b7845d0e0a36ac8124b938b6e16d42188439083e3c248098f471b9242620eccdbb0cfe076455182730e761ccc38d85ef0b6e2cf422e8dab2046106c5c941d98cfe0bdc2f785d5214242d47c7803d09a207641df90190ffe17e4139936a9b771cec399871b1b7619e46e78db316de117413987051b5640ca6e7cdbb0cf22a8c139828b202a2cf42f7909b084a10fc2db85b51e163d248518dc9a4ae19b48bf4dbf833a369a0ecc5ef21420bdc7c7803d0baa42d426883bf100622543fe87d51c7e38ec328824d1b5600748318693021e07626ddc73b0e661c6c8568db304e636ec22e8dab20612e4e1748b93205536ee39d87330e3642b46d9827305ee17bc3048dbb20823e041749003204636f601e84d10d2646426ddc73b0e661c6c6d982c50c121d046d58d8d1b6f1b6c5974db38e761ccc5538db31526369c6dacaa71b662a4c0f3819d074636926d9c36b06da2a549038a3e9b5b169499646cd8bf2183443e88850f8e201488883bc83b3464416b82d50d5e1b3435981d90dd61f8a659cfd50e761ccc551827305163ebc38d8cb29b5716dc1748d969b53375c1de4d9b8b6e16d46cd4da785d20d8a659c5b70b6a1ccc77d806724ae32cc1548d971f863efc22e8d8d06aa0b1458c4da5954e28fc1b78a949b3f0b0c596445d96de2c7422e836b240e2cb25c9c73b17260d841b1829b034e19b45a24d9b8552098400d829a9b2f1cec1b08363055202a414d4d93862634fa6c8c2a9053136361d1920708ba0b1c114895112d60db44be4d8983ce0d8a22eca5508ba2dba6c2c181011900762dc85b5062632cc00e82e49afb01b48a54d778bb64aca4fcc69913f135d620f8d7685c708f417145cd8d7e17326a0c5d9272d153e2ef854e9137176c44d4ce3806e3502016c02d19c533c62eb8cf09a5f10946974d5b8bae373a073c20d01cd356619f92fc9a7f4c3c8954d33997a2322694c4c518bd30ee2f08c3a946b2ac451a49478a6e251a689c0370485342e01d82429a1300e49a64d058bb6486267dc039256133be2eb9392998f175c663451b844a4bca0cbc1970a35333e2f48cce89c31534270435b86da0d6a673c20d24f916663b38598918b0e9c46248b1846622c2455c22f1155214e3b0885299b3161c87e40bb817636ca667c03f0779332682982a3205d33060f381f302091e7e23180d3042a22f43cf80f8997b0ae446f4cbb91e6324615b88de990b176c45944bd809a48ea25ac4bd096931a6781827b05123be2632cf0705123c4a630cac308ce2b2204ac0950c36) (ReplayFast.packedGroup 6 0x99c328834906960cf412a8dd112d21d5c1c486b30a124c244bb87df235e21e41b8837d12d61bac0dd4e0d86b21ccc700c37b240d367e631866d06b21ccc700839f23de45ec10f836718c60a841ac837106fa2a8c4be89551b3e2a8454981bb0a96339c0c986eb10c6491c8d387e7233e49e2700ce011c1a0d641a4834b067a0dc41be8aa318c619b4328897d12aa2a640dd8a93138e2a9454882090b06034c3a883871b7f064c3758dbe9c1b38041bd83589c030d6439991af074608947004e07879613ca700c34b1be72a844e38dd98a122a92155c73b0e8e1ccc3a0866f055506f62a58ce7230606f26cfc95508d22a624bec97d147d318e3ee8aa312f20ae4585435986b22a8c6cf8978947b318c51e84ff18a52ad655f832b1569373e144826f1f5937264b1895d1b6b11944b04db3a1ee422c33c90888feb2b543fa8af09b5701bc1314c418b6e16d48d68dab02092f1e4ed8af70a022ba25dac9db15be141457849b3810e022c06f85bb0e921d1c07e81a506a21f64101831502ce028436948c3892a00a206ac0d5147a31042828c62917f2ea45e3845f17691fd622f8aca80e301c413047b39de609cc77c466f80de1fd21cdc0c7065f038c6ec42538eb60844197420f933226cc22f898c81ab035451b8503144d03562848507187901d633c90c0803b007433f867d1f2d00767ca86791f25005600e80d504a6083c3998aa3002a369c4bc832d1b9e2db200acaa3002a1ccc59682c312f20cb45b6808b117d00563998aa3002a2cb48bd8da7044a25e44f9807518d1005655185b50e660b0c4bc832d16da372477a82711f3e36cc4f98223117600540af915e841f007406a82530f66083c461839b0b6e16d46da866f01c204141bd85f1097a0f9c22b4db5803a094c3d9820f003e230a107c8c3069225e455182b9161619b45a480d30b0636d45b688c30ca227cc1078ddd86e20df41bd833d163a2dbc52a8b15070e064c375874f1b7f1acc0ab91a89b6b0d2c461caa3165a0b0c4bc81a501162db439988bf93e648cc06b47b384a6035400e8db515460e6c1b8837d06f60d2c19e8349163a2dbc52a8b6d162a27cc1c3874f0dd6081c0c986b302ae1ecc46189788f67194403a82b918fe2c2c45f866d0f66034c5a44db584a62cb400e825315460adc58582c312f2037c06a85bb0b6a1d243a385f1034a2db46d989f3067e088c45d804d002a1f646ee82029b6714241248b669b2327c469fc4fd13d934f64bb82c715412e4e284850116b52a3e4fa8b6909fe2d7a0aec2c712e500563a4873b0e8e1ccc0ae801504c51f763ee82bb058e259a47ec9df0576271a461c5b70b6a36d200ac0150fb11fd618a82628fbb25541608a8e8fb3027c0e180ca8897277c2848b0886630afc581432fa6121f741cc432d8e661d0436f42d586520cb454a425381aa02f2124c22b0b6e16d41258db281df14249198b2a817b03bc05e8ff481df19e45c940d5803a03bc06a87330e820bcc36e91ef22f636fc5b640d581de1fd4129801d01aa2cb206bc50916cd03562f783670e661d0417982f905da2a8c36e82b716da2c2c3ad8dc90cda425483d8f8920be2d242688b5501aa0e64429820b16ce459452a40d5807a134469788fd120219443fb87ab104a1ebc087869309a200f4226844b00ba035406b87810f421ff444f87d9026e23144ff893505ad03be3fa8253003a34f4124873322f608940f482051b4e47bc3a086dd0bde0d9c17c82ed06e20df46e8831f037603bc1978255928a0b1c4e340ef8c6618c42db85d50ca2425483d8f8920be03bc35083a7007a44c411a810f1b220a743fe900d011e1f54438877904aa0b52197c33106722a42077ce13212a385c83d8f8920be03bc82142499a7a094c3fa801d06b21d0439986dd0cfa17bc12482f905da363469f88c31bce37fc9338b11065e0cac54a48c3a0f6230c7a04d3f98ca1d0439986dd1b1a16ec39d87471be637fc11192671622380469f9089205e0c1c8334e018e921cec3a387330306479c0ae8ddc9bff271c16289e49be742246f3c33706722a52588cb11058a2a426eec1f902b6376605082ac9ba34b3c4bd4c6598ca0afc1628a8e98cb2a5415d8b008feb094c00e86791a7a1d0439986dd16da2a8c1458dcf12f21fd44f9808b0da231923fac7410e661b745b68aa30512373c4bc8da7165a1d6c139836704220e643fa87df26122c5417691350a022d726e7c73305862cb48f7917b1b7f2d9c112850913e5094e00e87330e82094c17986dd212636fc5b68aa31b930cd419c8b2d237227ca6dfc2f30e821ccc36e90ed2202175484987331b7e369c17c82ed1f2e41ac01e84d1236a4ccc54a4dbf8e661d041ac917b03d2089484982f905da3e5c835831f007a13448da8a91154a0cc44e3425384a634f43a087330dba425c5b648bb917607e407f4db5a30236ce0838dab81c219ba6cdd16d10a5094e39987411a7a1b741298d9b1b4f08a48bd4d9ba12e363659782c515493626164897a84a71d0439986dd04a62a941ac91ef22f62a841128509138d34f6179801c946728cc16082bf12d928ce58082c912cd094e163860912f5069639987410db500760d2801d04a61ccc1cf873b0e821c6c36e8a33165a2dbc5b68d3d072a1c1484a4d3da0e20cd45514a338e660e7c380887692fb0b1c4a848c3887e))) (q (q (ReplayFast.packedGroup 6 0xd640458dff058a1b24380c50915411b2612d835881df0d6422187330e82022c6ff80ef0d2b1b6c6c640ef8e6603ba340c56b0c9519662b385948c9f059425346318a12276a2fac2d91bb516be2f6854b8a960a2c13f8ef68a973f9c13e8f0e88bb1d849208852889f28cc4bc86c91659070e0e18c65165a0adc5854443802a0e3e2f583f2870b13fc6174379807e0f0200ac5bd00290c86282850916ad0c3e0709210861b059c18f812504050b56664867d207a0a8c82c424982d60c8207cc61b01f218e20ddc03f26cd03e644488930f961f1488782428103193c07c401583760204124801485571ccc1a58da6849308a4620421f97262a3a00ac081037600545968aa3167a0adc585866d01be2d2408181050116081410e822b13e629545b385490ec2117c2c9886f0ff248bc1b3836f061a2dba104c20b03bb0dbc45e4015810206ec00a865118ca194c33680df03ba09fc16282090116279459184610b6e0414102821d0456293459585490eba164c2828869164a22641e1868122ee231c31984110ac22cc2104cc6501be03fc1248223165627940d2821e83bb06ec63280df010207744df8aa083bb077410483250e661d044e38de70dbe36320eec65303ba37fc104c223011622ea0eecc6501be041454a821918ca19b454c84610ebe07a410e8a3f0a92164c431886f0fce1fe44298367147e1ccc0ee830d041107763a0832505aa2c4418f830d05a60b64553835b1525070e6328aa2833b00dc0ce936c837b00dc05c819da64a090a073c509155d020607391950e66039c0dd8da701022d9c1a4838483330a7c4f9408181ce06ec97c80810576039c00a827f037619441c7801f14922c3c5848b030ea218cc96c846b03b106461a78a5681cf06ec12d82ab002a020413d81bb01ce2cb45b382b704321d84585866d1692117459682b7161619b45a4826704f62dbc221836710a61fdc435844f01be16ec2da87490e8e087405f80c10386074c1018199167a36ac2a3900a81cf099c13f827b01620b146328b2b0cda1d745918465033a0d9c073854b01be16ec2da87490e8e087405f80c103860de410181990be9039e1b38c650cda2c8c232875d016216ec2ea865116620774526820d19ce06f4431886510d200ec41087ad1132451c4a380e70d021eec0f081910c6618c440492ba833b0b14632866d164611943ae826704fe09ec2dd8651061a2cc40ee819d14990aae0dd825b002a020413d81bb061e0aac5968b67056e08643b08b0b0cda2d2422ec30d06ce0e643fb886b0b5e1172155c0b1058a3194595866d0eba2c8c232830d06ce0aac2a5ca4d041a194c2a4859310ca1eb449d819306ee2c62187c0150102099c13d81bb061e2cb45b38b6f056e08643b08b0b0cda2d24221836707321fdc43582ab089f29542278ce6855716d41554443856e2c2c3368b490ec208645b785bb088629541b7854b07321fdc435845d8b26113e22f8b3c88870adc585866d1692037c3b0821916de1d1c399821d017e03040cc8b3d162a117c2a3859310ce21bc3ef87f902b2214c5ae845d02d24bb2187c26704fe09ec2dd82c516562cc40ee8a4d0ca231943368b2308ca1d740cecce710d222640ce41dd98ca19b459184650eba037c3288741043a02fc06081990ca62c4431985470d02225c44e87df10d620940ac8593164e07740b4844e810306ec00a8aa30e6602046d3825b18ca19b454c8a950ebe02c455082190886196451f85af061e21943d6893515260ddc186465998ca037c2dd85b50e921d1c10e80bf0182066418681c306f2080c2facdab24e1110e550823f154e31943368a9908ca2a5410c875f0162194c31985470b26219440e8445076e17c2040c1bb01020e3c22145af8e761ccc2978718888702c451f873304520e8c1b38aa30ca24be41a5833d06e22a9c5528a9115261d44359838903261bac22191951541110e2be85af01cd0e3e399822906f60e8a040caa318ca19b454c8a950ebe0c940dd85b501020d9c1558a3f04160e643fb886b061e2a8463281bb13660922187c4650b26339c2978a0f154d0aae06f821d017e070c1ba82ab24e102060408aa10376096e1159260833b1c0434041998e921d1c0b392ed040649c40cc825b005102063998aa3061a21dc632866d153206ec06f8a950ebe0c942dd873b0e8e08642328209043a02fc06080810ca609342a392710b264bb40ce886702ce05a41b187df16222a74169830e861b1cec399871a841328fc54a88771b4a366c6734081954631940dd80df002a16ec3a48747043a02fc06086530412051c0ad8203010246f2104c0b11bfe082410fc5091b190826632866d1532119454a82190ebe0c9447085d50e761ccc32883410e362c4443b81570c66151c2c9886710ca21a443787df103a22643fc8311061a110c34088bd0bea1a541fc836b071d06ee00a81bb18c619b41ac822f0e6625e45a48209073e47bc8bd8b67043e119c52a836712f224041b8837d163a2dbc32c8ce6841306ec4bc8c630cda2d24069858306b219447068a5504121d5a227ce07089d1d5e1a4834b13e62db46ee8509235e2d9a0ddcd9f18c619b415083590e660b1c4b88e0d12fa1d5c1cf91ef22f625dc102846506ce0dc41be896b0376064c375854b19ce495443188650fce1eb493c919f01cd1d5e16389710b06) (ReplayFast.packedGroup 6 0x21e4592402581a24be41f689f513e21d642be801511b60aac4f988d913fa03fc4ef873301a208a41d18da7064a19444fb82e113c2096c01282e70d3e271c4f1815913d90fb606883ed09ea4be45b844f587da0b8458b8b690afa005448382ab16da24144fe80ff161a1ccc06882290746369c19286510ea614145ab802505ce1a7c5528b1f02b22d7a1f6c0d1055603fc00a850916ce0b8497c8b130cc22d1c2c188fb11f227f4584873304520e8c6d383250ca22dac3a7825b004a0b9c34f8967163605645ad432183f2041a170c733141e0342077c1f90209034607f80d102aa03bc0c7c89d128905564358b2e81df142435b40d181fe03bc07f83ed0e66380412d850901a100963998371004a079c1d140258cba1cec1b18365047a0b8414d802513f903463ac857d055603fc00a89f3128a277c46c88db1376198410b80d113fa27a42338d3f0926055443185930a92279a0aac38b0ca21d04410926b031e0f2c3c2815509e9096e12d89f506422da212dc6dd04b62d4a155c0ff18ca03fc3ee82ab0e66369c1a488fc855703fc33881c313de0aac3ee4b0587b213b24f7c9ef0e6648cc3ee49ef81fe27bc07f85091609191e30f8646961f08e411e831c96170d6c1b6819325a92c1655082bb1611292615f8a489603187c3244a0f867a369a4f7cb0d05762a923eec0ff0fb919961ec8a9e889b19a433241e18a0a2d520c7c73b0ca207840c78195089a27bc1fa849b0a591a7e39d874109261a7a481d297073123d60a681888297052c06548e3876a0ec427645cd83d2492212dc6dd064227aa12ac33f24cd03fe399825b246e198c12a835904b6088c55c80df002a1ccc3a088e312062d9c8e4808b01fe17345ae84fd069a2db2471c66304aa0d6412d82231572037c00a87330e82022c07f88e3058a23d459591c90b9a2c9c1a68a0e91c7096c399874115420d34331825506b2037c12d8223011603fc00a88e30b9a2a74507c4fd1b190d1e0af834722bd17363a48741238244348ad849f013e01242e6425b8cc609541ac825b0cc61ccc3a08a0f13e62d9c28486db16d92bae27f8b5c941f095439987411bfe283c1628b2b0a1236da507caa11bb21b1c5074255803e095255cc23b04721b4a542c2d30d3d1b76283850313e1095645e91950e661d0436e866304aa2a12471c8df11c6472212ac66304aa14244a34a9f892613b212ac25513e52a1669e8b66928f37445b64899950a31a243cc2b7160d21de4a38aa090d725ec15e8b0c8d6f22644bb4389844e167200ac877002a198c54f838910d61adc43c4877802a0e2435b8a9f002a198c43b4a9f871222f6399867a8d6f1a1c045838e8c9f022c08143ed8d6e2a8215cc2b912dd0e261c483ed002a22f44fb45af89e6193c27643898712005495387330e821b6c1f680150cc21a1c3218b410b5e2dac22f8b4c8b5f16bc57a850915f522e645c81b89523117c5cc496787162b4c57985830e9e21bc19e837114862acc4b38ab89397142456643ed802a0e2495383ec8b5f1a1c2f686630b6a24ec92b85ae92d72a9459782b71619251e58482b71655240613f82671dfd0fb600a86870bd617b448086610cc616d44e583ed128e24ec507496986de294a49dc93b12d5240600a8389254e24020acc24f0dd60562480c0150cc62404519850915420adc5844947928e0adc4b48b02928f251c54b4a33938e0adc4ef49cb802a0e24343890101da272c39987410db62da24e5c0150cc21ccc3a089cb1466117c36d8b4a946716d400a86630bd60fb42f686710baa28cc7f3902f04ce283a519c93b05a218443e88880941f1ccc3a086db1549272e3998741220d240648086870029240648089e513671424595496b9fce099c81749479542117c54c4901802a0e2494683670c5e1984480894713d227c42a3845f10de0dc44dd89e3041a4a824a3c0150bda17ac1c4928d0e66369c2da866307da240433085b70ca2251a4b4cb0508be2c224a3c86f06e20cf414c894712d214245a349698e9e160c22f8b0914a62c6c589838b12cf03641038dbe928f112c6648701127709fc1398fa692032cec470c50913cd231e145827104fa3eb245ec6430d0d1e7e059836f0f3d22ee2b2819e913b277c15e89e491332cac15e8b08912f08b42ce4389802a198c1c4889390d621dc43cc96d056e259a43bc95510d74e0c16182b91601207616c91348f5b05ac1914389802a1a1c00a86610cc619c42ea85b50bda17ac1f6881d10de03bc43583890a121eb2435c95515322a5c231886a90df0dec942486b952e25540648a3f01663d3c7958f1f1ebe17e49af889090d316342368c6087db495c03883ec8f5b465435bc97705722c221c4c9450572277a077caa512f60ae458640158e6603bc33d8014861f022c1874015871200544f9438981de1ccc1c4867b869246e21c4c01501de0e2400f88fc8713095400ac0150c9603bc33d91af0712005233dc67b16ce19ec077881d053d19ee077881d0d6e1eb46e8867b1541207639987410dbb0d2c36e47ad8d6e14246e847618a6e2a7a33dc2c70cf51d7e27f8aea8d6f00540778443a5f2192a1c4c717139505661c486b70fc60562077c44301de0d643af808b13e51d7e1ac873324661ccc3a086db01de1c623abc50915e11c6614f8b668d2b079c29440ef8e661d0434a80ef0886)) (q (ReplayFast.packedGroup 6 0x377649880289b0720b44404c85800639bc02880ca8007000c6bf8c851952360c07b8d3c9b0710cc217841b19f23b546c18ea09a7b160c2be8d3c990b000c6bf85830afa321467c843301ea34f66678d2908e932160018d7f0bd2160c2be8c85199e00143ff882b08ea0b1c0dd4c85885e106c76a8ea1039e48f234cc479009f20b43df40058b0615f469e40038b0615fc2c0857d046e013c6f38cf91bba3b8c2ed8c85195219fc239882910561dec40488350ffe0ef400180052216100c7458ea1076201a40518029023e04747648df90d32123a6f3c0390866160c2be80f508ea20ac3ff92c11dc532162c1857d01ee379c67c84331909379e07b85830afa3774642c47510561ffc6428ee29bbb013c217841b1daa320c750475d804a0acc970445d8eba164a10cc21908b937661c886bd0e95374633181389a0f02b46834dbfa2ba165a6dbc2270b2d36960f5845a9b3f1b0c2794d9b876a12548fe4d91a606137a6c6c5e72639006e00d80e304c6447a69fcd250c7e038c88a42cd848e09fc3df87d1059934f666784731a5320b44004d138d761b6a673c6bb18d30f648c68c6783f2116a630c7710d1531061ec83f0987f1dbc6d34c3187b24b92610c66117fb1d94345407f8d7613ca03ec07f000201f2436c5e510da1a4c9284aa981be26fa4abc76d0b2905160a28aad12c60af455f419b8c021d2a0a2c14505920afc4ab414595520b044ac413b828a04ec1c991fd0406066c90d4bc9a5f600a48fe806705652f06133827b20192ece11c82b4975716d49c04ba78e5e1ce436d4ae3844e2b6e3b6868c82731dac34541338272001409949ef8b3e11844ae8b9315ad231e1448273200d225e4638ae30a6a2b6a154c9ef112d09861548260918f15144634ba589a21f5a25ac5e709692e862ef8e50951717a45454a61839e298254fc6bf153d2e660198d28972b178c6894b938eda48ca45dc6f311750926362824880e31814038462b83da18aa165c11105952e0601e8d2e951f1c5c181421f951e087c6c84b5f97022ff25a7d26f24452c5e8bb8b5f086210e420f8f4c94032c5c5008b4f1755280619a833914012d5e5ab8b93086210e479c4b939e7a10fc83c4b57a11641f42198f428d9319b41d98b570d912e2e31a913b07712e065fb850914212d3e1998a1293db01148e947918f2230fa4f5c9eb16a613fc5a744f789ee14144f64b7988d611844914b6f96662cec2328b3c96bf2d7c210843321752d7e7a9841b1eb52d5e01191c895cf2bcc573850113b10e161c28c3c96a309b444d426180ce0982520c55310b22002513c53f0a9230d23fac5e5007a134490686b08b3f1fd4520846b0b3d275e415888b0c750636115818c870b0e1451384f7145d0e1628283848ebf1d7c4ee84fd13ad1d7e284875e969b13fc57441d98eba07642c94b41946a2754570850915b92cc654a89c7066e2a92593c73b0e660bcc38d4a419592119456149f988c2308a480c35513f1231e2988a408f67231c48087b2962f2744566833715752c4608884bb156d2246448926f199d0c4e181831306012a2e2f085db1fe917fe2ee85e30bd24312130c5ff04c12a26019919094c3012426a887694bb00645c54a3d8d221aba408c811080928de01e84d12321236e34e88da9467178c1214a298a6e2f6a470c8e1167d28962f481ba8f2330c427f8a2889eb1e4455884f51449283e507842f083a4262507d0a5083642724f7c9ef06d60dbc52e49ef97420da454548b991721c32132c1a304c9278697392de936b109c84049818a86230a4b9c75506d6065c92792f692d70b7489a496788c63082483c67f0cfa43b247dd37d177a0af45bf48f9a1121b4484640818102164a46dc129094d227694a889c91871d4c5cc48bf918622fc4c048c391860b0415e8bc091872de41648b80917f261415f89a88ccb1d04332844c917b05b44da487984560384082435d86ba1fc223fc47f10f122763ad8398912f29845ca836d179121e65448c6688ff2a246008a8908fd21de08f815290d728f443b886b146d21de2848501189921ae27e8a2e90d317f41f24863a15a19e4855426584ca14b2412c41b03752086070845684cb14ac24c857880df01bc13247dd892a13c23c2c42503751d3e4719312864307a419046dd917e1b745d98461174d1b76232846b174909963a4873b0e8e1ccc13246c98c4e105234fc7490e8e193e04f809d04050566434895d08be256a0a5c14b0c9e022c0ac465d81be070a132d1d904c9194690881f922bd13d627e8a2287db173c25342e183ce4aa2155c3b5075e136a116c3b5118506de010815281df07a407741558a9206da07fc97d14a900960d2802481a320943fb402582aa034401280ff1126052e111864f011648440fc80db16a2052c0c240d181a200943999236831f0d248f740d181fe05544b5815501fe0344281887682b30fcc957868681a303fc0684155917a00960aa82ab13e6009407f822d254e063a0aac0ff02b20aac5b6802505c24a9c0aa42e1804a0aac0ac889716d90ae615c8b0282b3009411682e10d921ccc32c80150cba0562173cb2316420fdc59442e18e6603fc116802524660b82068c0d115350b862838b25160e0af44b9422d804a08b4930402581fe00941708a3313c90b8601280ff12d6009407f850910ed0566326868681a3) (ReplayFast.packedGroup 6 0x1420180030b7a16ec2db85d50af608fc45984b91bba121c0158033007a20dc3bf880b1006268c1dc84310836250c2f68d351d0e31d46528e9d039e015408c49438b7a16ec2db857b18e231fc67f8d571aba01a40e78119814645fc0148119195122ce0018403000a08fc2db85d5116617b46b38d8f1aba250620d85649167000c201852f0b6e17c4218841b1afd17c62ea85658b0215f426286d1077209a6878850a847f17542c1857d196a17b467984310cee11cc41587ff1bf100162018003047e17c464180050836175401f8ddd0b6e1594325867104d2250c06481cf116600fc26889409287175401f8ddd0b7216dc6728cdb189e147401084a7095625061df8943128109a633885d5007e160c2be80ed08f220ac3ff82688acb001420d803f0b0615f42b280ed0cfe09fc23c9355106515962ea803f1bba16e466c8cdb1d26032475e85650ada129a66cc5d5007e37742dc85b719b2339428e8dff195e134439f4cd99b1e45d466c80c8800b19fc0024c83886603d469e44038006342c20148b39a3a363c69344038baa32842018ecd085e132c07b8d38880717540198ddd1d7e16e42c0857d080637fc69884d1077e200c4238c828807160c2bf857d0a3a3a6420d88b30ffa1ffc404882b0802100c23a84731db6025c076867119da03242b2864a9a17000c2ea8d0b098a10c42c1857d1bce0ee26ffc4d523c937e626283b89bcf1ffc4158db78cfa11ca25dc57f0afa12ea685cd0b0baa37e401f8ddd1b6e379a02ac5830b02015403483d31d0d379e6fc8ccf0ffa1dec40387c50b0616044558d311bfe01540348de69bff010c6678803108e16042be84c50a1a05b40464db7885e36da6eec4b91bb937e676d85ed1ae5379e1e98e829a1713146854db78866106c6db4d0b81da175469c8433085e106c6858db71bbb0efc91484869b6f16dc6768ecd1d32363c75f4d7f9da233cc74e8d8f1d85121e2bf85810d22121a69cc5830afa11d469483b89a1700fc6b985ed1db61a1c218867d167933e607e8a6c995301048ba84530146148489c82029473073c0e98d1517423892406c6910afe160440644b78afe160434884b7195228e42434ca98afe15f438184b70aa531366f0918b1b2922d60518028901b12c42434721814200a2244c57f0b0212e43488489116912ee3818552891348a424340038e42000c69c857f0b022034737803d086610bc218841b19f23b547748ea10c46363c7648111097612243bf8803077e176c771480d901a32a40018d39189a3b24256c5810afa05bc259850d095a321641a8840989b1c8462685b70bd63ba421c8435083e33e476a8d8f1d4131364068ca91dc60ebc39080031a7216042be867f190a33e402692210956134c76a816f086a10742868ee91d422114311832722fe028c416849909223132642c7210872108421b8ee91d423b5431184d3189e005c910480d9dc60ebc39080031a72011c685922107ce32147458ec91346134c4068ed5105a10dc21a841d19f23ba475080a30c460c9c8bf8499092219fc626c5830b0215f423c80ed018a2e3c62689311bb9342e7718721000634e42db85eb1dd210e421a841f19f23b547508d8f1d9232161f38e8b0966268c70a84ac9587211c4074857813a028c889472190ae32a4771872110521dec4d18e8b0516160c2c08ac307b22b1a200c5830afe18642004c8382de143242bcee30e4220a43bd88571cde268c1f38e8a9347160c2c0933c8e431c847714857800634e42c1857d0ff61ffc41584730cfe3b8a141c2831a1515560d98554895b15fc2c0811109110506201880910ad000e77180031cde32140a08ea1095a20a4390c5830afa1a5633f8472895b160c2bf8581101220d420084030b5a186400780971dd2123c67c8ec909ae4aba0a0c0031cde01440a0936309b23ba470489a31afe3b8c3de8247190633e20a0cc85000639bc02883af0afe3b540a08ee90e4248842dc85bd1dc619dc34a8bdb23ca12b476446959daa160c2be869517ba2f445fb84ad253610347648a65823e00a234ac5951b6e2e3c2cb872f10ee1a52390c1411dd219f439049cd8b0615fc2c0857d17de2f3c5f2859707b207a42774721800639bc26b8721139a32142bf857d17de2fc43b885948e4305040018e6f09ae3b242558ee9190a15fc2c089a3106e121c3478720934732142c1857d105611cc33b8ee28e433b242558ee91daa15fc2c08489052e042c6fc82ef05ca391439091291345050676a8c85000639bc02883af0afe16042f58623244212ac26b8ec9028233e46c38487052e1a3c6fc823d0ba6379c4e6814f14c9379e2bf858108222f941f186c309d92996255857f1d920a5c6fc8581090e1a3c244810b05de0b947229129036a29926c3c5830afe15f441b8839105621642398d870aa505060018e6f00a217ac91084d70c4632141d7857d01460c9c8bf80cb0282336497886451232377694d8028990b37746428ea09bbb000c737841f083a379a642cdff19f2000c7378051075e16042be80a3190a381c76a84351dd2328c69283d907ba032c0a092f11bb9381e6ff8cf9000639bc0288c829bff000c7378439086e379e77493631da932160018e6f00a20ebc2c0857d014632140e781bf1daa10d477485eb19460c9c3118d250282135c66c852925e2191439c929b09da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16541ed8497258a188c2e941198b0615fc1ec8491179d01f61d98ed100aa000c2c0857d0da2130428588410ef6268c743807d07ce329203ec0030b0215f41d98ed109821b442858843114201544208835090e3b0c002884b0f8a1dec4d18e870232135c69a8cb91bea1e3c0b78ccb1af201f414682e91c3501f607b807c8767015400280030b0215f49128d350da21324285884110961dec41a87c51346100c7438119a44238241f3802b1af24d4465240558006176430980550c260ecc0018cf3023212e42438837108612d208cc5d90232250474e41198bb2250c1fa8ec30bb23b446bf851d0b8e37fc69a803d02311596243883710860f1a1d9c0030bb200142b28433085e106c1d9865f098a17644198119007e00f46ae82f11a3920ce2ec8de90d261b441e386ad0d37210c450465f8c461924419864c876715ec66d8c6d19d2188c324864d0eca1bfc38b870f199a197c1d9869b004a1d2a34dc68f0d36339425c84870d5e20f4453465f8eca31b42bd85810afa197c3a586010d86240422d80a7082e313c2ae856119ca12e461649018b0616042be84110aba30421d9c3b323d6174c65f8023046e08f46278cb51986339401f8900906730848bf4565800617642b24613800a39a43098cd313ae108472686230c9220a632688138eca1a66012868a88f3160c2be867f01ea11e2309c0050d32184c324864d0eca204c8bc85830afe15f48bf88bb1831204e33885830afa03240768479105220cc40487c5243e4b8c6e2809b1c9a48ec020804b191a332c6a9409b8b0615fc04d861d0811184e2c1857f0c26188c3128e4d1b8a026c20488131016268c5198e489473160c2bf85810afa31141ec8c189467160c2be8a3307b22d1a519c5810afa2d6a34cc0050b0615fc34c86130c4618947268dc501361024409882b146608842b58d509467160c2be80c901da11e4338880da53a192a34cc6490c9a1dc42b5923301910a0e2ec84c900760f1c420884b10861dec3e288a113460a0c1218cb91c92380c1368c4c8d2b02fc10e81048bdb19dc2c1857d08e620cc3e28cca8a23160c2be841f080211cc4158812809f1dac689402d8eda344a002c0030baa16dc00285ef009e00b428885eb0cee1a1c6388677009a160c2be86d10b7631fc2f6847308f210d420f80ed1ada357405191751b1e03142b18d670abe12c461e45ed90521dec4d183e71aad16ee2c1857d01ee0a2c23c8d830c21144601685eb0bde17546bc867f04fe1b4425a8611108e220a25ac6d10b0215f41e38511098212c4264816d1da23b0c5308d34878f16042be8d4c805b19fc1e385eb0bde17542c1857d096a11cc41488310ef622144d1802d1af23a1c1f38ca5050a2cda016c5830afa11cc414877b134620cc3cd81a9091e08fc6ab83e7005a31fa25ac4b50872123e2478cb4896b35e42f68cf2878f17ac2f785830afa12d46bc8cb50cee10e42398829105e1dec42389a31aae0f1c2f785810afa0f0c1f38c7f0da21444285816d02de12c467f88771acd12d62f585d50bda12d22bbc5810afa21046a644b599e619dc247c48f18ee00c41428b751465123e1f38cd7090b17dc4d186d10ef61212201c4ab09a6121c761423f8b0615f433b843908e633dc419404f800a000c0278ced047e3b342f585ef1ae63b6c21c87030afe15f491187c310ba13042a9423f8bd617bc6b9823f1db6488c2f78d73006e17ac76d84390baa160c2be87bb0f861efc6ba877b106a20c44468e9908ea03cc65085eb1db617542c1857f0b020f0c1f38e8307a20f4c2d285a7001a18f424786ff0aee3afa11fcedb0872100a027c0050bde35cc2f58edb0b6e000c027823f08073b6c2bf857d0d0e19f45f88bf7061f157c5c7423f835210d420f8ecd1d32363c0e781d31d7e34c471b87050969013e002804d0bde35cc2f58edb0b7a16ec2db80030b0615fc2c0857d0d0e19f402780c501da11e44148833106a1f144558d31047e10d420f8ecd1d3213646c7917f1d7e0c3c348848f0216054a11fc5830afa19f4076847910661f144558d31009e16042018be917a61c0c187816907b23b3453084ee809f160c2c080a3013a3a6420f8be924962f4a002c5b70006160c2be8005047e1a540278e690872107c6698e4d1b1e395c4068837106a20ac44f8a390cfa11e22f6c5830afa19fc12380f50d31013e2f68d531cc6175463a85830afa19fc13f804f08f131d62f68d531cc617542378c7184fe09045bac7bd10fe2cde36886108d2b001434a85ed1aa6175473185830afa19fc13f8473009f013c12049d78b06160459b929916651a5611f80050006160c2be8e690d2a275c4148db6947303b42db8d8f1cae28e406449d78b6e202441a84011c9a363c4068e568d2b001466980051cd2000c2be858301ea11d44148809080239344178847047e16e473185f18b0215f4368850b095613242588d1516ea395a11fc005047e398a201c5830afa19f44eb8472847f001472d8003047e10d473485ed1aa617542c0857d0da213042858847110619fc13f8610847f396c2c185810afa1b44260850b108a20b434a4005800617542018005047e17c44a1c42f0ac922ce41a84868be3175476882698862159211fc5d50bda17c42178d6d007e04662c0857d098a1b4413483be800b100c00185d5000a01562198564800b) (ReplayFast.packedGroup 6 0x8ac4ca81eb0926248427483b508de306c3b889fd057a18ac9168b7c8b3b160c1ec857f232a2ec42ce8c1b058a2b422ddc5650b76165c26983e88b774bc48ca85830afe078c0ef81e903d608ac11384f300fe1cc43a085950cb2116c2978c1f179e2ec460e8a1914e626541b78337113a4b1a2b2c5830afe15940f481eb044e13cc03f874108b615de6028c1d0a0e28622b2cadb0d1a1cc4399876709e6319c02a45278b82149c34687310aca12841ef85ae8acb149c34687330b2e134c2b283df07d115962e085bf0b0615fc2c08c0f09520f6c010841708a9149e2c1857f0b0207a40f591f1181e0f6c334845a80ab160c2bf8055180914462628e6280df15f42bf89390b0630642c08c45076a001451c806f186a199422a845b03f20384053918d135e105c3988bef08de188c3418c5880df15f42bf8583183228e49728b830b02311461c8b8d000a000c2558bef0a22316423789af1042038422d87410c4e13cc20b806f002e4884576824f098a3652288c4ab1472160c2bf857d1832160462286612332115467381f9014e105c62d918d0c52188c354873118ba47cc38d83810ae1115e22a84570e764af225ac5250a4e1cec96141a7834e4582146c5830b020a32247ce990836398a242c99f08de30ba23ccbeb17da1aa45ec40558b0615fc02a44038dee1bec2e943c98cc2444a1e3c0e108b50a366018c150d52305a11fc5e51bb906de4d686a9135503ce00b81b680fb2f5c3548bd480ab30743548c1e8057000c01580550cee1764002807d0a2203cc146823f090a392473984d30792011c1f8428d8cee160c2be843508e620bc42d84c1097508fe2ec84851cfd03ce03e80030056015414683c7047e03ca1e3c4c10aed01f6001802b00aa19dc2c185810afa01f414683c701e610d436884c108e620f4285428d8b0215f472b86d109620a3428543c780fa08fa141c04d0146031211fc005000608fc134c4c909624894693423f80061b4401586770bb20f1c42388431106228408cc60b0b4e1ab2079ceb90962159203ec0030056015433b85d90b0615f4368851100fa11cc417882b1062211c4458885078e182c26085a50bf218d438280f307ce46c408c8c9d0bda35b208cc0030bb200ac33b85830afa01f4239882b11161b4441888850c16169402a8511105e211c2fc86350e0a03cc8d883c7098212ac0028ef10232357411f8cda823315fc2c0851d17ca489420140f3878e132426084ab1c9a396c68a8d951c4a17c428e811f21f60bd44b584a280fb00ac33b851100061b4402a85d9086a10e403e8e4d1cb6334c28e8d8f0b8e17c46ff88471086345444188a109920a0c3058cb91aa6169c6f08d4105d2380a03ec02b087210d433b80030bb201f467484d31c12123a03ec02b086a000c36886770bb20014026922107ce16ec25a40558bb209a2015c0030bb2001402a807d01e604649108e09255e328c0158047196a32bc63b82850da213240b7877d00f600348924119800612ac08c852f09a615dc1e38841106a121c67283e7096a476c3094119800612ac08c800507ce22cc02383af0b0615fc36883c71082210c3bd89011142268c26b8cd71a3232e46f2823d02521a7423c884b09220c9c5e7841d1ce511e6226845508b6028c23ac0e90051046625583af000a000c36883c7108220d4243811909ba33944808051105a20cc23c83dd07b20f6c23a85d30dee45c4292811b015600a223cc84b22fe1494293873903e213c208cc00309560f1c420877b1346210c45086d1075e001426b847919d232bc66b8cb90232330c20e823d0d3a336c31185d307be0f6c4254479875e01341f88479105a126424b849110960f7422688570051212e2c185810afa30544ab8c10905b160c2bf832714721654399876d1b7e307223cc5830afe11d41ec8491124111d62c0857d1262255c49b40f380aa01f4001847501e6382425583c7108a20b423c4475875e0014001804724420f9c2558475109622cc26985778aee24063bd88351346121c73d48b3831a39fa425c0050b0615fc2c0857d0a5e10dc26e884b122e2f3c5f28bef0cca36942cb484b8b0616042be8497092224545f38bcd0b2e11346d24475800a011c91084ab07ce000c91284d70aca10dc4e688331b0e121c73d818d93462b0c1e340f380aa01f400280030b0615f40c69225194612ac26b8565086e27344198d87090e326407983c708ea20f641688449067188431185248acb159475c428d990a121a0c6c05500fa0fc4001828d031a12ac25a83c70c2712ac420884b106a1f14243861309a6332c6b646139996359a25ac4ab193a0f1c2698841116632620c6c05500fa0fc414680b1000a000c91084b50c2606340798c7b18fe0f1c45587c5109506362c0857d10660f64616818d133d20ce2c1857d180e26445c9865f8da2302a309c421002e184c079865f1a4a132468e465f876602c42c0857d07b22d6c2bf8581031a46544c289a50b02157c2ae8953135a1cac0f181df0e4a160435489ab15c60dbc4a4812f1171184e2648c7a896b02c400185830b0215f42018be7179a063407a89888807160c2bf857d07b22f445e58bcf076615745eb86a9005a2f521d9c4c91a550a361d780050006160c2c0852f086e04642608bd918822f2a08cc5830afe16042be84dd023224545f38bcd17ca)) (q (ReplayFast.packedGroup 6 0x1c940278bad181a29bc4c88bcb06de11bc9638c090f5e22dc386862f0d0d013e028812f0d1a089c0f480550b2a15742979253246600ac8ca80030b06013c61c807f034e01f40db8c290a0e28820dbc58303c6077c39286a9176e29d450f8b8706de0ca4251404f836e000c002805500a204bc2ca81f10d1a07b40f481e70aba00ac2c1857b0762013c8f8828d080614b424d84e904d10a3649486a91255013e027802a84d327f43a541b780a204bc02a85950aba48cc01580030b06344c0d3807d08de06da0f8c51d04d2124a097c05500a200ac3988151025e1dc48ca858303e22eb460482c5159d07c62c1800300a21db43b3812f0ee206dc8ca81f117720b1456c41f18b06000c028876d0ece04bc03e8771036e11bc8ca86a9176e0b144f741b7984e1aa461241a7933a1aa44cd41518ab64b6c0f48596825f00ac055c7330e6231a2037c5c10b8a0f8c15e402b80a2015400280030b061604037802b0e661db43b88767182a315c6298beb08de18cc4d5822b08b2165c28e93370ab61204761402b80a2465402a80030e56160c0f181df0e4a16042ca923324a61a34297855d0ab6089c0158c03051a2ebc60b899314e22f3450b846f06de04bc60988b90c5e35aa015c05100aa16542ad92330b0200ac4cf8bd908de45e4617402b80a21a340f580550b2a48cc8ca802b000a000c2c080ab092644648898661117d02ae91283b280df014402a80050006160c2c080ab02a21aa403785950d1a15740f58c170346444a037c00302a21aa4055805100aa00142c185810ee21d9c60b8bed00de11640d1c1f10925054602880550b0616040a88c030ab616542cb87710456304c4c9846f17990546055805100aa00142c081510ab616741558595171e165c962877103ce07ac115840b266e45c422d81a3122a49620d1c581034611bc4999258834716044d689a912a618cc2a88ed082a3015402880ab005600142c08bd902a21dc43b38c2f186611bc319899f08b24cdc76d41518b0246545dd81e303be1c942ca923324a61a34297855d133e29dc1138c330166288c1b78337120502ae363805100aa000c2c087330b2a48cc2ae855b08f20a34330848500df1b1c35481b708de3152028c02b0006014428880510156015400285810afa068c1da83b107b20f741ed8931185a100c26d84df00de14bc2b08563025a314454081a7081a054497f41a78b0215f449881df034e444c5cd8741089a2a1458543b580a20fa20d1c05101560154002857b0b0215f41da83d107d6068c4988c2d0932125c226845508b61034291851d03d607fc95684e287a30ed402880ab00aa00ac00285810afa0f641ed8931185a125c2e9840b091e2f9a028c0ab00aa00142c0857d075e103c02883d107b20f744988c2d0932125c1e28029089a1034072911287a30ebc2c0857d034624c46168499092e0f14269844d08ae116c20684748347126c248892d05790146055800500560154207800307a20ebc2c0857d07e2328475f84ad07b20f741ed8d31126230b420184d900a212d4294840d03450f462c1858107ce4b947418ebf090e20dc40583d10bf617cc92b8db0881f000c002802b081d0ece2648d3083e312ac910805109820ecc28e84c90962349a0b4c051244102ae2c1857d000a00ac02a85811822248c49281f109da02ac0b48c070006103e26084c91d9a4894698416989220f140b483df0806328475f8525095a136469840ab89da07c42c1857d124a248c2c08c1100aa00ac002840f180e12441e2816907c20f7c2018ca11d7e12b469892250a5202ac0d1c1a30051103e27681f10b0615f449289230b02304402a802b000a000c1f884b107c20f7c75f849d093614742e9840f0052014426083b289db07c41f94493898a13042588e5b0a3a395a0f8c5830afa0154015800503e22f44731848f086210cc76d937b19d907c62c1857d124a248c2c08c1107ce011c910816989222a7c98084ef0e721b0c0f881690ba6103c29642bd889a115422d840b03f2367c2e9406f83e6114c29640558b0615fc2c0857d00de01546228c19147213bc27681f90e82116a02ac2bd00aa16042bf84931895015615e919500de000c39585830afe077c392852709e2470427681e90b2e2b6c346852f0ee201542b48565176229cc50c8c1d183e306c5e7833706de18cc93983988acb149c0378b0480ab0f6402a452780de1cc434681e909de089c2ca852f24a648cc35d82bd232a0f642c1857f03c6077c3928bb114e626545e78a19183a307c19b836f09474b1c94a8398857b01bc001859d0ece1a340f48227057a159427886bb07b2160c2bf8576857b15fc2c08b5880df15fc2c0806f057a149c625859d0ad61d9c61584a314fe48cc91b80190042047c4d28a2b018a2f9409780b3195d149e2c082bd0afe01bc249c493232a2efc2c0857f0ee2311c1628ae4892746542c0857f177e1cac39285952466494c29789a514fe0dbc24987af116e1c34164862f0d0e311a249c57f0b02078c9638be4857b01bc00185bb07b213a424982bd00aa1db436d42bd8afe160c001800500de149c2dd83d9124246545d884e9076a15ec3b386ef24661a344ca81ed179e1d2c2378c1b0cc60af45be459d8ece1962249c583000601bc2dd83d90afe2f3c2c18003000a01bc29385bb07b215fc8ca8bb10b3a) (ReplayFast.packedGroup 6 0x4f40ba817b0daa2564014864f07ba4382205c051157e27b434343ed8e621d0434542fd86ce0bf21abc3e706ae102c83d435787ce1b64368907e854b0d5c14882a523510b2e25982ca8533375414c80a505650fae1f583ed0da21b6484643ed87d6422436a90e087d70f9c33f83eb07da43dc7e5907b08424244448841b0866420c7a086231b1e423c25787d6884312fc3eb43ed8cfe0f9c1f6840b8daa431a1f6c6d507d619fc1f6840b081e3fda208cb9d1791103e13d840d8bd24e1a205c4af097e3fdc87390eb0806106c21990d516ee3d9a201c27b14490fb633e909687d719f44f6909687c725dc8ca896c87bb03d47b343db80e243ec915913523fd0f5e1788f991ece431c85984c7007a06c421983bb236604ca1e8c43314490f3e19e82251ab23c421e4c46712750f1e3308868876b037c159439781c20f22184c6bb09e10836376820c854f057c6d5420b915a04ca078c6c50f59024e1ec83c681232e543df87d10f861e643dd87c70bc600dc07a867d037a02dc16782d101e2002c0488093054e082c1cb85a50c2e0964184830b23510ece02b83b281ef03dc8ff43b384ea4d2a1cfc2a31559004627385f707521b442588691073e004400683d7101e1dec405889510fa21cc31b86aa873f1a442fb85df09ce1b442458837106a21fc44f8d10873b1474253420d841a14dc22e884f0a3103e62f18267054619f407c4095854602521b9c4cb19f50d6e01292748663138c62784de85bb010c53242bd8c32107c31e42b58d820b7419142ab8cc649d2146c773073d0a2e1b983a284d3037c3699115040619ac6d5422f86961b82110c3450d7a1b8a0f2c1e51ed23d542188f6283e3429c21090aa83cb0794219843f21c5079686484392185078e0f18433087e437a0f1d0c5087242fa0e0c73906c506de2e585bd0c99068e0d18f391e7a106c79d41a3834641e42109076834710cc4da419d971e068c0e7858504420c3c34687310e6e021c0e0819c83470c3c5c7856904421a343988087033a238c39b9195254e15ac2c281b7034603bc0e981e5047a0c020d1c64b0346238c27884f300d2078c1018a6d01b603ec06f8413162e079e5908331167906de11092a7171e067434687310b0a1cdc471823703ca46540db41e581f602fc0e291bf2309078e09383ed251507060e080ef09e2078c2e78dfe83c7238c2788203023e02120efc5e10bb6179487641ab80d24a2c2758202834748841f385b90b5d0676953856b0c960884187868d03560f9c0d181e301c2341c399819d222a01c20cec30f034608843468733232a4a9c0ef819c83c72e442df841083bf341c07d82b50385068e5c785690116088456d802b03560f9c3468733232a4a9c22c8b1723fe03ec0d141ab810e088434687370e662e3c2b49195254e16141f48005075e16d42de81ab036f197408241ab81064a2c07d80bf0406059c8ee81a38566070a015c1a300562fac27d8a12805713e401541a394122f642808be0833b21e494f8412825f08ec5d940f7a25243ea078c5e322aa2e5203cc61b0c7901862d685a700c2182c35086a3171501862d688851102201444683b90d4a18d202ec0f100f23b4c75584070cfe1d1c39a868b00c2327c02e8d6f0b1646242da85b7224e19d4740892f1d2d03c602e8d6f00c227b464f40799da63aac203867f0e8e1cd4345820103de33ac08280f519a1018602e8d6f03a200bc0db8073025e101c0a48eab0e8e080439a81ef0b0e162c34581070cfe0a2c07b899911a6235c03c89b10f0e1e3c3bc888707fe356c0ce8e9680bb101c2ee84cd00ba19fc755405f88d62d1a02ec05d1cba0524306887d110e1dec3e282431996000401d8c9f1a5a0f9c8778e811d76139c1eb405d8b1601742c3805f230e3a5a02fceab0bd200fc20d936880bb13340788c9f19d6077c72e83e71d02017474b8e1f1da62e543de887f080e33bc755405d80ba1774203405d99d6025c0788c9f03be39741f38e81075200dc11782430f86001c097878100c2017c02e8ed680bf014c203405d834600dc12187c1112a1f0c3d387bb106a1f2c04b83a9045e31cc2c2857b0b1604bc3c08ce3224a04dc3578d8d00c2017c02e8e33040e06ac3da81e50fd21f84284930914b637c41ad931f23763aec6e9848b06be0f3c5cb41df99d600dc2f482430f8620140f18d0903be3a5a0f1c4c51dad077e462819d9c3e3b4a078cceb006e09f4078819d1d2e025c0f181df016d078e0db81e2833b161c2c5934310c2374c0ce85e31c323b4a0f1c7930f1201e20efc4211d5506de2c4858b00ae01644d041a788362044667412f8222043c09741a38d261a44097cdf1263e3aea03ec691091901be4fe868a80ab010445a405184520e72027c22b0b2d00ae2838a0a800b0fa498c83f08007000c002805500a200ac097868d03d6013c03781a3249501be0278051025e1a340f681eb03d201542ca855b246600ac002857b034e01f4489891100dd069e46788cd00df01bc0d38741089a126c27841a788061d2c88986bf0816174a03ec04f00a204bc34681eb00aa16542ad855d0a5e494c015919508de06dc0ef807d034e310a0efc1a7177906de53d81a787b2466203ec72b03c61c941b792c70f5e22dc386862f224630c447d404f80a2015409785950ab61574297925324664654395858303c6))) (q (q (ReplayFast.packedGroup 6 0x163c23d82c5016e0f8c04792e101be1d720dac11904e607d449d83e7052601f4791803907761ff441a88070f3606d47e981331f7a08ec3ea8297002e010c6ea8f7506a60d7c7e0810f078e3fda14bc11904e607d449d83e7052601f479180390776201c3cd80f500d20ec414b8029011e02da183c2b3223e00543234297823209cc0fa893b07ce0a4c03e8f2300720eec3fe8835100e1e6c0da8fd301ea09bc17e802105ea02dc09980971f7a068c3128c4f09be2cd20dac0f5007201a41d880b7026602e404780971f7a06d40d881a3047618947f88f75189e010c6838fed0052145408e82971f810a6611d80690762010497180a10eba00a406f8ebc823307d403e8118826700e4099411987ce0a4c7d685db1f620ee440188950da21ffc43f893b0cfe04620fac3e70fae0a4a0e5c625053104ce07a936c80fb0f9c149893b00d20ec4219842f0836072c0d1858b08a6188c03e85e9007e09fc13381af077e40e40fd8f2d0ffa363c02080a322ea20d481a85150a420a5c800823d0052048467c8d85040501f649d83e70526106c0d186230396114c88b858b085e10cc03483b1026607d402080a322ea4b8c28a83071f5a3eac2ed82891b1e0bf47d4807d0052455c11e8f9d1f3637f47d0835511e101f6085830f1ed600f41df87fd106a01f47d8430f808205fc88e80fd01190c1e49d83e70526106c0d18623026645d40e58453222e4b8c0518041085e09cc7de8ff105462c1c2b180ca85270a4c7d182731fb90a4e13f82672041072e49d84330836068c9bd813304fe099c79641a3834609fc133902883473f8c1398fa482a317949ba4133927610cc78c82731e45030e1638ba8801f0d5c0078133011602240a881a306b61a1c1d88025112627b40618292834700941ac8c631e2208941b8917b0e620f3c87d82fd05660abc06680e3226d05461f58aa306ae003c099808901160f9c343835b071200944f688930d161d9418781a302a1030e97d8b9d0186056c0a391408347072c18381a2861f3f2c5128307061d068e44d8a25097e0cec0d141cb9136289428191f512c20f642318ad282670fac09981cb07bb035c4f9437b86f647320e5c68713da072a1edc0e101b61052195c3b107be059419543d7898a42521e8c5e50bb642521e3c69305ad0e9633183b1223e0abc0fc806d0c4a0cae278849f0ba50c1e5ce80c68397072c18386870266003c1ab8069011a0e948fb82fd25c60cac7cf8fb3054627242848aaa874b0ec411c807121f6198c90f8b9d07490cae01f85e904861f0c40283c7077d072e1838133001e0d5c1f58069011a072c195830f04fe226c1e3c5070a062762187d08908663d020e5ccc101da1b1c1d8830f047201c487d86632462487c06f87310e5e1d940829317043a02b498281510e16289413f81cb0aea42242c79090867712ac84384af0ade1474842432b9e3610cc7e3430f85fa289478d8fcb1f3e00e42ed85f91b510c1e007835700820114043829285fb06bc7cf82731f950a9641486868527054414986d104fe3d141e8908c852742247a0843301ea25ba0f8ca9716420b0c4b741af84fe2f02099c133035b1dc434c4133801e0d5c1f58133035e141c27c84af098e12fc51783d9143a07c40d68a10851b3f2416e8f6e835b46540208463129a48cc0ce81ac83e3421c8428a611f0d072e5128ccf04fe1ffc844882b08f507060dc8431211209cc80441b9a12609cc80741af87d60d5c0078133008246545aa92f1019248cc0d6c7330386067e5ce80ca832b050c6c841519f961b447e74133826605440ca843311f106567a086d11e8905468ca8bdf25e216745358a1117522ffc10385010eb62fa40ca852f0a8216545f8873102a106562ce8bff232a2ea410487f3114a1fdc3f787af06de067c2ad8bf1032a4b5c4578b810371067e2cb8f3f210e08ac9ab413387ce12ac28384f9098e131451783d91422068c5ab8e191a4a0c3c00b802102a63e2a007c35707d6003c13d840f0266067c28389da833f022c0ba850315e105d68ca8358826704cc00783570806103c363835b0d0e12ac13d8069076205d40d6823900e2198c34587310e5e1dc43b291f507b244d440e912902d634fc46d819f035e01045ce9316835f1b640f88f4a833f09ec1778383033e072c0c38b30835b09241e3868b0e621dc492d8ab082eb1b1c46083890a062af41958ab28267003c13d8357007e17a412187c10fca103c1f586c706ce0e54281850706760c14099828d11820e2455e4133956a4654578400f8db2003a086c7ff100221fc4468dad0c19003e0ba86d5001e0bc47fb400f8daa3e640ba86d505fa1b2c36b823d06ae0f9c01e84c702e20c1c02290e121660f5c00781c10836082c86a81a92475003e76f8ee3098e00f403483b10ff61ff440387cb10121ea40998135035e06b4007810b021a00a402a80a121aa416c30e840505260a4432d82a4860f0c0c17ec2ed1fed070618183e721c2077c8ed83d682eb05d436a906c82eb0d5c0ba86d503823e6417e8305060e43ec1ee42fd821e131c0b88ab70b461d120e0c6d51fee0be48594175880e0fac03483b106ce0e5417e804305f608dc0ba826f07ba181403883db21f6098489a91ff1afa4b240568029262e046c0e043dd8daa40fa0bac2fb046e246c021840700d20ec4205808d1e22) (ReplayFast.packedGroup 6 0x1a41d8805500520284823406180260f9c1e580610bfe03e40dc81bb217e408472f8e63218a3d4407a867d012200dc5ca81bd0f861efc6ba88310fa2223423b82cf05a218ec22880d1041103e61f380610bfe004c03483b10082068c0148131270e08ec34390bf2042431482581b50cfa03e455c922b11aa118c493413184761a1c13382af055a2ae439981eb0d1a04c485f9021218a412c33e80f911aa11b449e41318b9e16f4364813084cf173c11d85ff036a04c41338251199223b2133c4ab095e12fc872839d21d1094621881ba836b08ec34390bf20424314825867d0546242a0d1c0a1014604c485f9021218a412c0d180f8826317fc0da8131104a434a0dad0df0f0a433a098c1a30375018600983e700c2099c14980e704a2028c04f80a10d0e0af409890df217e3324867842516f504c605180a10d0e04c41609021218a0b5482541318d0e022c0da81308583028c05080170956131c25f84c505823dfc7c28f9705ab0a8c0d18b7a8583054c0e790ea857b101c15e867d218a3b6425784c7097e439400e90e9052f44cc53040e780d20ec407382372199094614b829903721a1c0fa82bd01ea09444bf42bda17e131487042999eca19f47af429783721a1c56542938d0e0f9c1498fdd1fce02f43d58ff48527099c34383e700d20ec411b80450052029404e80a7162e2cf416a8b0284cf01841d881df01c6039c11b804523f9039e34383e700d20ec47ee80bd095e131c7f68f7511fe0b72030c0130762018411b804503c603541d88069046e0114014868707ce039c05680a501422c5c0fa8b0304a30b044b741f5820a08a40f340e781aa1a1c00982d503ea022c4e481c3232a08a45558ba301cd07d63438c6283c747f40efc025056506e60f18f6500fb078c03e8f5e836b028419780a315962ab466481a388620c3a098d03d12c603d47b280a1065e0e7c82c40d58d0e004c551407d83c610c47a840618d0e0f9c03483b11fba3f9c05e8ff5151610c41dc8801111a18e48a280610c323ef404380d51fc501861f38fdd1fce10c403483b10c72451430c8fbd1fc608ec02a8f2301ea258a009c3e700d20ec403e8687036a24ec1498a8b037210c433e806103be099c0fa83b91002223414b803d002604c4020808726ae3c8a098c1b9151634bc8a281a31f7a035611d80ad0051004e1f381b505260a5c01e893b00fa06e42188a8b00c2077c13381f50772201c3d486870216004c0b6808b026206a433e82930862263407a8e611e45004e010810b00320f9c0da8293052e00f449d807d037210c4545806103be099c0fa83b90ffe20ac40382310cfa0e9c001868700d20234076847b08ee16342238299070a03540b28309025212740788c371712093c1288b7f0026037c1ff82b3168a068a14cc10b052600f40968a8b0772200c44a87fd0faa201c6b88ab709fe137c23e8129092a12647e08ff700b6311a14bc3e7036a0a4c49d807d037210c4545806103be099c13782fd03ea0ee4400888d0cfa3dd47fb914305ea3f4a0efc061036a3eb41f3829300fa06e449d8431112101860da893b00fa06e41f38293151609cc13f80611f6107061af812a80c319f421884c50da201820dcc1b904e609fc7d741b99fea099c81e41b580fa0f9c0da829703be0704862903d04de06e417b82f305d23e5c87690b120d600f457e41c187ce01f414b81df036a0a640e082bd06764384218867d07721ff440388010faa1ea4446909505ee0ba47cc90b320da00f408781370c7218ec1b685ad05ad0cee137903e857b0bcc81f826f212907061f3807d036a0a5c14c81df00d20af400781c104de40bc218867d0772200c4008895111a1ab48a18693202e0bb480041c1a11243dc0e083b91006200444a888d0d5a450c349907105da417a15ec04505ee0bcc17482bd0cfa10c41dc8801111a1ffc41591431f1a418401e869326ea46440b68509011a03b423d42bda1563e4c8338705007a1a4c04c429983be0a6485f902104de41ec17b82f305d23e4484f90650e0a1a4c357912111460d4c1aa888d20960af42e890b883bf077c2f085df0531077e0ef90c4852f01f41f38273052e175c2ed9022852f01f413983c706ae0a241f381b507760a6414b83a7007a0efc3fe880710021e6c4469041202240cc80d82e908620cec8029145265a34bc798810f1ffa16942d6902d014613921e3c67f0cf240c21ddc6d104e60a241dd9023201e0bdc1748f811b7a400a1ddc27305120eec1e381c108620bdc80a8f7d0e0a1fd21e3c273118e407c80982f705d2107c3828f7b1ffe4074890835306aa17447fd43bb80c2404c38286b10b3618ea030c3b900c2484a1abc273051201f41f382f305f2003c46390091ef20f44808900f21ee07040308a36867703d40d880b8861f107c85c41b5836a13140da830f204247e417b88c6861f09bc139907b05ee13247c841b5836a0a668128273218d06d60da84c7052f40fc144901105ee3e0a0dac26f04e606d203ec3e700fa27b414981f5898a07d414b827f1f610a5e81f81f584e6099c7fb41b5836a13142638f98836b0bdc1eb407d93da01f2099c76b034a1a2a08cc2650ae901f608c81f504e604cc14c8fbd054601f401282af160504ce08c827303ea01f41f3829312763c8c01c80f50776201c3ff879b105604cc7de81b51fe2)) (q (ReplayFast.packedGroup 6 0x27720afcdb30db2425c36a867d21c104ee10d813b030d0116022809f001e1a1c37080a5965e36245b64045813e1a1c0228069011a3c4411282f9030e318c01281f902be43ec159409f808a1a1c034809f011a0d241ac409f814a027c066c0252461027e05280df032a181433781a3020a08ac87d833d013e462c045804507ce01a413082f3019a0d042db81e3058a07964f289b3165d078e660860523361a1c0d591ff1afa4b2405683630dfa105a0d5c3d90c7e2c5c59e41a380d218148cd80df0726011411b83b101fa193c1018029033b049c0d092c901ed027e0ca90fb011602941a0809f23fe043488c819d247a21e204fc195231643ec18280a500d218148cd81e305ee00740d182f3036a0d0433780df01160e4c0228237076244a40d581e52606080c082809f0051079607e822b053206c45218a470a1226e20f1c34105ee037c1c983250d0e0f9c55f8af7013a14045749129035629140dc8af9164e48c40de822b0ead06f69818091020906ae0228237076208740d541b9a25211f4108850703ba2b7c3fb84e325721fbc29786e915dd06d68798862834719fc33c90e30e3e41a20cac0a50263037c0ef40a5808a0294066412b892a137a086c75f15cd03e60468349028902963438c630d0e070c04580690b6a466c2db807100c2008400983e7071a465411482f705e60e8c174834b0e6202940f981f901c203ec09583e5093a106458b80a79592272c4e840a581164c0c0ca8b4102ca13c204ec08b13b5025625784bf1fd6047c7b9408f801e2bda030c01300c2023c2ed80a50cfe03e4218810d0772004c030808f014a03e405384310bb6094433f809d097e02547908fab01221b341518fba812b023c26280a501f2004c03085db013a09440538f27011e131c25780a501f210c400980610bb6094433f809d0d0e0244098861b265a222444587cb0f8e21fc04a86111f523dac36c8a6102fe3e7a098c67f0bb63db47cd8fb90d9a2984150808b18c503e603080a50cfe027404785db002601a41d880f91f5e17e4306887d110a1f1c40280b71e4a02447df82a30d9a444420d842f077e3f947f984af00aa028c7f785cb189d03e603080a5011e176c01f83a1077e131482085f90f05029604e8061011e176c00980a51fd240c401f85f901f2183413b8db3260e176c06883bf008212ac26384bf1f2a43740bf937881f33fa401f85db19f902962ed801307ce19e407c8fa70bf2183443e88850f961f1c40280951f6e024478f8d93014903e633c85db007e090c3e187bd100a21fc1df860d098a17e481940a7886219e42ed810d016d027604e808f014e10c403086790d0e004c56540f5811a2e4c5da40b98c021aec1f240a780c2029c05c86d1206502e60538061013a19e41d88069046e0114014808f0bb61a1c00985f90c1a21f43e587c7012a1b4482b83e7012202e2053c08f00c2027433c80130bb6184405384c510fa1f1c3e583e7206617e404a9057012207947b180391aed029e442880510fa1f1c04e83b100d208dc022802900c2023c2ed8013118a0efc61d83b9014e42f47ac9111015a0a8c79a40a7876201a411b8045005201540509027209e0a8c888409d876201a411b80450052018404785db0026027481885f901ea183c43e88850f96201405380d081eb1b4487140d18bb63d8401c83bf098a438a053c055014243443849054813b0ec40348237008a00a4030808f0bb6004c33f80a7017603d43088885100a02dc7978055013e0274815841b01a103d6368904081a307ec1dc87fb095e12fc7c09037052e40ea053c0610cfe0ec40348237008a00a404785db0d0e004c1f385f90c1a221440280b7014e0154050832f01a20ee436682a3098a4172068c67f08360e7c82840a78bb617e43068885100a034458b80ad014e3cdc156839e81a30ee42628f68816f10cc052c0390779023e030868700260f9c03483b1011e408c86085f90cfe0294826823b01223d4c05b8fdf008a00a405cc0ad162e2b2a05bc6852502091a052c06107ce023c81185f92182004c15180a51fbe17fc342887d110e1f1c3e29111048502961f3808f20460a8c03090c10cfe1a1c00983b1046e01140f18aac812308ec03483b100821c82047c0f900c219e42eb801307ce03442fc860d110a2204418888d014a08ec0478fdb0122331c7ec40a58026018433c80f901a2175c2fc860d10fa1f2c3e3809507ce023c7da40958546186c12b800b052102461f38fdb00d20ec402a8d971e3a451407a8fb508ee111c31f408f80c2004c33c85d701f203442fc860d1102223443e87cb0d0e0f9c03483cb076208dc0228029011e078c04a8055014220ec0528cc7195a0242052d0b70e12412204ac6790bae17e43068881111a21f43e580a51e9e025482480ad162e452485b40a5811e19e42eb85f90c1a22044468cc7016e02b40528b171e9a07d49ab40b78cf2175c2fc860d1102223466388870fa62214418879910fa1f1c3e580b719e232b479940b78006185c30a861b1e66370421c80f50c7611dc05b847b059e0b4405c8451000216441b78827104609643fc872d0616214a068c5d707ce01a41d8901f1f4608dc022802901a21844440888d198e407402a80ad1e523fec30d8cf081f3018433c85d700260f9c12087bd10fe184430685f901a31b4481240918082) (ReplayFast.packedGroup 6 0x14aa030d0fb00e208e41d880252462018489a912900fb04a4014829507060c0a030d2310c0a466c1d891ff1afa4b2405682e305fd007600a807100ea037c87d808b00d218148cd8b7307ce19bc00e8021004a48c46ea81a1040608ac0308d7d00fa0cc41a0825a80fb43ec1a0814304b501860348605233619bc03880df16e6007400a8021004a48c46ea81a1040608ac045806080eb187c312923080c3008487d9129024e12540388025246237542fa864b1ba2096a021c9d915e6141c56e402793aa1424570401d80e2021c0348605233608e41d88029004a48c45ce80ad1afa46b487d912900e20ec40348087047200a418b86050cde005406f808b23362dcc918828f052a06f4102822b043a44a423e83d9064a009c00e921f1ba21d343b281e500c2010c4fb89bb01ea278a030c2a914a62c6c5b5835d0731010e021850914ad010e1ec862f04b6142496d8b4b16ca2c7c5b8853712e62cfa013c027058a271c5508a99152628fc282846506d22a6c10c92db0ec1009e5268b2b16462c644f2850508ca064c59292db041a2ca200ecaa313e62c7452a8b2d16ce0da40c98505245e2d543f892db0fce49745b1401587ce01a41d88687004e027406a8087003a018404e80d501be005404e80d5003a037c045839300861a1c034860523ba466c1a089f300ea2db4981850104562d745b3849503c1018603080290c0a466c0129231173a02b40d58d7c80eb027406a801d01be022c0218687002a27cc30291dd22520d045ae850116d90116014869502a5007606a808701160f9c02280d1017a01d401f801d11221cfc8a384ab097e131425787c3100a241c03e401d87ce01d402280bd003a131c3eb40f586ba0772073cf711f4e3f6c7f384c7007a17e46eb83be81ab010c02283e700d2039c00c808d02fe03d4009821b01a903d6021806901ce006404686870c0a03d48ee40f9858a0b0c4c640c39306030c55d40e780d2039c07c808d002e0184021860523ba0c5c337868707ce0d648ca8345043e0f640bc825b25b6104a0bccb17028b238459d40f980c2181402191dd0d0e03d61a1835881cf0274021802700d20ec4020808d030205e475e80290d3e2e7200ac09d004e01a403092cb05661d044348667002a0caa04fcad508ce2bc204ec3e7013a01d402280bd008601c400980d1270e027c263817f0039027e022809d017a0f9c03a803f00e2018401080190026009c068806907624e1c0dd8243095612bc26384bf0f86007440282dd00fa19fc108409d808601c4030801900261a1c034809d011603e204ec04300e2018400c80130d0e01a404e808d013e2bc48ca8b9306a1027e34380710026276c5a6804300e2004c343809d00d2018400c8165013e0d440d180f4813f18c41a58af680a305942c4930300a21a3204ec04300e2018404e80130d0e276c57483410a022bda04ec0f1025244a204ac9db15ee140416d80f115d1010e37080450d0e010c0fa808f801e2db2021c043012a43ec89a86e1032a01141f3808f017a36cc03a8209003a003c1778ac1072a06d2047c6e10d0e023a04ac0430dc20654343801300c2092407381650d0e022c4608db315ee02742848507013d010e01286e1032a009c34380690762010c00980610032008404a808b03c649b430083e52596070a04ac0950086004c0ca8687028a4b2c31f82ae812b010c03080210032004c3708195004e1a1c03483b1012a0f94300926d02f6078e34388c11b662f1a04ad2cb222603840a24043a3fe010c88c8070808747fc038922b015a114c22386e1004e0f9c02280d10d0e01a41d88043012a36cc0f1886b0b1a08847e68fc51f8e10c4239882b0ffe0ee43fd84af051908866d9827f20f64224849803f086211cc69491a2812b1b840ca80450d0e0f9c98d828904f63f747f38431012a05ee04580e7801e029204ac045017a3f9c1f38fdd01a21a1c435858d08e620ac3ff83b9012a039a021d0fb00d218148cd8b730dc2009c022868707ce0ec411080bd008601d401481670412007488e811d02f60c7c086808d0e6248ca110caf7178e2ba415384fd09f22bc456f92dd23d9086e05e807504120072108d0e50862435a104c4c7081907d605e827b1b65078e0ca868701160d62013c239004e01820d1c6bb0fb9025605b83b90ff63c8c2578f75012a29847f640d18bfe2a2c7ef85d71fb901f603a80d10cf201f486d8a6121ad034686c90df21ba21dc0e780d080eb068c33f8074834742fc33e90c4832b065403483b10346018400c8021004e0234112815b027a061a0d1d0fb03461dbc11041a3a1f606548ca868700d2068c39886c522f60894046804310d5068e03490fb032a068c00b83cf0119068e3439195032a068c0448043033306645b340438086022402280bd1b66007413d817107d627720d1c0690c0a466c87d807104720ec4046802902ce08948a88186832b46541c683b1010e08a46d387310e661cd43b78195047201c487d80df235a48c45ce830d012106560458687002601840af8db3021a0594278811f003a05c400789dc82bf02743ab8af6813f2bc456f9233092a014639884f0808b011404f8687001e2db404f86e0808b027c6d980450116057c028801f05f223f40b8801c82bf027c0af86e11b660114045819502e2007417c81b5072a2cba0caca05058a)))) (q (q (q (ReplayFast.packedGroup 6 0x82a095cb7912321194487411d81c2444a080c6bb140d03ae07582b705762432040c0eb0102040446491ab1975040665e80ea81e3000c7164081810203764798c9101d5020611e823b02560204484875101e20d8437380dc81e304ac4848751010223c437580dd81d6237c1278657071608e4080811d120a236430486b3261236c43f1408191de08f411c80f10102236447b80dd0a02241206ec23d04720372095c127251a23fa093cd3301d503761a280dc810308f411c8080823b08f411b834905f5040611e823706960bea075c8df11da08e411d916f11da03ac55c8101024e047446a8467124d049e11c8237127504064768ab9020224f416388d0823b040447680eb024e04744684127820223b4075847108d2248a08ec4651195046e25484dc81d703ac336812e820323b497d823904760ab40f5926081f32fe45ea846525bd03de2fc85dd04da183a061c0c524ca01048ad40a5818603e405240f38ed61b6a073c147029a15c2071c6a70d4221ea06ec6bd063903661d783b107d103563318c6081a30c5c13140b981d61c8a054ca4d05862542052c0a515950256389870f0e9502463b9867a811f0b64191408186860c6a039c36b25ed01a65818a9705762cf2022c1af1b9e0bf2009c8eb11ca0afc473400f802604cc00781c3045e004a007c01301ba003c03492cb0172281a00ac61f0c421d2a009c00f00260054068804500e646540af407380e6003c00980450116034400a89db15ee23ac04383e700d20ec455f83370a022ba42c4808106a20e4404a80f1010a0bac03080a881030054068808e80e7003c022801525f201b604881c2802b005403686410c860a92036c045254e003c0098aa1008a003c0458013138e142402292a7001e47dc045801307962bcc4ee8afb159a2abc10987530a8e01b456b83d9021901b606c865b15210116068800f00260114044806d004a1a2c3b88df280db276c57b8359232a1d5a022c0d1001e004c022806d02ea2bc2036c069002a003c00980d1011a011457b88eb076213f42818ae915be05841ac802518c6192c15992cd055e366c90281f301c604fc0e08dd4808b01a4046838901e603440078013002a0f9c03983b113da009434592750e9a1cc439787350eca224c71c81b705424b2c88f92cd22de01b41d28d3f019e07cc0f581f901c637548e0849d0baa45446cd8129030e15bc1b1832503ae0d9c06a8a970102011455e4081842e056444b80e70102086416690da81ab25844ae80d512b503ce07b804101e6003c01292750736224a07bc04101e603440078013076223ac0128c631d7a4b32079c00f01f6077c045801301e6070c07ad2a71be503ce012927525f20376325801481a3037406880150ce2110a06ec67118c60344007801501ba1da401282b3055e07ac14581ca81bb003c0098aa7001e4b2c06891950ce2004c1e580dd12ca26dc56b8af30caa034c10b88c30a8e2b3206ec0f3001e4b2c0689195002600541f3806907960ec4012830725f6033c07180dd01124b3407a895515422a6454d821708e219544c040f5a5ba04aa079c00f259619c400a806917560f9206ac5c912bd0346007867101223192052c67101860b244ad409182620d6200ec66317f9003e04890fb047201a41d8800f01120cfc0528319262d003e87d8071003a0344155833d001e1b844a340d181a2035403886630d161dc43b580f305860792079c0710cc61a2c3b8876b1be5037638089c681ab034403886630d161dc43b5801d0d6a25ea068c01d06b102a657c8abf03722912052c09121f6007411c80690762022419f809d23f6003c98b83ed014902460348605233643ec038801d16e608e400a83b1002e038c04682a713da0cfc007813b0dc202740528091052a48b204ec33f079e0894398917a8123038c05286630d161d949168383015244cc189407da392174c3129114808b290c569879f15e9009e2818026803b0ec4034823916e618148cd808721f601c406f8061003a01141148da7235a1ccc91d9231223206f407b4061a51608741018105017e059a022c07101be01141158025020a48c452e8090808b007400a807101be43ec043808b00d208e41d8806100fa011443b80f3023a046c98b80f70e621d04964868b1bb6192a03ec06121f601c40438239002a0f9c03483b100fa0094918809d015a174491d82dd05c61bd466083630e2e136a04ec07121f6007403e809d004a48c4030808b00d218148cd823907ce0ec488c8d7d01ee44d436284eb092a4b6c16e84d501220a5400782ef23d203445008bf30a7a41ba068ca0f2152426c21e8f4880fb0054012810100e200740438025246243ec11c83b10e6201f405685d102ce0b8c18f407d803a01a400a86e10eee1cc40388025246212ac03089ed21f618148cd823907ce0ec41cb8d7d01ee44d427592db05ba135414a800f05de47a423f90af213a3f4483782891135018600e801513da01c406f90fb010e01a4302919b16e608e41f383b100c2034426f8025246206f40f481010e6201f418f40d180ea009491880d101aa1d2c3628d7d015a0cc206ac70f09c5034638984e2813b1af406e406180d2005404389ed003a018403890fb0c0a466c11c83b1004a48c404e80291baa06842fa409da1f601c43028295015a02a49648d7d01ee44d446d86f3151e) (ReplayFast.packedGroup 6 0x16142c48a35021e09f48924241827e01742c4858503fa07bc68d818503ea134c51a931f08fa044c6a381830481042e6b28113027e01740fe85850b1207bc2c385a30d1e08d4349869104de06141388a3503ea05bc12c82750952134c0858ab7048509d6137827102de00c43c68407050a340a138c5890b0e181a137c13f00ba346c1758dee84cf04fc02e8d691a3634020fbc13f00ba130c0fb8e711a7612bc68d8eca83ef130c09f805d098a12c468b8d1b1cb1060e13e840c82e307bc0fe81f7025a060c64481131a9605c401882671c0a09bc3c587a503ae383c08884b30269075e09f805d0e6a16142c4874309a6075a137c03100ae16a49b9826b850a101a133c5e91622383c98f8e2102a2377a0fbc1f71a1d0966018826b0e0d07de0fe87350b0a16240f787430316075c09f805d1a36383c0898d4b0b0a161c26c8e211c0a1a4404c86ff029e15d2089c259022607dc1378e21027e017468d931f09a6343c6ef8e0502e2054212cc11304de322412c87350b0a16243a186df021a09d4138874302261cd41378e0f0dbe07dc12c8c89027e01742c484e704ce28c426c81711a1d09d60898daf080d099e7078e210956381426f803318be0bc43fe82671bbd09c613885a884df044c12c826f0e861cd436f85850b120a1c086426f8e86044c39a86df19561b542c4858504b204340fe81ef22f62304137831f0b560b4c176807b1916139c1ca8bc284b3044c0fe81ef031507560fe85850b1207bc0ea42179956326c25c8c8e8417051c2b841f7822607f439a85850b1207bc3a186df03ab062c0fa41b184ea161c2c581730766274c3c5878f0f4a201c46e83bf0bc234dc6918e190836347a08ac13f00ba1cf439a858503de07dc2c383ac8227074417b81fd03de07dc2c3858b030a46c40898e1905e6476c2d881d5022a389c6478e4f03621f6a08ac11323b646c42d882f30b16161c70c82f70516074420385db098604542138e2b192606c40b7820a822b0bdc0fe81ef030a1cd43a186db04b1044e39a874305e61b6c39e87350e3604fc02e85850b0e15bc2ba91b105ee16242c381131c86137a089d1b103fa07bc17b81850e6a16243a1858b07de47fc1918e0106a1034e6479191195501ee2c48587190e390c64d40779ce232ac66280312622463c02bc03100ae09ac03d405998de1a4409f857b0f720a3c02c850f09160f4c28680770d9e044c08a80d308ce085c8e285928523252c4a484fd129d0a3e6b484e70f710a3637f86aa85170a2c01e803318f90a2e68b802f191d09de6b4938d1a01099e41a85b284c305246864257806e363211ac6910d2608d46b442498c32186c6af93431a85091e2c485871bee390c7624235a63e351a10dc10f1bf505c60b781711911084612687cf04f232020ebc6df03e904fe77381d7046a06a409f814d0436161459d82350352086c2c382110a6e091a11ac1d7046a095c0a7821b0b0a161c1248bef17f614ec5ee425784ae08d212cc5850b124c1212bc52f23ad092612485430a622fd2124cbe30a6a2f6a11ac1d7043604fc11a814d137908d610d858514d213fc29941d7843614bc0f781f7046a075c52785870436092429b8b388493086c2c28b3a846b086c2c28b3b0a5e08d44e2821b14061cd43a184fd09fe092429a8c01069a2852124c7350e86161c5f9834d1419091e27f8a0c846b14bc39e87350c961c741c082210a5e16242c38a5d0952137409fc21b0b0e04fc11a8545145108d6533853114c508862e385b90c91086e10d8221083a108c72a821b044210ac20e8407046a00246708e79009a0f9c2038c97040207bc0838cb31b9a0a8c74d87c90f9a22c211ac21b044210741d5840702921cd43a185870b163adc36d85d90da2091c75390ef263e076c6f682350d2632e444f887107f20fec60e42478b12161c28b86728437387c10d422184923b9c12b85c704423a4421b8cdd04b20f9c73a85850b121d0c3258247140e022c10f42599dce324c74884070b0a162c1f883cb001209e42cf42579dce0884129c5eb0c91094602b805900110926727842f1d21091e2c48587134e3af425484e71d29090e34886930483396498f8de28443088421a84291d21088674f841d1d65086e2c3858b230e086c67a84371d65086e21a844119c104fe2c28587027e29e45348539150504fe2c2858709c204fc5ee42118f2a14ca106c55d2469082602092aa808716344f040278086009c570850513b9081627f8850813317a401f84b9013101e603c91031b1507e64f584f713e213ec5ad41f589ea28d43c841f38ed20df438e41e9815a18b414d40e981d200a2006c4691b690006000800d0269066e26a84a481b317f40cd407d81b201f2030c0d900c1078e06c92cc80ab036402a406f81b201ba0f0c0d91791021606c808483bf036498b41dd81b245a20e5c0d92391059e06c816682b703640ad402981b200a20e0c0d90ba506f666080ae837703640438411020903ae01d86931b1901ce3aa8072802703ac00941b98bca0dca0dbc0031a4106d60018e52835f000c64a41ab80063ab20d1c0031d5106860018da2832b000c6f541878006382a0c0c0031b9505fe0018d6282f7000c66f417980063ac20bac0031d1d057e0018ea482b3000c75a4153800639da02dc57f00b504fe2a68a2682770ca4129412f898e)) (q (ReplayFast.packedGroup 6 0x1ff43bd814900ee00bc33f8273001202ec029844907aa11dc00080ed02da2e1205bc02f13da02dc008803d080e02649608803112a360411a8dc2816f101c0218011007a026496087ff10fe073204cc011080e176c0a4803d008610c4219841b01320efc3ff887f016e3a7c66e91db0d0a01ea05bc011008610cc2188e1f138233d204cc011076e130a03bc011007a010c03b84070bb64b0405b83bf08363b8426889c11d4501ee0218011083610c42c3858b1af638646af40778ffe21fc0218011080e05242ed939080b7004425c85db1a0a201c40187a9112a0044268803d025a0edc09f805d0b0a161c23e912d147a137c7574043808639e4007802e80b32d440084043802200c61db8da0802300bc09f805d0e6a16243a185870b1600c41f380470022386490084d3080e1b6c0218eb71cf23a4475386d109ce2a1a021c059040207bc021810480b31cd43a186db080e16142c589a700b61b449778bd5131e119c5fc40438086016202dc13f00ba00c401780470022480426983e700b63a3202cc7350e8600c409f805d005e004436d8407008e4804269858b0b0e38643a385850b121a2c2cf8273085a002427389a701164c14435860900b1010e8ed8011806200bc1f387350b121d0c20386db00863adc73c8eb300ee3a9c36885d909ce00445f54077806204fc02e85850b0e346c26987ed0ade15c41c0811480871cd43a186db0e8e1a0c20385850b1601dc33b8eeb0da203e402189f880ef00c401787350e861b6c3a38683080e0f9c2c285890b1621ac96f86d11d1a3bac4978ea3138229f44fd805b89ce3b2a02cc5890b0e162c60a8c4908c20fdc748405788e22b4a018c1f71ce2090c018805702da101c2ec86d10d5a1a6c289405780621cd42c285890e86162c02b8c111436140436d8c2280af395401881f71ce2090c01787350b0a161c02b85c31c9608c489385f30d72101c2ec86d1127e1ab462d889f114221c443f83fd04c2393c33b8e1f1cd5015e01884491c9e4d0c70f89c11b8e39ac66a84390b121614738824303ee08cc2ef861b14760ea4356889f114e21c442483cd0a1500c639a87430db607dc73882430b12162c20385d90da21ab4450887f04c200c402b8205143d015e2328e54806339c42ec86d1048607dc35688a110fe0984338802f0b0a162c04589b71ca900be017803100b2323a018c02f00ae0c940fe81ef031604fc02e87350b0a16243a183b719561b7c36a81f50062346c02d4059805e015c19281fd03de062c39a85850b121d0c65586df00ee07d2018c02f1956326c10b869101a500be3a18057064a1cd436f81fd03de062c0178281022604fc02e85850b12162c02c84ab02e64c14206807b1ce213640188a2d0482285a03dc057005e2a34128840680b31d0c02b83250e6a1b7c0ea402f822600bc6808c8100ae0c940fe81ef031604fc02e87350b0a16243a186df1b0207d451a82350daa13645448d54805f044c640812d00b200bc98f82591b0100be0898c8100ae05cc02c84c31aaa00bc0968d6904ee044458881b10f42168c14786e480b3044c640802f00ae05cc19281fd03de062c0eb8d69096623743d087a30ef620d43c48843076601646c0405782e2015c65580e7022632040fe85850b1207bc04c8c7d030a132401d84f502161a4c348807a8217044c6c68c808133044c64085e701ce04fc02e8d1b19361a4425880990d5a22a43e280d30226320409f805d0fda4d8c63c9223194d034e0898c81191e00fc0694099827e017468d8c9b0d22044c640873d0e6a16142c4858709ea0bd40a385730dfe1c6c04c9363191d039e0898c81095632ac03b87d7191d016e0898c81095601dc647803f2622200c44a87fd0faa201c6358c7d09be11f403d869302a2034c02d848280ef044c64085e7095604fc02e84d909a631f464d803b0d22044403b848b09ce16ac20381490da208446dc4077895604fc02e85850b0e20fc41a87a9113e44b434b8a3c80af359403b84ab00ad01de09f805d03fa16142c481ef0b0e07d4105818480af039c089813f00ba01dc08b8d650216162402b8a3102de34ea02bc113006236040c1814e806304fc02e84d31d96360469d811109ce00c40b7805680ef039c089813f00ba09ac28080770436134c7658d811a760444273803100af04d466287a30f12015a10dc0e704d6140403b8113043501de089813f00ba346c26c8ecb1b02139c03b426b8216044c09f805d0b0a16241358a2d02de34ec08bc4d9022d09ae6b2810b0b0a16242c58509142e4c14120c45f1d6d086e6c0814f9ce234ec26f85e9156e4c7c10d41179b021f5c738410b83fa07bc6ce40e782e204fc02e85850b0e0904073817104820bac17a812d02163594089813f00ba16142c48a3503ea13640a7826b04ce351c6aa8d4f022e00cc5cc91910bca1ff440187d5106a225416b932114be140427e89c284d700c420381490da20a146dc42418226042c12085851aca16240fe81ef030a28d4137826b021909be680802f02de09dc3d388a71b86101a12cc26f1a8d090609f805d0b1216146b281fd03de346c0c281f509a6044c120825904df34046aa816f02a109666b28241027e017468d85890b0a07f40f7818503ea134c51a8259030705bc0c142598b0a35942c481fd03de061451a82590307060c68b42598bce) (ReplayFast.packedGroup 6 0x9c046806500ce018c05385eb0c96192405286f103e6134c27740a78bd60d4461c80a59602192c22d859d01e50176012805c80fb48ac2e880b880df05ac09f401580fa1b84053802700fa0054052806f118236cc0f38aa916bd029e09b807d23de029c0b38151236201120a8c04700ce069c046406f810604dc023807d00de059a09fc02503c2318a075d2e50c7d00de00780371fc23f0c7fc8f771fea17dc2ec8cb9114221fc05e860a806f03ac09f803700763c5a09fc13f0362169c86582571ead03ae7cb90ed01d641aa03ec02702a201f20d8c5f7027d05461a5815081a7262c5e8846917ed021604280d280fb01f401381c3232a0512086c21f02ca096a03ec10d003e01f2086c02701ef25bc54b82c71679004e0868012813f05240b581e1089d00ae5038644802b00540154057876a070a00ac6e1004a009c1a0834b06b2070c1da91dd17561d8c987806701a2477498680150b6a03da006cdc9013e3724006805683072d9c57589f2829724ec6f9402b8056009c325837d235e051203ec02702a100ae0c1814b00fa00ac8d8804707ce069c02288e9159a27440538501246626fc563873101b61d3a0d3c0ef261a3d7406f89bf2609060e0a5807d00560f9c61c804701064c14037d233137e1cc406d806e80fb27b403e4087a61e019c98680df056101f60a5802b004e01f40438045159a2744053850704562b142cc864a810f4c3c033930d23ba037c2da8d45056101f60a581450456020c9198731137e037c04383e900e201f2015c14506a2009c0a5864b04560e443b38599004a48d401586c500b905ae00c91e080130094004416787ce060a0a8c6531679052e01380a482674bec0f1412789a221b208bc7670419043655c812681c7147426985b7082e00842dc84a68177190c320801b024e0702005c24d001501661c9805880df2c3c0ef402787da1a1c4f6801b0292049c013813707ce011c2f5808d0e9e019494d8067026602ec3b8919501c601ba05dc01b01e62a5c59d896f07922cca013c3ed0d0e27b400d8149024e04dc02380bb011a01940318067223e011444991ef004d03ce08681171276118c23692ef01e6286a0a4c017232d04ee0b38aa48183030459841258a5a14ac269857881eb00a404281bc81e7140460840dd84fe4222013c10d004e1d3c27883e10459031e0928006817f1b14944401b829604cc00d40af91762d8202dc391020a016c0a4401b803603d2018c9e513e2069c0e6401b8062022c00d408f85fe0ddc172401b9026006a03ec0ef020a0c8c06d823d05b600a200dc025003600c6343810323b61ecc1f883f3018e01c200dc6871c7249d406e801b24ae1a1c03a807d01ed006e3438031010e020c1f68c6100360e4403e80bf01de330415a808f0646070477782db0c4602ba05fc0fd01f602fc0a4816b043d01f634385eb026d00c600d86bd01e5006e09980250036318493a81e48037204c953801b0266087c12d807d056e00c4586407da3ee43ec54f80df15721a1c1f48e3900f9006e099801b036204ea00dd2a70266006c8fb82b708962c32018c50913bd006e10e815104ba1a1c71c821d2486037c8fb801b1b5600c46ea413b93e22da4589813b049a093c8fb8b08839b073410c89e708be27a20e6c9f70a8e279a0d8c96916d5069e4fb836f1375062e1a881859872087a0b3c4fd153903060608b2f066627d2060c33506722792005c1fb001502fe05f80c10722059c0148007024a0c8a0b8c2d904a905960b28170830730e49824173821a009c0b8c49509dd05b6190818482a3020c931414f810a48420a4c053019501ae0358262825f46c41f9403d807a04ba09fc27f1b71010e3b18042826f003c1f441358016098a096c6210df2070208bc8bd052104564c3846d041d044e31281c080131c4438a8008822307b40ff81068217494409b40d18c06034207cc04b2615031e0268663173a031c6dd80ca81cf039c03a825281ef192400e864c81db01d432440e7809a031a071c2b506a103662da85bf0549034e114810481771dac196868a816f07b40ff8104815f021405780288133211c285407d8bd601f204ac5e906f101ee2ec879c80bf118402f40778bca4862000c0010411018600080d8802b000400a405d8002025202dc00100c10166000826880a70004327404380023762018c00125d900be00081dc802300048df400b80024762004c0010e95001e10180018002001c00080110012002c65b8cb0801712ac000813f00ba16142c3887503b50026203800b0022016401880088017004400585db080d002e00884070002074403d83b9100622541338d810d224cfa000c0011c3e0fd40218011007a101c04c92c1100222342ed800b1dd6247433b91448017101c02d86d10002387c0218011007a101c04c92c10ffe21fc2ed81490c1628dc33b8693048d00060218011007a101c04c92c10ffe21fc2ed8149016e000474f86770c161b447514001816e004401e840701324b04400888d0ffe21fc2ed814900ee0e9c000800b0c1600bc004823104da35ec124863501c63602017c0b70002002c3a3873500861a0c04c858b123d002e0218011007a101c04c92c10ffe21fc3fe877b029201dc33b86091af603dc00484491dd60f5451b800b0b5a069a000c043002200f4203809925821ffc41588070f52))) (q (q (ReplayFast.packedGroup 6 0x178c6cc883e8017011c00d800a80a702848ab403b8bc600ec455405182c2014c028403b8f8222543e1803b0d220b2c04740438036010a028c0490185010e027838f1a89008e2f582448003032401b82f7037e071c0a38001004500de048803707260e3422740378e921cdc345402f8ad602ba005c037001625dc22f89708017118c2368b468013010c027800905ea008a004c0430702297400d822100120e448ed802f262a0e44024808c8013010c04c838114ba002c00d8221078a1f6404192390012046c02784dd09d20fc2021c04f2356006c05283f28017002c027802280170144387856d009e002c0d280432545002e12681fb00ba012418b80d100160d4497a916280a3014402783f080a31c3c38980250ada1c5c04880610ac2159c317804f01320edc2f592f905c2040c09880b1064e4b8c08e805100b1026602783f28123013c08840838c46094a005c7390e62002c041408f8d222152046c37d06a101de2688076808301048ee403d82de00f2042c7690eca0d62022c045249501d68b390fa80430084048405b80ea26ec024808500ea26ec0c880751376016c0c78a5280eb027c52a8a3f00ea0b145264075813e29544be807514ae026452c808f14a60234527409f804a01d409c8a5680eb023c03a4099811e294c28484ff14ae040452840938d26043c085409187b202ac948845a811f0094630808f0eea48cc07f408f94aa29341628a3e80430f64399802080b7016c024897c80b72954048805a811b1d4c2a3876f011a006c024822914aa26ec51f86330426164c43387df187e45f41d1832514960d9c0ab92550e4e1ca4188827303b10236235846d14aa006c4a8408b809200140834087a362019a042c0a9147d020e18b825e810301340cf407f8456497a03ac50914a501b6269922080b3006c023801b00ea01fc02c84451036207c42687b100da24d457f82bf163901662a4805880eb01d4526407f803600941da81e68093022c32880830102040c03f8049027a053a041c22305ea05b203fc22302d901d65248a5480a30204028406f8bbe18f489d913080b32d8402c8b3a80bf06cc2ac404796de017c0238b6680db2c645918197165101ae916806b055d019e09b83f280cb05745aa401585722a5a006c015001900ae0be804902ee051c01540638476044a02dc5091375016629f8a5280af23e436a86d921c101460968364809f022c00240218b9a1a32003c021022a001c4cb8461041d011607280e880830cfc002403796762ccc233896e805f023c181402b80a60312011c023005e06b4015802323de0d62017c023005e008c8f783590496070a017c771004a1a22015c01b1019008e01780230056062465183f2805f23d401540238056008c1a78687006e088c1a391b7005e01640e140378056008c1a7868706b1008e011802b03122a84552814d0a062a6a017c23b005e0624934915f009202840ad403182762a82017c1eb244d00ae3708df3004704bc44c401390061b4404c400788de259a002c005002600ac07e8ba30056001c00d81310385001e00986e1000a0104033808d0026001c1f491b101f603f49878239006e4c3404391dd004602842df8029053a011406583750601001e07d80fd00ce4c3c02090fb00e2001c18a8163065a06ea003c0710472014c003819d0051004e0178137002600ac00f9195003646c46f9893b028a066415d846b161100be09b8013232a00ac01783e7030900be00f930c802700ac00d806d261e001401580fb01fa020c00d81370082070c01280c1173a06ec07380131b6627cc5b683dd0a0201445ae40138036004c0188350804703ec07e8393005e008a023c45f1691011609080c6806f08e4018c31500b5009e62785c70739008e04386d28043034c4c3898d08ce2f4a00ac28904f63f9a006c0dd1f8d001609b91b1001a0014015813707ce009c01280452462070c1148ba300ad003601580ef026e0f9c027807f1726020c00a86e1068206945d391b10056036c082821d026e011c0118021010a330405b800d004e0f9c41080b503860ed409a8763024a060c05e82c504fe0b9c36e90ce802b04dc8d8802b010603bc09b83e7009e01fc5c986c7001a005441080b7008e009c01281f909561b84192834106962e9c00981c30052037c1da92310286041409a91dd043a1d8c2df82650062046414e82df006e042427f8b590b922d0a027c137236200ac041800d026e011c1f38027009e008401180db010a26fc0cc818b018236ca027c13707ce00ac4108027009e26fc8ca865c809f04dc02383e7004e009410f8199021a078461c8029261a04ac0a54005805604dc1f38879137e013c06d800507b5015e015813707ce0054013805701de087c0cc84f302961d04230846b01262d1a02bc02b026e0f9c0228185010d011607581e8800b104c2db855b000900ae09b80470292009c037400d826e46c409b83e7004e17ac00680ef0106001401586e1008e192c6a286490b3a03342df85cb0c46495c07a804502e5003609b8047011a018c03383e70bd6001401586e1004e0114580864b08b61674006814a805704dc2f5802700ca0d2c0d2809f0106015c1a0930d01a201d4015409f826e009c02380650696069404f4065804e0194221802700ca04dc052c5eb01da070a032c137002a0f9c2f58005008e) (ReplayFast.packedGroup 6 0x1400387011549001e024800111fa001415d8b090a122c32002d19500050006001800106e2000c117800516da46bc0038f1107b9001e0018349000a000c11791af03310006001800100b621bc001800100b6001c1178b6d069227cc700877501ad001e000805b06f6000a000c001000b0d6c00140018002000c117802518c6251c58e8979032600144f9822500122d9c3ac800b000e140c27e8b5516ba005400680b3001e49140aa400f82c2003c7ae808902ca04ca006d167001e02fa005c003259601f400780748013063c0014005800608bc8ca8718800301240028103003600245b380b1000646bc1b391ef0eea006c02489f3040e2c740c983870452022c91a80cf0a5e00040ab833d1629002600d804913e6000c117829e8007000c02480050206000c02480050036070c0128dbb01020264001c3590d0e0d640068771010a002444980d90f6e002c0019118801b1a641ac400986b2224c01280d50272002400280870a9637ca004c3590d0e0d64449801d06b200341c48008801b1edc71c8015010e0d6444980d5004a1a2c3a683ed0c5e152c54a895515422a9c10a85470b2621944528073152605c403580630bd6019a004c359004a04e41f6800f13da38e494480311276010400640038176000a000d2a500021ed2001c003004604da001c02307e500060ac8001000613140da400382b2004c0bd8019000213240db81cf002605ec00084ab00323bc42de804d02b212c40af8017225e000c2c1857d14c2047c0cd8049006e00ac02282270dc2015c61140018032004c0bd800902f2056400081b5009a00440af8487107220d440a889f004213640db8ba101e2014c0e98181013612f40ba4021890e20dc405883f0f8a38240bf81ab1346054c1f38ccb035d004600c801302f600040da804d0b0615fc2c0857d002e134c03685bd0022301c61a8c2d093a0112008c001036a0064009817b0356134c0ac85830b020044601802d0cbd0046269912f004201448ea80690a3e048c1158060800300640ac800902f2004c0bd800102fe0054008815f084a05d428e8d8f0b8e37fc5d281b6802300fc023848680030064009817b001205e40ac8001035e00cc008823f02bd00460d780330bbe15fc2be801100520f043fe880900de05d428e802717dd00a6025857f0afa109407c8175014614746c780c5230e009c313801b01c248c45c18c5922d60afc5e240118bbe06a40e7803d036d0006009817b009608dc00c8159001205e42ef857f000206dc017815f006a06a40e481c503a600440788705024e0654094802900aa02840ba8181084a01e201ac015084a48f40ba402f809615fc24388350fd6227c0ba8ba10146455c0784001802600040bd401982b200240bc85df002605ec0d18077003206d421d84bb10b6200c1e08095226200cc0bf81b7035e000602780008033068c03b800902f20564381801302f60064704802e80330f0c0d5801907ce06340a94019835e06ac381857f0b0215f41f886d10032142c0bf8845108e210c11b88591106228425d855700b2153c21481a903421a3c0ba828301f20174038402f835605fc0c6801902a60f9c0d740198da216042be82850a16211c421888311424422009c159001205e401d815f0032068c381802f036a00d40db84d7002605fc2f78168806b133c02181750e0611042be805f10b6223c4e78181015a18b442e88a7036600d42ef89ff012616b40ca91a11ac203c2009c4c1002500660ac800902f2177c2c0857d00f606d401c843f098a0f044018847010605fc03f850b01e21b5400c818705ee06da041c07b036a131401c85df087e2d3c1e0407f898a16042be850b0daa0bcc0c3407b8076057c00b817500fe023a01dc07b036a020c0d1808d09b206dc01d808f810e05fa046c07b036a12c4243883f0f8a3824911817e8107110425b407b807201ea009c01319ee217a03fc583173e33dc40c407b887e122203bc4c102b1010e04b85830afe10ac0a080428027110425d400982b2002403b81b502f600e40d584c5002501de004817b0bd6056403b8175012e01ec03f86d1035501fe2c1857f0b0215f4285884110862024450809b081206042d085ad051a352203dc4ab0992328c0db40778c4617ac1528082802716042be8012808715fc2be842b0aa900be2bf857d037210f42658a408027004c62f400980f600bc3258009008601ec017832702b2192c03b857d036a045c2628b52808701ec325802f00ee05d402181b480ef00249574043805e01240ac8043099612e426881a302be29840db40438086060404d88090ffa205c42d877f02b201ec32586ff005e0124243815f00fe068c5308077036d01fe2bf857d0846154a017c07b0086192c017937b245603241bf844e805f03242bf857d005d01ee0d680430036160c2be8025168e48ac93a86b680874b8c03d80d5008601ee97185830b0215f45a38c3116b5010e340804280df10942004069894247542af8e6080a31e5c2504037806e0142015c0370055018601b8a6c802300dc008405d839648c200ac05d152e006c00a8b3d058a007c590405d804a07c493a80f6802b01a400d8014803310fc38280188087010c064405984f201ea013c04b230e028c03f80c4803300642d6806e8033177c357920b1189005e07184d32442005c00c8026808f)) (q (ReplayFast.packedGroup 1 0x271c0048a9a80170004338800718c6251c0028003004a0b1c4bb84fd0a12140c4ba894500ca00260b0809d029a003c28d400780920004001801f11fa) (ReplayFast.packedGroup 0 0xc117800500162a840008671000e251c6318003004a13f42848503153a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30614 : (runProg 6 (evenMask 217) (s30614,get4 s30614 0) p30614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [20, 33] [30] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h44 h84 h86 h88 h90 h100 h102 h104 h108 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30614 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R Z7329 u116 116),(R u1 Z3 1)⟩,⟨(R u79 Z755 79),(R Z5003 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1892,(R Z5816 u102 102),Z1892,Z1892⟩,⟨(R u113 Z2634 113),Z6454,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z172,Z3795,(R Z7660 u104 104),Z172⟩,⟨Z984,Z5179,Z984,Z984⟩,⟨Z2089,Z5964,Z2089,Z2089⟩,⟨Z2880,Z6588,Z2880,Z2880⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4303 u22 22) u86 86),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5316 u22 22) u86 86),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u44 Z2252 44),Z6104,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3182,Z6818,Z3182,Z3182⟩⟩,⟨⟨Z608,Z4807,Z608,Z608⟩,⟨(R u90 Z1545 90),Z5496,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6232 u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,Z7066,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3680,(R Z7359 u116 116),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),Z5035,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1928,Z5832,Z1928,Z1928⟩,⟨(R u113 Z2731 113),(R Z6492 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3843,Z7695,(R u65 Z226 65)⟩,⟨Z1129,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1129,Z1129⟩,⟨Z2130,(R Z6019 u116 116),Z2130,Z2130⟩,⟨Z2966,(R Z6627 u122 122),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z446 65),Z4630,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1392,Z1392⟩,⟨Z2330,(R Z6143 u104 104),Z2330,Z2330⟩,⟨(R Z3228 u122 122),Z6913,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4884,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1655,Z5704,Z1655,Z1655⟩,⟨(R u49 Z2510 49),(R Z6266 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3412,Z7177,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3725,(R Z7397 u122 122),(R u65 Z62 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5068 u84 84),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1944,Z5850,Z1944,Z1944⟩,⟨Z2781,Z6528,Z2781,Z2781⟩⟩,⟨⟨Z284,Z3883,(R Z7752 u104 104),Z284⟩,⟨(R u24 Z1192 24),(R Z5266 u84 84),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u44 Z2148 44),Z6044,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3057 127),(R Z6664 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z492,Z4721,Z492,Z492⟩,⟨(R u90 Z1424 90),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2358,Z6174,Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R Z6979 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z704,Z4916,Z704,Z704⟩,⟨Z1737,Z5740,Z1737,Z1737⟩,⟨(R u113 Z2531 113),Z6309,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3493,(R Z7224 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R Z7585 u116 116),(R u1 Z104 1)⟩,⟨(R Z966 u84 84),Z5144,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2033,Z5868,Z2033,Z2033⟩,⟨(R u127 Z2840 127),(R Z6558 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4191 u22 22) u84 84) u86 86),(R (R (R Z7831 u104 104) u116 116) u122 122),(R u79 Z335 79)⟩,⟨(R u90 Z1268 90),(R Z5296 u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2187 u122 122),(R Z6076 u104 104),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z6706 u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4780 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1495,(R (R Z5408 u22 22) u86 86),Z1495,Z1495⟩,⟨Z2380,(R Z6206 u104 104),Z2380,Z2380⟩,⟨(R u63 Z3274 63),(R Z7020 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4939 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1800 100),(R Z5800 u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2547 49),Z6411,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3578,Z7263,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R Z7336 u104 104),(R u1 Z7 1)⟩,⟨(R u15 Z760 15),(R Z5022 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1897,Z5820,Z1897,Z1897⟩,⟨Z2665,Z6464,Z2665,Z2665⟩⟩,⟨⟨(R u100 Z182 100),Z3810,(R (R Z7670 u104 104) u116 116),(R u100 Z182 100)⟩,⟨(R u24 Z988 24),Z5188,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2105,Z5984,Z2105,Z2105⟩,⟨(R (R Z2909 u88 88) u104 104),Z6596,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4310 u22 22) u86 86),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1349,(R (R Z5323 u22 22) u86 86),Z1349,Z1349⟩,⟨(R u44 Z2261 44),Z6112,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3197,Z6829,Z3197,Z3197⟩⟩,⟨⟨(R Z615 u108 108),(R Z4870 u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5635,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6244,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3352,(R Z7115 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,(R Z7374 u116 116),(R u65 Z34 65)⟩,⟨(R u79 Z792 79),Z5040,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1932,Z5837,Z1932,Z1932⟩,⟨(R u113 Z2743 113),Z6500,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3849,(R Z7714 u104 104),(R u65 Z237 65)⟩,⟨Z1168,(R Z5211 u84 84),Z1168,Z1168⟩,⟨Z2135,(R Z6027 u122 122),Z2135,Z2135⟩,⟨Z2977,(R Z6639 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z452 65),Z4642,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,(R (R Z5368 u22 22) u86 86),Z1400,Z1400⟩,⟨Z2344,Z6148,Z2344,Z2344⟩,⟨(R u63 Z3238 63),Z6922,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z671,Z4891,Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5722 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2516 49),Z6272,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3420,Z7182,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3730,(R Z7446 u104 104),(R u65 Z66 65)⟩,⟨(R u90 Z910 90),(R (R Z5073 u22 22) u86 86),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1978,Z5855,Z1978,Z1978⟩,⟨(R (R Z2802 u86 86) u102 102),Z6535,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z3986 u22 22) u86 86),(R Z7768 u122 122),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 Z1202 24),(R (R Z5281 u84 84) u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2152 44),Z6056,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3073,(R Z6671 u122 122),Z3073,Z3073⟩⟩,⟨⟨Z498,Z4745,Z498,Z498⟩,⟨(R u90 Z1432 90),(R (R Z5394 u22 22) u86 86),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2363,Z6186,Z2363,Z2363⟩,⟨(R u127 Z3261 127),(R Z6985 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z712,(R Z4922 u84 84),Z712,Z712⟩,⟨(R Z1763 u102 102),Z5749,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2535 113),Z6316,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3501,Z7232,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R Z7616 u104 104),(R u65 Z118 65)⟩,⟨Z972,(R Z5161 u102 102),Z972,Z972⟩,⟨Z2040,Z5872,Z2040,Z2040⟩,⟨(R u127 Z2849 127),Z6563,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4218 u84 84) u102 102),(R Z7849 u116 116),(R u79 Z344 79)⟩,⟨(R u90 Z1316 90),(R Z5300 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2229,Z6087,Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R Z6711 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4786 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1503,(R (R Z5413 u22 22) u86 86),Z1503,Z1503⟩,⟨Z2387,Z6212,Z2387,Z2387⟩,⟨(R u127 Z3294 127),(R Z7036 u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4944 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R Z5804 u102 102),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u49 Z2551 49),Z6419,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3591,(R Z7276 u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R Z7342 u122 122),(R u1 Z15 1)⟩,⟨(R u15 Z764 15),(R Z5026 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1918 u102 102),Z5824,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2673 u36 36),Z6480,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u1 Z195 1),Z3816,(R Z7682 u116 116),(R u1 Z195 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5195 u22 22) u84 84) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2110,Z5996,Z2110,Z2110⟩,⟨(R u49 Z2920 49),(R Z6604 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4594 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1366,(R (R Z5341 u22 22) u86 86),Z1366,Z1366⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6126,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3212,(R Z6881 u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z620 15),Z4876,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5648,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u44 Z2471 44),Z6252,(R u44 Z2471 44),(R u44 Z2471 44)⟩,⟨Z3372,(R Z7134 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,(R Z7381 u104 104),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5045,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1936,Z5841,Z1936,Z1936⟩,⟨Z2755,Z6512,Z2755,Z2755⟩⟩,⟨⟨Z247,Z3868,(R Z7730 u116 116),Z247⟩,⟨(R Z1179 u88 88),(R Z5236 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2139 44),Z6032,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2991 u26 26),(R Z6647 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z481,Z4678,Z481,Z481⟩,⟨Z1404,(R (R Z5372 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2349,(R Z6159 u116 116),Z2349,Z2349⟩,⟨(R u127 Z3249 127),(R Z6931 u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,Z4895,Z688,Z688⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5727,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2522 49),(R Z6283 u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3458,(R Z7187 u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,Z7466,(R u65 Z70 65)⟩,⟨Z925,(R (R Z5082 u22 22) u86 86),Z925,Z925⟩,⟨Z2003,Z5859,Z2003,Z2003⟩,⟨Z2806,(R Z6542 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z4034,(R Z7801 u104 104),(R u15 Z308 15)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z5287 u84 84),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2156,Z6062,Z2156,Z2156⟩,⟨(R u44 Z3085 44),Z6695,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4752 u22 22) u86 86),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1445 u84 84),(R (R Z5398 u22 22) u86 86),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2368,Z6194,Z2368,Z2368⟩,⟨(R u63 Z3266 63),(R Z6998 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z716,(R (R Z4928 u84 84) u102 102),Z716,Z716⟩,⟨(R Z1786 u36 36),(R Z5792 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2539 113),Z6328,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3547,Z7244,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R Z7640 u116 116),(R u65 Z130 65)⟩,⟨(R u24 Z976 24),Z5166,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2050,Z5887,Z2050,Z2050⟩,⟨Z2859,(R Z6568 u122 122),Z2859,Z2859⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4266 u22 22) u86 86),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 Z1322 90),(R Z5307 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2238 u108 108),Z6094,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),Z6731,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4791 u22 22) u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u90 Z1527 90),(R (R Z5417 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2396 u102 102),(R Z6221 u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3298 127),(R Z7046 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4948 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R Z5808 u102 102),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨(R (R Z2593 u116 116) u122 122),Z6436,(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3614,(R Z7287 u116 116),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,Z7351,(R u65 Z21 65)⟩,⟨(R u15 Z768 15),Z5031,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,Z5828,Z1923,Z1923⟩,⟨(R u49 Z2706 49),Z6486,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3829,Z7689,(R u1 Z206 1)⟩,⟨(R Z1071 u86 86),(R (R (R Z5200 u22 22) u84 84) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2116,Z6007,Z2116,Z2116⟩,⟨(R u49 Z2932 49),(R Z6619 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4606 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R (R Z5352 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2318,Z6135,Z2318,Z2318⟩,⟨(R Z3224 u122 122),Z6901,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4880,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,Z5692,Z1629,Z1629⟩,⟨(R Z2503 u108 108),Z6258,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3378,(R (R Z7171 u116 116) u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3701,(R Z7392 u116 116),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5052,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1940,Z5845,Z1940,Z1940⟩,⟨(R Z2776 u22 22),(R Z6524 u116 116),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z271 u22 22),Z3879,(R Z7745 u116 116),(R Z271 u22 22)⟩,⟨(R u24 Z1188 24),(R Z5254 u84 84),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2144,Z6038,Z2144,Z2144⟩,⟨(R u127 Z3049 127),Z6659,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4694,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1414,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1414,Z1414⟩,⟨Z2353,(R Z6167 u122 122),Z2353,Z2353⟩,⟨(R u127 Z3253 127),Z6972,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z694,(R Z4904 u84 84),Z694,Z694⟩,⟨(R Z1733 u36 36),Z5731,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2527 113),(R Z6290 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3467,Z7196,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3745,(R Z7486 u116 116),(R u1 Z92 1)⟩,⟨Z941,(R (R Z5087 u22 22) u86 86),Z941,Z941⟩,⟨(R Z2027 u104 104),Z5863,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2824 63),Z6548,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4058 u22 22) u86 86),(R Z7821 u104 104),(R u15 Z320 15)⟩,⟨(R u90 Z1262 90),(R Z5291 u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2180,Z6068,Z2180,Z2180⟩,⟨(R u44 Z3091 44),(R Z6702 u116 116),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4773 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1464,(R (R Z5403 u22 22) u86 86),Z1464,Z1464⟩,⟨Z2374,Z6200,Z2374,Z2374⟩,⟨(R u63 Z3270 63),(R Z7009 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z720,(R Z4933 u84 84),Z720,Z720⟩,⟨(R u100 Z1796 100),(R Z5796 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2543 49),Z6344,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3560,Z7249,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3773,(R Z7645 u104 104),(R Z164 u36 36)⟩,⟨Z980,Z5174,Z980,Z980⟩,⟨(R Z2055 u36 36),Z5956,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u24 Z2872 24),(R Z6576 u104 104),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z375,(R (R Z4298 u22 22) u86 86),Z375,Z375⟩,⟨(R u90 Z1331 90),(R Z5311 u84 84),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u44 Z2245 44),(R Z6099 u122 122),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3163 127),(R Z6761 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z599,(R (R Z4796 u22 22) u86 86),Z599,Z599⟩,⟨Z1536,Z5458,Z1536,Z1536⟩,⟨(R Z2400 u102 102),Z6227,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3317,Z7056,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z751 79),Z4955,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1874,(R Z5812 u102 102),Z1874,Z1874⟩,⟨(R u49 Z2598 49),(R Z6447 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3619,(R Z7292 u122 122),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,Z7330,(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z5006,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1893,Z5817,Z1893,Z1893⟩,⟨(R u113 Z2635 113),Z6455,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3797,(R Z7664 u116 116),(R u100 Z174 100)⟩,⟨Z985,Z5183,Z985,Z985⟩,⟨Z2095,Z5966,Z2095,Z2095⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6591 u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4304 u22 22) u86 86),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R (R Z5318 u22 22) u86 86) u102 102),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u44 Z2254 44),Z6106,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3194,(R Z6826 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z612,(R Z4850 u102 102),Z612,Z612⟩,⟨(R Z1550 u86 86),Z5499,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6234,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,(R Z7067 u122 122),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3684,Z7360,(R u65 Z29 65)⟩,⟨(R u79 Z789 79),Z5036,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1929,Z5833,Z1929,Z1929⟩,⟨(R u113 Z2732 113),Z6494,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3845,(R Z7705 u104 104),(R u65 Z227 65)⟩,⟨(R u24 Z1130 24),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2131,(R Z6020 u116 116),Z2131,Z2131⟩,⟨Z2968,(R Z6628 u122 122),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z447 65),Z4634,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,(R (R Z5365 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2339,(R Z6144 u104 104),Z2339,Z2339⟩,⟨(R Z3229 u122 122),(R Z6914 u116 116),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4885,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1656 u88 88),Z5705,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2511 49),(R Z6267 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3413,Z7178,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,(R Z7431 u116 116),(R u65 Z63 65)⟩,⟨(R Z887 u22 22),(R Z5069 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1948,Z5851,Z1948,Z1948⟩,⟨Z2790,(R Z6530 u122 122),Z2790,Z2790⟩⟩,⟨⟨(R Z294 u86 86),Z3884,(R (R Z7753 u104 104) u122 122),(R Z294 u86 86)⟩,⟨(R u24 Z1199 24),(R (R Z5277 u84 84) u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u44 Z2149 44),Z6051,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3061 127),Z6667,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4731,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1426,(R (R Z5391 u22 22) u86 86),Z1426,Z1426⟩,⟨Z2360,Z6176,Z2360,Z2360⟩,⟨(R u127 Z3258 127),Z6980,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z705,Z4917,Z705,Z705⟩,⟨(R u100 Z1752 100),Z5741,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2532 113),Z6310,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3495,Z7225,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,Z7586,(R u65 Z115 65)⟩,⟨(R Z967 u84 84),(R Z5158 u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2034,Z5869,Z2034,Z2034⟩,⟨(R u127 Z2841 127),(R Z6559 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4192 u22 22) u84 84) u86 86),(R (R Z7832 u104 104) u122 122),(R u79 Z340 79)⟩,⟨Z1273,(R Z5297 u84 84),Z1273,Z1273⟩,⟨(R (R Z2188 u108 108) u122 122),Z6078,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z6707 u116 116) u122 122),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4781 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,(R (R Z5409 u22 22) u86 86),Z1496,Z1496⟩,⟨Z2381,(R Z6207 u104 104),Z2381,Z2381⟩,⟨(R u127 Z3291 127),(R (R Z7021 u104 104) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4940 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1808,(R Z5801 u102 102),Z1808,Z1808⟩,⟨(R u49 Z2548 49),Z6412,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3579,(R Z7269 u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3644,Z7339,(R u1 Z8 1)⟩,⟨(R u15 Z761 15),(R Z5023 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1911,Z5821,Z1911,Z1911⟩,⟨(R Z2668 u36 36),(R Z6467 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u100 Z185 100),Z3811,(R Z7671 u104 104),(R u100 Z185 100)⟩,⟨(R u24 Z989 24),Z5189,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2107,Z5988,Z2107,Z2107⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6599 u122 122),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z406,Z4358,Z406,Z406⟩,⟨Z1350,(R (R Z5324 u22 22) u86 86),Z1350,Z1350⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6120,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3200,(R Z6832 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R Z616 u108 108),(R Z4872 u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5636,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6246,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3355,(R Z7117 u122 122),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z7375,Z35⟩,⟨(R u79 Z793 79),Z5042,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1933,Z5838,Z1933,Z1933⟩,⟨(R u113 Z2744 113),Z6504,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3854,(R (R Z7715 u104 104) u116 116),(R u65 Z238 65)⟩,⟨Z1174,(R Z5218 u84 84),Z1174,Z1174⟩,⟨Z2136,(R Z6028 u122 122),Z2136,Z2136⟩,⟨Z2986,(R Z6640 u104 104),Z2986,Z2986⟩⟩,⟨⟨Z455,Z4646,Z455,Z455⟩,⟨Z1401,(R (R Z5369 u22 22) u86 86),Z1401,Z1401⟩,⟨Z2345,Z6155,Z2345,Z2345⟩,⟨(R u63 Z3239 63),(R Z6925 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z676,Z4892,Z676,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5723 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2517 49),Z6278,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3451,Z7184,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,(R Z7450 u116 116),(R u65 Z67 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5075 u22 22) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1998,Z5856,Z1998,Z1998⟩,⟨(R (R Z2803 u86 86) u102 102),Z6536,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4018,(R Z7796 u122 122),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R Z5282 u84 84) u102 102),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2153,Z6058,Z2153,Z2153⟩,⟨(R u44 Z3081 44),(R Z6672 u122 122),(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨Z500,Z4747,Z500,Z500⟩,⟨(R u90 Z1433 90),(R (R Z5395 u22 22) u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2364,Z6188,Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R Z6989 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z713,(R Z4924 u84 84),Z713,Z713⟩,⟨Z1765,(R Z5789 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2536 113),(R Z6323 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3517,(R Z7235 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R Z7630 u116 116),(R u65 Z126 65)⟩,⟨Z973,(R Z5162 u102 102),Z973,Z973⟩,⟨Z2044,Z5874,Z2044,Z2044⟩,⟨(R u127 Z2850 127),Z6564,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4242 u84 84),(R (R Z7850 u116 116) u122 122),(R u79 Z346 79)⟩,⟨(R u90 Z1317 90),(R Z5301 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2230,Z6088,Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R Z6712 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4787 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1504,(R (R Z5414 u22 22) u86 86),Z1504,Z1504⟩,⟨Z2390,Z6218,Z2390,Z2390⟩,⟨(R u127 Z3295 127),Z7037,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4945 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z5805 u102 102),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2573 113),(R Z6423 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3595,Z7279,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,Z7343,(R u1 Z18 1)⟩,⟨(R u15 Z765 15),(R Z5027 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1919 u102 102),Z5825,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2700,(R Z6481 u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z199 1),Z3817,(R Z7685 u116 116),(R u1 Z199 1)⟩,⟨(R Z1048 u22 22),(R (R (R Z5196 u22 22) u84 84) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2112,Z6000,Z2112,Z2112⟩,⟨(R u49 Z2921 49),Z6607,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4596 u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1369,(R (R Z5348 u22 22) u86 86),Z1369,Z1369⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6128,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3217,(R (R Z6882 u116 116) u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z621 15),Z4877,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5656,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2478,Z6254,Z2478,Z2478⟩,⟨Z3373,(R (R Z7155 u104 104) u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,(R (R Z7382 u104 104) u122 122),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5047,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1937,Z5842,Z1937,Z1937⟩,⟨Z2767,Z6520,Z2767,Z2767⟩⟩,⟨⟨Z262,Z3874,(R (R Z7731 u116 116) u122 122),Z262⟩,⟨(R Z1180 u88 88),(R Z5243 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2140 44),Z6034,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3025 63),(R Z6648 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4682,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1411,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1411,Z1411⟩,⟨Z2350,(R Z6160 u116 116),Z2350,Z2350⟩,⟨(R u127 Z3250 127),Z6936,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,Z4898,Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5728,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6284 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,Z7190,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R (R Z7471 u104 104) u116 116),(R u65 Z71 65)⟩,⟨Z926,(R (R Z5084 u22 22) u86 86),Z926,Z926⟩,⟨Z2016,Z5860,Z2016,Z2016⟩,⟨(R u63 Z2811 63),(R Z6543 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4037,(R Z7815 u116 116),(R u15 Z309 15)⟩,⟨Z1235,(R Z5288 u84 84),Z1235,Z1235⟩,⟨Z2167,Z6063,Z2167,Z2167⟩,⟨Z3086,Z6696,Z3086,Z3086⟩⟩,⟨⟨Z507,Z4762,Z507,Z507⟩,⟨Z1447,(R (R Z5399 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2369,Z6195,Z2369,Z2369⟩,⟨(R u63 Z3267 63),Z6999,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z717,(R Z4929 u84 84),Z717,Z717⟩,⟨(R Z1787 u36 36),(R Z5793 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2540 113),Z6336,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3551,(R Z7245 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z141,Z3767,Z7641,Z141⟩,⟨(R u24 Z977 24),Z5167,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2051 u36 36),Z5938,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2860,Z6571,Z2860,Z2860⟩⟩,⟨⟨Z366,(R (R Z4270 u22 22) u86 86),Z366,Z366⟩,⟨(R u90 Z1325 90),(R Z5308 u84 84),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2240 u108 108),Z6095,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),Z6748,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4792 u22 22) u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1530,Z5432,Z1530,Z1530⟩,⟨Z2397,(R Z6223 u116 116),Z2397,Z2397⟩,⟨(R u127 Z3299 127),Z7049,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4949 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R Z5809 u102 102),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨Z2594,(R Z6440 u116 116),Z2594,Z2594⟩,⟨Z3615,Z7288,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R Z7352 u122 122),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),Z5032,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1925,Z5829,Z1925,Z1925⟩,⟨(R u49 Z2707 49),Z6487,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3830,(R Z7690 u104 104),(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5201 u22 22) u84 84) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2121,Z6008,Z2121,Z2121⟩,⟨(R u113 Z2952 113),(R Z6620 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4611 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1388,(R (R Z5359 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2319,Z6136,Z2319,Z2319⟩,⟨(R Z3225 u122 122),Z6905,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z646 79),Z4881,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1644,Z5694,Z1644,Z1644⟩,⟨(R Z2504 u104 104),Z6260,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3380,Z7173,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3703,Z7393,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5053,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1941,Z5846,Z1941,Z1941⟩,⟨(R Z2777 u22 22),Z6525,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R Z272 u22 22),Z3880,Z7746,(R Z272 u22 22)⟩,⟨(R u24 Z1189 24),(R (R Z5259 u84 84) u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2145,Z6040,Z2145,Z2145⟩,⟨(R u127 Z3050 127),Z6660,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z486,Z4704,Z486,Z486⟩,⟨(R Z1415 u26 26),(R (R (R Z5386 u22 22) u86 86) u102 102),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2354,(R Z6168 u122 122),Z2354,Z2354⟩,⟨(R u127 Z3254 127),Z6974,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z695,(R (R Z4905 u22 22) u86 86),Z695,Z695⟩,⟨(R Z1734 u36 36),Z5732,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2528 113),(R Z6292 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3488,Z7198,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3746,(R (R Z7487 u116 116) u122 122),(R u1 Z100 1)⟩,⟨Z960,Z5131,Z960,Z960⟩,⟨(R Z2028 u104 104),Z5864,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2826 63),Z6555,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4060 u22 22) u86 86),(R (R Z7827 u104 104) u116 116),(R u79 Z328 79)⟩,⟨(R u90 Z1264 90),(R Z5293 u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6071,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z6703 u116 116),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4775 u84 84) u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1470,(R (R Z5404 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2375,Z6202,Z2375,Z2375⟩,⟨(R u63 Z3271 63),Z7014,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z721,(R Z4934 u84 84),Z721,Z721⟩,⟨(R u100 Z1797 100),(R Z5797 u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2544 49),(R Z6346 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3561,(R Z7250 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3774,(R Z7649 u116 116),(R Z165 u36 36)⟩,⟨(R u24 Z981 24),Z5175,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z2056 u36 36),Z5959,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u24 Z2874 24),Z6579,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z380,(R (R Z4300 u22 22) u86 86),Z380,Z380⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z5312 u84 84),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u44 Z2246 44),(R Z6100 u122 122),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3164 127),Z6762,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z602,(R (R Z4797 u22 22) u86 86),Z602,Z602⟩,⟨(R u90 Z1538 90),(R Z5478 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2401,Z6228,Z2401,Z2401⟩,⟨Z3318,Z7058,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z752 79),Z4960,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1879,(R Z5813 u102 102),Z1879,Z1879⟩,⟨(R u49 Z2610 49),(R Z6448 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3620,Z7297,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R Z7331 u122 122),(R u1 Z5 1)⟩,⟨Z758,Z5010,Z758,Z758⟩,⟨Z1894,Z5818,Z1894,Z1894⟩,⟨(R u113 Z2636 113),Z6456,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z178,Z3799,(R Z7667 u104 104),Z178⟩,⟨Z986,Z5185,Z986,Z986⟩,⟨Z2096,Z5968,Z2096,Z2096⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6592 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4306 u22 22) u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1341,(R (R Z5319 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u44 Z2255 44),Z6108,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3195,Z6827,Z3195,Z3195⟩⟩,⟨⟨(R Z613 u108 108),Z4853,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5606,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6236,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,(R Z7079 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,(R Z7361 u122 122),(R u65 Z30 65)⟩,⟨(R u79 Z790 79),Z5038,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1930,Z5835,Z1930,Z1930⟩,⟨(R u113 Z2733 113),Z6495,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,Z7708,(R u65 Z232 65)⟩,⟨(R u24 Z1132 24),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2133,Z6023,Z2133,Z2133⟩,⟨Z2971,(R Z6631 u104 104),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z449 65),Z4636,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,(R (R Z5366 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2342,Z6146,Z2342,Z2342⟩,⟨(R u63 Z3235 63),Z6915,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4889,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1657 u88 88),(R Z5717 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2514 49),(R Z6268 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,Z7180,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3727,(R Z7441 u116 116),(R u65 Z64 65)⟩,⟨(R Z888 u26 26),(R Z5070 u84 84),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1950,Z5853,Z1950,Z1950⟩,⟨(R Z2800 u102 102),(R Z6531 u122 122),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z3885,(R Z7766 u116 116),(R Z295 u102 102)⟩,⟨(R u24 Z1200 24),(R (R Z5278 u84 84) u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u44 Z2150 44),Z6052,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3063 127),Z6668,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z496,(R (R Z4735 u22 22) u86 86),Z496,Z496⟩,⟨Z1427,(R (R Z5392 u22 22) u86 86),Z1427,Z1427⟩,⟨Z2361,Z6182,Z2361,Z2361⟩,⟨(R u127 Z3259 127),(R Z6981 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z706,Z4919,Z706,Z706⟩,⟨(R u100 Z1753 100),Z5743,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2533 113),Z6311,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3496,Z7228,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R Z7594 u116 116),(R u65 Z116 65)⟩,⟨Z969,(R Z5159 u102 102),Z969,Z969⟩,⟨Z2038,Z5870,Z2038,Z2038⟩,⟨(R u127 Z2846 127),(R Z6560 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4194 u84 84),(R Z7840 u116 116),(R u79 Z341 79)⟩,⟨Z1287,(R Z5298 u84 84),Z1287,Z1287⟩,⟨Z2189,Z6079,Z2189,Z2189⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z6708 u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4782 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,(R (R Z5410 u22 22) u86 86),Z1497,Z1497⟩,⟨Z2384,Z6210,Z2384,Z2384⟩,⟨(R u127 Z3292 127),(R Z7034 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4941 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1817,(R Z5802 u102 102),Z1817,Z1817⟩,⟨(R u49 Z2549 49),Z6415,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3585,Z7270,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3645,(R Z7340 u116 116),(R u1 Z9 1)⟩,⟨(R u15 Z762 15),(R Z5024 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1912,Z5822,Z1912,Z1912⟩,⟨(R Z2670 u36 36),Z6470,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z188 u84 84),Z3813,(R (R Z7672 u104 104) u122 122),(R Z188 u84 84)⟩,⟨Z990,Z5190,Z990,Z990⟩,⟨Z2108,Z5991,Z2108,Z2108⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6600 u122 122),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z408 1),Z4542,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1362,(R (R Z5325 u22 22) u86 86),Z1362,Z1362⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6122,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3201,(R Z6836 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R Z617 u108 108),(R Z4873 u102 102),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5643,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2454,Z6248,Z2454,Z2454⟩,⟨Z3357,(R Z7125 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3691,(R Z7376 u122 122),(R u1 Z36 1)⟩,⟨(R u79 Z794 79),Z5043,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1934,Z5839,Z1934,Z1934⟩,⟨(R u113 Z2745 113),(R Z6507 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,(R Z7716 u104 104),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),(R Z5219 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2137 44),Z6030,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2989 u26 26),(R (R Z6643 u104 104) u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z459,Z4658,Z459,Z459⟩,⟨Z1402,(R (R Z5370 u22 22) u86 86),Z1402,Z1402⟩,⟨Z2347,Z6156,Z2347,Z2347⟩,⟨(R u63 Z3247 63),(R Z6929 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z677,Z4893,Z677,Z677⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5725,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),Z6280,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,(R Z7185 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,Z7451,(R u65 Z68 65)⟩,⟨Z917,(R (R Z5077 u22 22) u86 86),Z917,Z917⟩,⟨Z2001,Z5857,Z2001,Z2001⟩,⟨(R (R Z2804 u86 86) u102 102),Z6539,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4022,(R Z7799 u104 104),(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z5283 u84 84) u102 102),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2154,Z6059,Z2154,Z2154⟩,⟨Z3082,(R Z6691 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u90 Z501 90),Z4748,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1436 90),(R (R Z5396 u22 22) u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2366,Z6190,Z2366,Z2366⟩,⟨Z3264,Z6993,Z3264,Z3264⟩⟩,⟨⟨Z714,(R Z4925 u84 84),Z714,Z714⟩,⟨Z1782,(R Z5790 u102 102),Z1782,Z1782⟩,⟨(R u113 Z2537 113),(R Z6324 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3521,Z7236,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R (R Z7631 u116 116) u122 122),(R u65 Z127 65)⟩,⟨Z974,(R Z5163 u102 102),Z974,Z974⟩,⟨Z2045,Z5879,Z2045,Z2045⟩,⟨(R u127 Z2852 127),(R Z6566 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z353,(R (R Z4254 u22 22) u86 86),(R (R Z7852 u116 116) u122 122),Z353⟩,⟨(R u90 Z1319 90),(R Z5303 u84 84),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2236 u108 108),(R Z6091 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),Z6713,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z565,(R (R Z4788 u22 22) u86 86),Z565,Z565⟩,⟨Z1510,(R (R Z5415 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2393,Z6219,Z2393,Z2393⟩,⟨(R u127 Z3296 127),Z7038,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4946 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5806 u102 102),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u113 Z2574 113),(R Z6424 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3596,(R Z7280 u116 116),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R Z7346 u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z766 15),(R Z5028 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1920 u102 102),Z5826,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2701 49),(R Z6482 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,(R (R Z7686 u116 116) u122 122),(R u1 Z200 1)⟩,⟨Z1063,(R (R (R Z5197 u22 22) u84 84) u86 86),Z1063,Z1063⟩,⟨Z2113,(R Z6003 u104 104),Z2113,Z2113⟩,⟨(R u49 Z2927 49),Z6608,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4598 u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1375,(R (R Z5349 u22 22) u86 86),Z1375,Z1375⟩,⟨Z2295,Z6131,Z2295,Z2295⟩,⟨Z3218,Z6884,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z622 15),Z4878,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u24 Z1617 24),Z5659,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6255,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3375,(R Z7156 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,(R Z7385 u116 116),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5049,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1938,Z5843,Z1938,Z1938⟩,⟨Z2774,(R Z6521 u116 116),Z2774,Z2774⟩⟩,⟨⟨(R Z268 u22 22),Z3875,(R Z7732 u122 122),(R Z268 u22 22)⟩,⟨Z1181,(R Z5244 u84 84),Z1181,Z1181⟩,⟨Z2141,Z6035,Z2141,Z2141⟩,⟨(R u63 Z3036 63),(R (R Z6651 u104 104) u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4685,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1412,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1412,Z1412⟩,⟨Z2351,Z6163,Z2351,Z2351⟩,⟨(R u127 Z3251 127),(R Z6939 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z691,Z4899,Z691,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5729,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),Z6286,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3462,Z7192,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3741,(R Z7472 u104 104),Z88⟩,⟨Z937,(R (R Z5085 u22 22) u86 86),Z937,Z937⟩,⟨(R Z2024 u104 104),Z5861,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z2814 63),(R Z6544 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4038,(R (R Z7816 u116 116) u122 122),(R u15 Z315 15)⟩,⟨(R Z1259 u26 26),(R Z5289 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2169,Z6064,Z2169,Z2169⟩,⟨(R u44 Z3087 44),(R Z6699 u122 122),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z512,(R (R (R Z4768 u22 22) u84 84) u86 86),Z512,Z512⟩,⟨Z1452,(R (R Z5400 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2370,Z6196,Z2370,Z2370⟩,⟨(R u63 Z3268 63),(R Z7000 u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z718,(R Z4930 u84 84),Z718,Z718⟩,⟨(R Z1788 u36 36),(R Z5794 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2541,(R Z6340 u116 116),Z2541,Z2541⟩,⟨Z3553,Z7246,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z158,Z3769,(R Z7642 u122 122),Z158⟩,⟨Z978,Z5170,Z978,Z978⟩,⟨(R Z2052 u36 36),Z5947,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2870,Z6572,Z2870,Z2870⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4272 u22 22) u86 86),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 Z1326 90),(R Z5309 u84 84),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2241,Z6096,Z2241,Z2241⟩,⟨(R u127 Z3154 127),Z6752,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z593,(R (R Z4793 u22 22) u86 86),Z593,Z593⟩,⟨(R u90 Z1532 90),Z5447,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2398 u102 102),(R Z6224 u116 116),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3300 127),(R Z7050 u116 116),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4950 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,(R Z5810 u102 102),Z1871,Z1871⟩,⟨(R u49 Z2596 49),Z6443,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3616,(R Z7290 u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,Z7354,(R u65 Z25 65)⟩,⟨(R u79 Z786 79),Z5033,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1926,Z5830,Z1926,Z1926⟩,⟨(R u49 Z2719 49),Z6488,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3831,Z7693,(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5202 u22 22) u84 84) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2122,Z6015,Z2122,Z2122⟩,⟨(R u113 Z2958 113),Z6623,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4617 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,(R (R Z5360 u22 22) u86 86),Z1389,Z1389⟩,⟨Z2326,Z6139,Z2326,Z2326⟩,⟨(R Z3226 u122 122),Z6907,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4882,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1653 u88 88),Z5700,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6262,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3395,Z7175,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3704,(R Z7395 u116 116),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5054,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1942,Z5847,Z1942,Z1942⟩,⟨(R Z2778 u22 22),Z6526,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R Z273 u22 22),Z3881,(R Z7750 u104 104),(R Z273 u22 22)⟩,⟨(R u24 Z1190 24),(R Z5264 u84 84),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2146,Z6042,Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R Z6662 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4710,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1421 90),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2355,Z6170,Z2355,Z2355⟩,⟨(R u127 Z3255 127),(R Z6975 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z697,(R Z4912 u102 102),Z697,Z697⟩,⟨(R Z1735 u36 36),Z5735,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2529 113),Z6306,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3489,(R Z7199 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3747,(R Z7488 u122 122),(R u1 Z101 1)⟩,⟨(R Z964 u84 84),Z5134,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2029,Z5865,Z2029,Z2029⟩,⟨(R u127 Z2834 127),Z6556,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4116,(R Z7828 u104 104),(R u79 Z331 79)⟩,⟨(R u90 Z1265 90),(R Z5294 u84 84),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6072,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6704 u116 116),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4776 u84 84),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1471,(R (R Z5405 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2377,Z6203,Z2377,Z2377⟩,⟨(R u63 Z3272 63),(R Z7018 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4935 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1798 100),(R Z5798 u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2545 49),(R Z6348 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3572,(R Z7254 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3793,Z7650,(R Z166 u36 36)⟩,⟨(R u24 Z982 24),Z5177,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2083,Z5960,Z2083,Z2083⟩,⟨(R u24 Z2875 24),Z6580,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z390,(R (R Z4301 u22 22) u86 86),Z390,Z390⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R Z5314 u22 22) u86 86),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u44 Z2248 44),Z6102,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3166 127),(R Z6763 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z603,(R (R Z4798 u22 22) u86 86),Z603,Z603⟩,⟨(R u90 Z1539 90),Z5483,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6230 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3320,(R Z7061 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z753 79),Z4980,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1885,(R Z5814 u102 102),Z1885,Z1885⟩,⟨(R u113 Z2632 113),Z6450,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3632,(R Z7306 u122 122),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,Z7333,(R u1 Z6 1)⟩,⟨(R u15 Z759 15),(R Z5021 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1896,Z5819,Z1896,Z1896⟩,⟨Z2652,Z6460,Z2652,Z2652⟩⟩,⟨⟨(R u100 Z180 100),Z3800,(R Z7669 u104 104),(R u100 Z180 100)⟩,⟨(R u24 Z987 24),Z5186,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2104,Z5980,Z2104,Z2104⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6595,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4308 u22 22) u86 86),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1343,(R (R Z5320 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u44 Z2258 44),Z6110,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3196,(R Z6828 u122 122),Z3196,Z3196⟩⟩,⟨⟨(R Z614 u108 108),(R Z4868 u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5630,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6242,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3351,(R Z7111 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R Z7370 u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z791 79),Z5039,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1931,Z5836,Z1931,Z1931⟩,⟨(R u113 Z2738 113),Z6496,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3848,(R Z7709 u116 116),(R u65 Z233 65)⟩,⟨(R u24 Z1136 24),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2134,Z6024,Z2134,Z2134⟩,⟨Z2976,(R Z6632 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z450 65),Z4638,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1399,(R (R Z5367 u22 22) u86 86),Z1399,Z1399⟩,⟨Z2343,Z6147,Z2343,Z2343⟩,⟨(R u63 Z3237 63),(R Z6916 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4890,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5721 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2515 49),Z6270,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,(R Z7181 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,Z7445,(R u65 Z65 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5071 u84 84),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1977,Z5854,Z1977,Z1977⟩,⟨(R Z2801 u86 86),(R Z6532 u122 122),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3886,(R (R Z7767 u116 116) u122 122),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1201 24),(R (R Z5279 u84 84) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u44 Z2151 44),Z6054,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3071,(R Z6670 u122 122),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z497 90),(R Z4742 u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1430,(R (R Z5393 u22 22) u86 86),Z1430,Z1430⟩,⟨Z2362,Z6184,Z2362,Z2362⟩,⟨(R u127 Z3260 127),Z6982,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z708,(R (R (R Z4921 u22 22) u84 84) u86 86),Z708,Z708⟩,⟨(R u100 Z1754 100),Z5747,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2534 113),Z6312,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3498,(R Z7231 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R (R Z7615 u104 104) u116 116),(R u65 Z117 65)⟩,⟨(R u24 Z971 24),(R Z5160 u102 102),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2039,Z5871,Z2039,Z2039⟩,⟨(R u127 Z2847 127),Z6562,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4210 u84 84),(R (R Z7841 u116 116) u122 122),(R u79 Z343 79)⟩,⟨(R u90 Z1315 90),(R Z5299 u84 84),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2191 44),Z6080,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3124,(R Z6710 u122 122),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4784 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,(R (R Z5412 u22 22) u86 86),Z1500,Z1500⟩,⟨Z2386,Z6211,Z2386,Z2386⟩,⟨(R u127 Z3293 127),(R (R Z7035 u116 116) u122 122),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4943 u22 22) u86 86) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1848 100),(R Z5803 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2550 49),Z6416,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3589,(R (R Z7275 u104 104) u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z7341,(R u1 Z12 1)⟩,⟨(R u15 Z763 15),(R Z5025 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1917,Z5823,Z1917,Z1917⟩,⟨(R Z2671 u36 36),Z6472,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z194,Z3814,(R Z7675 u116 116),Z194⟩,⟨Z1023,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1023,Z1023⟩,⟨Z2109,Z5992,Z2109,Z2109⟩,⟨Z2912,(R Z6603 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z414 1),(R Z4590 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1364,(R (R Z5326 u22 22) u86 86),Z1364,Z1364⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6124,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3211,(R (R Z6866 u104 104) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z618,(R Z4874 u102 102),Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5645,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u44 Z2465 44),Z6250,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3359,Z7126,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3692,(R (R Z7380 u104 104) u116 116),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5044,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1935,Z5840,Z1935,Z1935⟩,⟨Z2753,Z6510,Z2753,Z2753⟩⟩,⟨⟨Z244,Z3866,(R Z7727 u116 116),Z244⟩,⟨(R Z1177 u88 88),(R Z5220 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2138 44),Z6031,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2990 u26 26),(R (R Z6644 u104 104) u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z472,Z4665,Z472,Z472⟩,⟨Z1403,(R (R Z5371 u22 22) u86 86),Z1403,Z1403⟩,⟨Z2348,(R Z6158 u116 116),Z2348,Z2348⟩,⟨(R u127 Z3248 127),Z6930,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z683,Z4894,Z683,Z683⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5726,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2519 49),(R Z6282 u116 116),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3456,Z7186,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R Z7461 u104 104),(R u65 Z69 65)⟩,⟨Z922,(R (R (R Z5079 u22 22) u86 86) u102 102),Z922,Z922⟩,⟨Z2002,Z5858,Z2002,Z2002⟩,⟨(R (R Z2805 u86 86) u102 102),Z6540,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z300,Z4024,(R (R Z7800 u104 104) u116 116),Z300⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5285 u84 84),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2155,Z6060,Z2155,Z2155⟩,⟨(R u44 Z3083 44),(R Z6692 u116 116),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u90 Z504 90),Z4749,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1439,(R (R Z5397 u22 22) u86 86),Z1439,Z1439⟩,⟨Z2367,Z6192,Z2367,Z2367⟩,⟨(R u63 Z3265 63),(R Z6994 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z715,(R Z4926 u84 84),Z715,Z715⟩,⟨Z1783,(R Z5791 u102 102),Z1783,Z1783⟩,⟨(R u113 Z2538 113),Z6326,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3525,(R Z7237 u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,Z7639,(R u65 Z128 65)⟩,⟨(R u24 Z975 24),Z5165,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2046,Z5886,Z2046,Z2046⟩,⟨Z2855,(R Z6567 u122 122),Z2855,Z2855⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4262 u22 22) u86 86),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u90 Z1320 90),(R Z5304 u84 84),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2237 u108 108),(R Z6092 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),Z6714,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u44 Z580 44),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1516,(R (R Z5416 u22 22) u86 86),Z1516,Z1516⟩,⟨(R Z2395 u102 102),Z6220,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3297 127),Z7041,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4947 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5807 u102 102),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u113 Z2577 113),Z6428,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3613,Z7281,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,(R Z7350 u116 116),(R u65 Z20 65)⟩,⟨(R u15 Z767 15),Z5030,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),Z5827,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2705 49),(R Z6483 u116 116),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3828,(R Z7687 u122 122),(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2115,(R Z6004 u104 104),Z2115,Z2115⟩,⟨(R u49 Z2930 49),Z6616,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4602 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1376,(R (R Z5350 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2300,Z6132,Z2300,Z2300⟩,⟨Z3223,Z6899,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z634 15),Z4879,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u24 Z1624 24),Z5683,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6256,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3376,(R Z7170 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3699,Z7386,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5051,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1939,Z5844,Z1939,Z1939⟩,⟨(R Z2775 u22 22),(R Z6523 u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z270 u22 22),Z3878,(R Z7741 u104 104),(R Z270 u22 22)⟩,⟨(R u24 Z1187 24),(R Z5245 u84 84),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2142,Z6036,Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R (R Z6652 u104 104) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4686,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1413,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1413,Z1413⟩,⟨Z2352,Z6164,Z2352,Z2352⟩,⟨(R u127 Z3252 127),Z6944,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z693,Z4901,Z693,Z693⟩,⟨Z1712,Z5730,Z1712,Z1712⟩,⟨(R u113 Z2526 113),Z6288,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3465,(R Z7195 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3742,(R (R Z7473 u104 104) u122 122),(R u1 Z91 1)⟩,⟨Z940,(R (R Z5086 u22 22) u86 86),Z940,Z940⟩,⟨(R Z2025 u104 104),Z5862,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z2815 63),Z6547,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4039,(R (R Z7820 u104 104) u116 116),(R u15 Z318 15)⟩,⟨(R Z1260 u26 26),(R Z5290 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2171,Z6067,Z2171,Z2171⟩,⟨(R u44 Z3090 44),(R Z6700 u122 122),(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4769 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1456,(R (R Z5401 u22 22) u86 86),Z1456,Z1456⟩,⟨Z2371,Z6199,Z2371,Z2371⟩,⟨(R u63 Z3269 63),Z7007,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,(R Z4931 u84 84),Z719,Z719⟩,⟨(R Z1789 u36 36),(R Z5795 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2542 49),Z6342,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3557,(R Z7247 u122 122),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3771,Z7644,(R Z163 u36 36)⟩,⟨Z979,Z5172,Z979,Z979⟩,⟨(R Z2053 u36 36),Z5955,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2871,(R Z6575 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4290 u22 22) u86 86),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1328 90),(R Z5310 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2243 44),(R Z6098 u122 122),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3162 127),(R Z6757 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z594,(R (R Z4795 u22 22) u86 86),Z594,Z594⟩,⟨(R u90 Z1533 90),Z5457,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2399 u102 102),Z6226,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3316,Z7051,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4951 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1873,(R Z5811 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2597 49),Z6444,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3618,(R (R Z7291 u116 116) u122 122),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3679,(R Z7355 u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z787 79),Z5034,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1927,Z5831,Z1927,Z1927⟩,⟨(R u113 Z2727 113),(R Z6490 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3842,(R Z7694 u116 116),(R u65 Z225 65)⟩,⟨Z1075,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1075,Z1075⟩,⟨Z2125,Z6016,Z2125,Z2125⟩,⟨(R Z2961 u122 122),Z6624,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4620 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,(R (R Z5361 u22 22) u86 86),Z1390,Z1390⟩,⟨Z2328,Z6140,Z2328,Z2328⟩,⟨Z3227,(R Z6910 u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z648 79),Z4883,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1654 u88 88),Z5701,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2509 49),Z6264,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,Z7176,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3706,(R (R Z7396 u116 116) u122 122),(R u1 Z45 1)⟩,⟨Z864,(R (R (R Z5057 u22 22) u84 84) u86 86),Z864,Z864⟩,⟨Z1943,Z5848,Z1943,Z1943⟩,⟨(R Z2779 u22 22),Z6527,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z275,Z3882,(R (R Z7751 u104 104) u116 116),Z275⟩,⟨(R u24 Z1191 24),(R Z5265 u84 84),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u44 Z2147 44),Z6043,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3056 127),(R Z6663 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z489,Z4715,Z489,Z489⟩,⟨(R u90 Z1423 90),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2357,Z6172,Z2357,Z2357⟩,⟨(R u127 Z3256 127),Z6978,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,Z4913,Z702,Z702⟩,⟨(R Z1736 u36 36),Z5738,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2530 113),Z6308,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3491,Z7200,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3749,(R Z7575 u116 116),(R u1 Z103 1)⟩,⟨(R Z965 u84 84),Z5137,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2032,Z5867,Z2032,Z2032⟩,⟨(R u127 Z2837 127),(R Z6557 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4190 u22 22) u84 84) u86 86),(R (R Z7830 u104 104) u116 116),(R u79 Z334 79)⟩,⟨(R u90 Z1267 90),(R Z5295 u84 84),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6075 u104 104),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z6705 u116 116) u122 122),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4779 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1478,(R (R Z5406 u22 22) u86 86),Z1478,Z1478⟩,⟨Z2378,Z6204,Z2378,Z2378⟩,⟨(R u63 Z3273 63),(R (R Z7019 u104 104) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4937 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1799 100),(R Z5799 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2546 49),Z6404,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3575,Z7255,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3794,(R Z7651 u122 122),(R Z167 u36 36)⟩,⟨(R u24 Z983 24),Z5178,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2084,Z5963,Z2084,Z2084⟩,⟨(R u24 Z2878 24),Z6587,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4302 u22 22) u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5315 u22 22) u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u44 Z2249 44),Z6103,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3177,(R Z6776 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z605,(R Z4804 u102 102),Z605,Z605⟩,⟨Z1542,Z5491,Z1542,Z1542⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6231 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,(R Z7065 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),Z4989,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1886,(R Z5815 u102 102),Z1886,Z1886⟩,⟨(R u113 Z2633 113),Z6451,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3633,Z7322,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30614 ok30614)
