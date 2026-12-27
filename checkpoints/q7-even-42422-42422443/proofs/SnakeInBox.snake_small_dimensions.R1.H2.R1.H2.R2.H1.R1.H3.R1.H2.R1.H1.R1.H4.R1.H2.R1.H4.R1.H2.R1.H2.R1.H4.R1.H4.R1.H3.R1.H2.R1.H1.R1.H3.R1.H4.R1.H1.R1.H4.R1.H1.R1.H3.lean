import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s27536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 57349) (lf 57349)) (node (lf 12953329809) (lf 8855419019271705673744) (lf 12953329809) (lf 12953329809)) (node (lf 6241787973) (lf 74773166325768) (lf 6241787973) (lf 6241787973)) (node (lf 16175194347) (lf 7748515291257270468616) (lf 16175194347) (lf 16175194347))) (node (node (lf 92918464454789) (lf 963877532305375248) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633913991695749628042) (lf 1116978477548503068) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158341) (lf 945860935041040404) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 1098959680723779604) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 82209907429036952849072136) (lf 105565331415094) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12282290327) (lf 105565330669622) (lf 12282290327) (lf 12282290327)) (node (lf 139103053766813) (lf 107758515421232) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 891803990382477350) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 1080983770423492698) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231151776) (lf 119852807913544) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449944167) (lf 1044946171204460618) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 9002893916859104002108) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3260771) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 12885491736) (lf 30239724216359) (lf 30239724216359)) (node (lf 131405532717199) (lf 990896930509520904) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194345) (lf 8117234002149041668108) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476770955) (lf 13086818328) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 864791195287994408) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430036119) (lf 107758515421220) (lf 14430036119) (lf 14430036119)) (node (lf 2040041) (lf 891794095449096212) (lf 2040041) (lf 2040041))) (node (node (lf 10403094675) (lf 981891933633462330) (lf 10403094675) (lf 10403094675)) (node (lf 67624059232307) (lf 981890284366020666) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827023) (lf 891817741525762098) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 8560181054193896308774) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663781805736280076) (lf 7600761199080276983824) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125357547602052) (lf 1117005965339295822) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500755017) (lf 1099005865245966440) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277107) (lf 9002902928456405270596) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 1008919572671741976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 62127843434513) (lf 882810539720867852) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 945832893065068556) (lf 16846315731) (lf 16846315731))) (node (node (lf 86321394720901) (lf 105564056289308) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225878470707) (lf 1008898681950765096) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003542139091) (lf 105014500917286) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 846770192460890148) (lf 2072701) (lf 2072701))) (node (node (lf 10537312403) (lf 123158390112352) (lf 10537312403) (lf 10537312403)) (node (lf 173726931304476) (lf 113262583251022) (lf 173726931304476) (lf 173726931304476)) (node (lf 942183) (lf 1044940129527726140) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 882808885621522480) (lf 3211529) (lf 3211529))) (node (node (lf 8117414155484147122316) (lf 864793392700669968) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035945575395639430) (lf 1117012562409111636) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9150666052579048063144) (lf 882780298319003656) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342661) (lf 1044943972181082182) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402121) (lf 864786796436111388) (lf 128104447402121) (lf 128104447402121)) (node (lf 102157552558725185994768402) (lf 105013292859412) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114405) (lf 8560181039900245147660) (lf 16712114405) (lf 16712114405))) (node (node (lf 11745222795) (lf 1008913530189774888) (lf 11745222795) (lf 11745222795)) (node (lf 16443220147) (lf 864793394713935918) (lf 16443220147) (lf 16443220147)) (node (lf 6241869909) (lf 860285396771553322) (lf 6241869909) (lf 6241869909)) (node (lf 16980549853) (lf 1098986069003108388) (lf 16980549853) (lf 16980549853))) (node (node (lf 13745439023113) (lf 123158389325896) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980123837) (lf 1080983770222166106) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 1098986069003329604) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 990902974870536240) (lf 3490073) (lf 3490073))) (node (node (lf 1564827) (lf 1116971880478736400) (lf 1564827) (lf 1564827)) (node (lf 7181393995) (lf 105013293342740) (lf 7181393995) (lf 7181393995)) (node (lf 16846250187) (lf 801715503818473480) (lf 16846250187) (lf 16846250187)) (lf 3539279)))) (node (node (node (node (lf 548869) (lf 3473755) (lf 548869) (lf 548869)) (node (lf 319523) (lf 105563585478680) (lf 319523) (lf 319523)) (node (lf 1495245659191197764) (lf 860285394489851912) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 16040943823) (lf 8560181037701221892104) (lf 16040943823) (lf 16040943823))) (node (node (lf 92368171745412) (lf 1080953530431176720) (lf 92368171745412) (lf 92368171745412)) (node (lf 1548429) (lf 8265069172313467502620) (lf 1548429) (lf 1548429)) (node (lf 51132995510293) (lf 1044940126843371540) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693423836756623464) (lf 9002758786880050085908) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 720655664502898824) (lf 927848737836482614) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499305) (lf 981890284097585206) (lf 1499305) (lf 1499305)) (node (lf 1135030266232520860) (lf 12818448432) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958079) (lf 1044926379994775590) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 1080987068958376032) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 981902372551442504) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 120952655151184) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 909830484191166524) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 123158187999256) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1071978770998050958) (lf 1098983321566609416) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986913395) (lf 882782497342259212) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476885643) (lf 13086916632) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664227982) (lf 864793394311282728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16644833494) (lf 111057050353700) (lf 16644833494) (lf 16644833494)) (node (lf 8389615675) (lf 8560235087493820203028) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 12885491779) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 1135012671696896058) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695200) (lf 990896933328093234) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952545) (lf 990883183661285414) (lf 17248952545) (lf 17248952545))) (node (node (lf 121508719730843) (lf 6715371526736136437776) (lf 121508719730843) (lf 121508719730843)) (node (lf 43435608825863) (lf 9150548944137946316878) (lf 43435608825863) (lf 43435608825863)) (node (lf 66528037642281) (lf 6936606350433440595976) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506487) (lf 8560199085085080240196) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 1117012562409111576) (lf 26940786663461) (lf 26940786663461)) (node (lf 7584096337) (lf 909804096918732812) (lf 7584096337) (lf 7584096337)) (node (lf 2007157) (lf 846753701128798220) (lf 2007157) (lf 2007157))) (node (node (lf 702640716170477700) (lf 1008913529384468508) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550856883) (lf 8043708250025619996712) (lf 12550856883) (lf 12550856883)) (node (lf 138003542139035) (lf 882796792805621798) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020102025499227619420) (lf 111055640854564) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1677910035) (lf 136352529645688) (lf 1677910035) (lf 1677910035)) (node (lf 12953559227) (lf 1080977173152399438) (lf 12953559227) (lf 12953559227)) (node (lf 1925349) (lf 891820484734795844) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 990895278289027120) (lf 3293453) (lf 3293453))) (node (node (lf 778273) (lf 105562780631056) (lf 778273) (lf 778273)) (node (lf 40136939708425) (lf 8265123247394833252438) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621449384) (lf 1044909887320260616) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3293511) (lf 990902974870585418) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208417415) (lf 878287698908119056) (lf 11208417415) (lf 11208417415)) (node (lf 32438747488267) (lf 105563585839132) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605361377491) (lf 105013292957716) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 8117477196528920117260) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 1134999476013858856) (lf 13892968591) (lf 13892968591)) (node (lf 2007189) (lf 927847088032170030) (lf 2007189) (lf 2007189)) (node (lf 6510321749) (lf 891817740988891178) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345000124) (lf 1044946171204288548) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1261025489527685140) (lf 1008919579315667022) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 16980091037) (lf 1117015865776078944) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 945864786217418822) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 127550328799280) (lf 3440925) (lf 3440925))) (node (node (lf 1564815) (lf 8265069165716397735952) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 105015306608690) (lf 129207314800843) (lf 129207314800843)) (node (lf 2072811) (lf 909801896485978120) (lf 2072811) (lf 2072811)) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 105564390883352) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 882810539452432392) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 1044909887320621064) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885787659) (lf 107212852920344) (lf 2885787659) (lf 2885787659)) (node (lf 26941189349391) (lf 1134992876326518812) (lf 26941189349391) (lf 26941189349391)) (node (lf 12544308438262509764628) (lf 105014500835364) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130793) (lf 990873288056373268) (lf 16712130793) (lf 16712130793))) (node (node (lf 87970662154376) (lf 1080971125167358006) (lf 87970662154376) (lf 87970662154376)) (node (lf 1581225) (lf 1135012671428460598) (lf 1581225) (lf 1581225)) (node (lf 1826911) (lf 120959097602096) (lf 1826911) (lf 1826911)) (node (lf 8658067569) (lf 7305757421183091310630) (lf 8658067569) (lf 8658067569))) (node (node (lf 15944730714125) (lf 1135030264486920288) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 1008926169741606984) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 990907379560972370) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 990895278289190972) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3441009) (lf 872488965) (lf 872488965)) (node (lf 96218610196615) (lf 113254932742168) (lf 96218610196615) (lf 96218610196615)) (node (lf 6510223439) (lf 105012755988492) (lf 6510223439) (lf 6510223439)) (node (lf 7986896947) (lf 747674507178983436) (lf 7986896947) (lf 7986896947))) (node (node (lf 1155085) (lf 123156241842200) (lf 1155085) (lf 1155085)) (node (lf 62125695688721) (lf 105564391243816) (lf 62125695688721) (lf 62125695688721)) (node (lf 16644833494) (lf 115455096930340) (lf 16644833494) (lf 16644833494)) (node (lf 16980599003) (lf 91262686642212) (lf 16980599003) (lf 16980599003))) (node (node (lf 7748434236364146507923) (lf 12886237268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260044443) (lf 113262583201864) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101304993) (lf 882808887433527356) (lf 15101304993) (lf 15101304993)) (node (lf 3187075) (lf 93463857463338) (lf 3187075) (lf 3187075))) (node (node (lf 121508719763613) (lf 8264898028930557345808) (lf 121508719763613) (lf 121508719763613)) (node (lf 98531217821732469624815622) (lf 9150566958536455831630) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 666607514057605128) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506491) (lf 1098986069003206724) (lf 3506491) (lf 3506491)))) (node (node (node (lf 882786900221427845) (lf 3375485) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57727649128487) (lf 756690504137375772) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750363153) (lf 945860934504169484) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724936103172250681428) (lf 882782498147827724) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5301739535) (lf 783718705078321192) (lf 5301739535) (lf 5301739535)) (node (lf 16308986035) (lf 1080956277062533160) (lf 16308986035) (lf 16308986035)) (node (lf 8191345281055680184474) (lf 945860936248999974) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025498824769596) (lf 882808885621522468) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 5838659603) (lf 138551552901244) (lf 5838659603) (lf 5838659603)) (node (lf 16980091067) (lf 123158187999316) (lf 16980091067) (lf 16980091067)) (node (lf 1925351) (lf 107758515519556) (lf 1925351) (lf 1925351)) (node (lf 3522833) (lf 107757508788272) (lf 3522833) (lf 3522833))) (node (node (lf 86441664369572614215221262) (lf 1080969473349779472) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729796874309) (lf 9150593984532266614870) (lf 57729796874309) (lf 57729796874309)) (node (lf 8255266859) (lf 7305658325498614562824) (lf 8255266859) (lf 8255266859)) (node (lf 3375437) (lf 1044950569250865232) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1122313) (lf 878304191582781456) (lf 1122313) (lf 1122313)) (node (lf 10994736874783047434250) (lf 1080969474155085852) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089990970954113218) (lf 882810540257738772) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 1044912086343876620) (lf 16712130775) (lf 16712130775))) (node (node (lf 26939175854089) (lf 107215270035502) (lf 26939175854089) (lf 26939175854089)) (node (lf 30239992635415) (lf 1116998272382074926) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510321693) (lf 990896932791222314) (lf 6510321693) (lf 6510321693)) (node (lf 974943) (lf 1098993765584617508) (lf 974943) (lf 974943))) (node (node (lf 1269787) (lf 123156241842260) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 1135043458425127032) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 1044943972181205062) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 882803388868755506) (lf 3359007) (lf 3359007))) (node (node (lf 2214830097) (lf 981863889644453904) (lf 2214830097) (lf 2214830097)) (node (lf 1053955576127045770) (lf 115461539487826) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2072805) (lf 8560090965708674318344) (lf 2072805) (lf 2072805)) (lf 3277139)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 10773348921001831055364) (lf 1116985074618007576) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929465358) (lf 909832137216704520) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323209296) (lf 9003056017858387312648) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5033517067) (lf 107214866432024) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943850287122137102) (lf 6862972514117985091624) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134471) (lf 105015306240036) (lf 14430134471) (lf 14430134471)) (node (lf 16712114409) (lf 7748515297854340235284) (lf 16712114409) (lf 16712114409))) (node (node (lf 5570207763) (lf 105565599850554) (lf 5570207763) (lf 5570207763)) (node (lf 136352328237224) (lf 105565599105082) (lf 136352328237224) (lf 136352328237224)) (node (lf 778319) (lf 134148203995184) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 7748515307749944885286) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569877) (lf 105562780139536) (lf 51131384569877) (lf 51131384569877)) (node (lf 15302435010) (lf 1080987063388209224) (lf 15302435010) (lf 15302435010)) (node (lf 16577781927) (lf 1098993770618060882) (lf 16577781927) (lf 16577781927)) (node (lf 3244337) (lf 9003002003250161090620) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3539313) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 138546787188760) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434569) (lf 105012756086796) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662547) (lf 8560036924712169029644) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887580933094851559428) (lf 138551552344088) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11216124826914795094032) (lf 1135012670488936488) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 50033349713947) (lf 127550328922148) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846250203) (lf 91264834125860) (lf 16846250203) (lf 16846250203))) (node (node (lf 46731190542357) (lf 117660831973462) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150619963546) (lf 123158187999304) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 103360469008444) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 945849385739747370) (lf 3293443) (lf 3293443))) (node (node (lf 6936696433977169445004) (lf 864786795630805008) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127007486173319) (lf 1008923970718318676) (lf 127007486173319) (lf 127007486173319)) (node (lf 132506789404841) (lf 9002677715489687502856) (lf 132506789404841) (lf 132506789404841)) (node (lf 3547567) (lf 9003002007648207601732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 8264898035527627112476) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728595) (lf 1044940126306500620) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 9002893890470824935436) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956875) (lf 927848736896958504) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 9150593959243499175976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 1098983323579875366) (lf 1810525) (lf 1810525)) (node (lf 16980598973) (lf 909834881834975268) (lf 16980598973) (lf 16980598973))) (node (node (lf 12282159239) (lf 13086916680) (lf 12282159239) (lf 12282159239)) (node (lf 1581245) (lf 1008923977160851542) (lf 1581245) (lf 1581245)) (node (lf 1990891) (lf 990899676537126980) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 1098986069003108400) (lf 3326229) (lf 3326229))) (node (node (lf 1564833) (lf 79170474934288) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 9150593986731289870426) (lf 1663051) (lf 1663051)) (node (lf 1925323) (lf 765686706665242632) (lf 1925323) (lf 1925323)) (node (lf 3408207) (lf 9003002015344788996178) (lf 3408207) (lf 3408207)))) (node (node (node (lf 40134926082057) (lf 107212047974416) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772016811) (lf 85767544700956) (lf 15772016811) (lf 15772016811)) (node (lf 8929206034056095482002) (lf 909832138022010900) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 882786895388770324) (lf 16577781943) (lf 16577781943))) (node (node (lf 44533509398537) (lf 1116988376039227438) (lf 44533509398537) (lf 44533509398537)) (node (lf 11437512784544503480342) (lf 1135002771931168814) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 68725718556701) (lf 105015306240048) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 8117333095634495160358) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 1008923977362178134) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 1008919572671742024) (lf 1564855) (lf 1564855)) (node (lf 2007269) (lf 111057050402890) (lf 2007269) (lf 2007269)) (node (lf 3490079) (lf 7453367414664683094076) (lf 3490079) (lf 3490079))) (node (node (lf 6509830161) (lf 8265105194513416765456) (lf 6509830161) (lf 6509830161)) (node (lf 5436432397) (lf 630578720997998600) (lf 5436432397) (lf 5436432397)) (node (lf 7584211023) (lf 8117414143935113560072) (lf 7584211023) (lf 7584211023)) (lf 3490133))))) (node (node (node (node (node (lf 90117) (lf 3539287) (lf 90117) (lf 90117)) (node (lf 15100813457) (lf 9150566924451595370512) (lf 15100813457) (lf 15100813457)) (node (lf 5436383245) (lf 860278797419986952) (lf 5436383245) (lf 5436383245)) (node (lf 16175194343) (lf 8560172030501967134728) (lf 16175194343) (lf 16175194343))) (node (node (lf 756683911430455428) (lf 981891930814890000) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12684976269) (lf 1134992876326420508) (lf 12684976269) (lf 12684976269)) (node (lf 46734814781461) (lf 945837291984273428) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926621122665) (lf 747678905225494548) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 79724190736521) (lf 105565330628662) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577388711) (lf 927847088569040950) (lf 16577388711) (lf 16577388711)) (node (lf 139103322218653) (lf 108864469516336) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 909818389160394790) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 1117012562409111587) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 123151745450056) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 1098989367538212938) (lf 7986815079) (lf 7986815079)) (node (lf 3260709) (lf 891816085681651772) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (node (lf 30239724199943) (lf 113262583201816) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405532684431) (lf 990866691188293640) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248952553) (lf 9002677717688710758412) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624254603) (lf 113260637044760) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 819747495990444072) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577650839) (lf 108864469516324) (lf 16577650839) (lf 16577650839)) (node (lf 2056315) (lf 8560181044298291658772) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 1008913531397734458) (lf 12013707411) (lf 12013707411)) (node (lf 33539064422427) (lf 1008911882130292794) (lf 33539064422427) (lf 33539064422427)) (node (lf 1843297) (lf 105015306485810) (lf 1843297) (lf 1843297)) (node (lf 17249018097) (lf 909818389563260966) (lf 17249018097) (lf 17249018097))) (node (node (lf 86322065875085) (lf 7895909104260166680592) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 8043744299713359953998) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 1099005860212703327) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326259) (lf 909834882237677636) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 119852807913496) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6510223433) (lf 882782499154460684) (lf 6510223433) (lf 6510223433)) (node (lf 16846315699) (lf 990868890009862156) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940485) (lf 107215269888028) (lf 9731940485) (lf 9731940485)) (node (lf 11289920815357227327522) (lf 1080956277062434856) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 121510733439131) (lf 860285396503117862) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084797) (lf 97859890708516) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10537312389) (lf 131954281570416) (lf 10537312389) (lf 10537312389)) (node (lf 173731159187514) (lf 963883582840553550) (lf 173731159187514) (lf 173731159187514)) (node (lf 942187) (lf 1098983325056270396) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 891816085010481200) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615890572) (lf 8855274904083629555728) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8486466157489704943750) (lf 1080987063388209236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110461608) (lf 891787497707962376) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162439) (lf 1098987168514834502) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (node (lf 15637749897) (lf 783712102706954268) (lf 15637749897) (lf 15637749897)) (node (lf 102158438002440724053245970) (lf 81370236092436) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 9002902897670079692812) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706443) (lf 1080956280485314600) (lf 13892706443) (lf 13892706443)) (node (lf 16443138197) (lf 7600896323561772761134) (lf 16443138197) (lf 16443138197)) (node (lf 8389369947) (lf 860290894329774122) (lf 8389369947) (lf 8389369947)) (node (lf 16980549821) (lf 108857020432420) (lf 16980549821) (lf 16980549821))) (node (node (lf 18143619751945) (lf 136350381572168) (lf 18143619751945) (lf 18143619751945)) (node (lf 139101174472861) (lf 1117012567241195610) (lf 139101174472861) (lf 139101174472861)) (node (lf 8929278100447367282850) (lf 909835989198389318) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522841) (lf 1044946171204288560) (lf 3522841) (lf 3522841))) (node (node (lf 1826971) (lf 1134986279256653840) (lf 1826971) (lf 1826971)) (node (lf 6107521035) (lf 12818571300) (lf 6107521035) (lf 6107521035)) (node (lf 15772246187) (lf 846751500763267080) (lf 15772246187) (lf 15772246187)) (lf 3211601)))) (node (node (node (node (lf 155655) (lf 3490139) (lf 155655) (lf 155655)) (node (lf 352291) (lf 927827290380009496) (lf 352291) (lf 352291)) (node (lf 12249052440094292082700) (lf 801715506838388744) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16040943791) (lf 909801896888844296) (lf 16040943791) (lf 16040943791))) (node (node (lf 92368641532038) (lf 1080971122617221136) (lf 92368641532038) (lf 92368641532038)) (node (lf 12617859212) (lf 8855364982673246896156) (lf 12617859212) (lf 12617859212)) (node (lf 64327672045589) (lf 1044916484390510612) (lf 64327672045589) (lf 64327672045589)) (node (lf 1693423836756607080) (lf 882786895388868628) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 79724123619464) (lf 100066497560630) (lf 79724123619464) (lf 79724123619464)) (node (lf 2039991) (lf 1008911881861857334) (lf 2039991) (lf 2039991)) (node (lf 1135030266232520860) (lf 6375997488) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445859000902036996286) (lf 1098969576328527910) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 1117015863829921888) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 1008923970718318664) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 127550328922192) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 8117477222917199183932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 131954281152536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998018190) (lf 1098953083654496264) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255348851) (lf 909804095509135372) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624369291) (lf 117658683621400) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 9150422822457658785832) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1835222) (lf 12818448420) (lf 1835222) (lf 1835222)) (node (lf 8255135803) (lf 9002956945263654748180) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 13087801416) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 8265069188806141919290) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095471648) (lf 1044940128856637490) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952513) (lf 1044926379995037734) (lf 17248952513) (lf 17248952513))) (node (node (lf 88521223348365) (lf 864783497095872528) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768226848834) (lf 9298122896727891165262) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500509225) (lf 7231754255613330292744) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522871) (lf 945863679390908484) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 6420223628153316507676) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223377) (lf 76971183169548) (lf 6510223377) (lf 6510223377)) (node (lf 66528306159701) (lf 8117414146134136815628) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1171471) (lf 1080971123422527516) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 8855364989270316662824) (lf 12282388627) (lf 12282388627)) (node (lf 138003407855819) (lf 909832139229970470) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619388) (lf 5369102372) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1677910023) (lf 138551351017507) (lf 1677910023) (lf 1677910023)) (node (lf 12953559227) (lf 1117005970171428942) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 909834889686761540) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 1044938474622779440) (lf 3375377) (lf 3375377))) (node (node (lf 778267) (lf 963875883037933584) (lf 778267) (lf 778267)) (node (lf 57729796874311) (lf 8855419057754612645974) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925227) (lf 747672308155727880) (lf 1925227) (lf 1925227)) (node (lf 3342663) (lf 1044946171204337738) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355901063) (lf 756694357259911184) (lf 13355901063) (lf 13355901063)) (node (lf 58827831894059) (lf 927847086824210460) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410953375891) (lf 860285395295158292) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 9002920912068589207564) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 819750800632234030) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443220117) (lf 105564793897006) (lf 16443220117) (lf 16443220117)) (node (lf 68725987057749) (lf 105014769614890) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056879) (lf 1098989367538040868) (lf 1056879) (lf 1056879))) (node (node (lf 1261021641035644936) (lf 1080977171206242382) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 16980091037) (lf 1135030264285593696) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 990900782491205702) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 134148203872304) (lf 3473693) (lf 3473693))) (node (node (lf 8191210140627507527822) (lf 8855364976076177129488) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 105015977697340) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980517093) (lf 74772159791112) (lf 16980517093) (lf 16980517093)) (lf 3162451)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 92363808899096) (lf 1466531) (lf 1466531)) (node (lf 44535523139655) (lf 882780300131205128) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 1098953083654373384) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033271307) (lf 107213658325016) (lf 5033271307) (lf 5033271307)) (node (lf 26941189316623) (lf 8855401011470265925660) (lf 26941189316623) (lf 26941189316623)) (node (lf 1761367) (lf 105014769303588) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 1098959680723877908) (lf 2040055) (lf 2040055))) (node (node (lf 1204243) (lf 1116999922186387510) (lf 1204243) (lf 1204243)) (node (lf 2040001) (lf 100061195862070) (lf 2040001) (lf 2040001)) (node (lf 794719) (lf 120952655151152) (lf 794719) (lf 794719)) (node (lf 8658067553) (lf 846767994779959334) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537051025429) (lf 1117024662070427760) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 1080983764853276744) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 990907373118521426) (lf 16040911047) (lf 16040911047)) (node (lf 3195179) (lf 1044938474622943292) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (node (lf 127005338443943) (lf 5637734424) (lf 127005338443943) (lf 127005338443943)) (node (lf 7583965263) (lf 76972189581324) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 7231871351402665394188) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946263563) (lf 123158389325848) (lf 1946263563) (lf 1946263563)) (node (lf 62125695639569) (lf 1008911880922333224) (lf 62125695639569) (lf 62125695639569)) (node (lf 2031840) (lf 120959097602084) (lf 2031840) (lf 2031840)) (node (lf 16980598971) (lf 846767993437601828) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 12885590083) (lf 1220629) (lf 1220629)) (node (lf 7010609527555859234970) (lf 12885590088) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17248821409) (lf 891817742196850748) (lf 17248821409) (lf 17248821409)) (node (lf 3219847) (lf 7305793452179133595690) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 8855193839290336739344) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 8855446074954330406990) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751488355205487591464) (lf 7231790284410349322248) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522875) (lf 8117513256112264724548) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 7600815248872875294748) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843385361) (lf 945832893937762316) (lf 62127843385361) (lf 62127843385361)) (node (lf 13724918087124272316500) (lf 7748515293456293724172) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3154239499) (lf 878301994170105896) (lf 3154239499) (lf 3154239499)) (node (lf 16308920467) (lf 1116985074618368040) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956933029675162) (lf 990896932522786854) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599029) (lf 103359462211620) (lf 16980599029) (lf 16980599029))) (node (node (lf 5838921751) (lf 113260637044808) (lf 5838921751) (lf 5838921751)) (node (lf 12685107357) (lf 131954281152596) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 945863686705791044) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 945863679390810160) (lf 3178773) (lf 3178773))) (node (node (lf 1319067) (lf 1116998270368808976) (lf 1319067) (lf 1319067)) (node (lf 44535120437257) (lf 9298167937122211463254) (lf 44535120437257) (lf 44535120437257)) (node (lf 7181262891) (lf 7453232278088559411208) (lf 7181262891) (lf 7181262891)) (node (lf 3391821) (lf 1044956066809086032) (lf 3391821) (lf 3391821)))) (node (node (node (lf 22541666230281) (lf 105564056190992) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994736881380117200906) (lf 1116998271174115356) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 981902380672499858) (lf 882786897200971796) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 1098955282677628940) (lf 16577880279) (lf 16577880279))) (node (node (lf 26939175837705) (lf 95668451049518) (lf 26939175837705) (lf 26939175837705)) (node (lf 65424633258023) (lf 1135012670891589678) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057693) (lf 990885382885965866) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 1099005860212703268) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946378259) (lf 123158389325908) (lf 1946378259) (lf 1946378259)) (node (lf 516143) (lf 113255335444552) (lf 516143) (lf 516143)) (node (lf 1908965) (lf 1098987173548294214) (lf 1908965) (lf 1908965)) (node (lf 3408159) (lf 891810588123512882) (lf 3408159) (lf 3408159))) (node (node (lf 6509830173) (lf 1080943082922999824) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173196812426) (lf 127556167467103) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554573144292) (lf 7231970428395444469768) (lf 138554573144292) (lf 138554573144292)) (lf 3293523)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 10773348921001831055364) (lf 105564793585688) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100949364644900102929432590) (lf 105012487913480) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323209264) (lf 666609713080860684) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 80396297311661228071944203) (lf 12886237208) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 96218744414351) (lf 864786797241417768) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577650899) (lf 97862910623780) (lf 16577650899) (lf 16577650899)) (node (lf 2040053) (lf 8117450179329202356244) (lf 2040053) (lf 2040053))) (node (node (lf 3422740499) (lf 105565599064122) (lf 3422740499) (lf 3422740499)) (node (lf 1531963) (lf 927847088837476410) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 860290894866645042) (lf 1843423) (lf 1843423)) (node (lf 17249050873) (lf 8560172046994641551398) (lf 17249050873) (lf 17249050873))) (node (node (lf 85835946946058649289785356) (lf 963849490866044944) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13222035588) (lf 963883575726997582) (lf 13222035588) (lf 13222035588)) (node (lf 15503777959) (lf 1098993765584724050) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 7453376426261984362564) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2483134469) (lf 3178869) (lf 2483134469) (lf 2483134469)) (node (lf 127005338427527) (lf 113255335444504) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535523123217) (lf 76972189679628) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 882782497342357516) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720907) (lf 878294296783290396) (lf 86321394720907) (lf 86321394720907)) (node (lf 1369155862660448272) (lf 927833887450136616) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 104576584825608357357961242) (lf 134153237332004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 990883183660941348) (lf 16846250171) (lf 16846250171))) (node (node (lf 46730922074117) (lf 119859653664858) (lf 46730922074117) (lf 46730922074117)) (node (lf 9224227823600260169882) (lf 131954281152584) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 945860937725395004) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 1044928579018293290) (lf 3350935) (lf 3350935))) (node (node (lf 8117288054694580748428) (lf 783705504831881232) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035945575865442498) (lf 1080981565829988436) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803301) (lf 747672307484622856) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178821) (lf 9003056050843736145988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (node (lf 57727649128457) (lf 8855193845887406506012) (lf 57727649128457) (lf 57727649128457)) (node (lf 50033618231379) (lf 1044912086343999500) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114419) (lf 7453376395475658784780) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956871) (lf 963877533915988008) (lf 9731956871) (lf 9731956871)) (node (lf 1548467) (lf 9150666016837537234984) (lf 1548467) (lf 1548467)) (node (lf 6510321755) (lf 1098969576328912934) (lf 6510321755) (lf 6510321755)) (node (lf 17249050869) (lf 107757508788260) (lf 17249050869) (lf 17249050869))) (node (node (lf 14429642887) (lf 117658683621448) (lf 14429642887) (lf 14429642887)) (node (lf 12953559197) (lf 1117010368217940054) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 1044942878508122180) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 108857020432432) (lf 3375385) (lf 3375385))) (node (node (lf 1826977) (lf 981863889644355600) (lf 1826977) (lf 1826977)) (node (lf 6107553867) (lf 9150666044325327929434) (lf 6107553867) (lf 6107553867)) (node (lf 1925291) (lf 7231889363602151653384) (lf 1925291) (lf 1925291)) (node (lf 3440975) (lf 9003056058540317540434) (lf 3440975) (lf 3440975)))) (node (node (node (lf 79791760605864921497911300) (lf 927831143100301328) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550758539) (lf 963856087936204828) (lf 12550758539) (lf 12550758539)) (node (lf 51132995625029) (lf 909808494965243924) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 909808493555646484) (lf 16577650871) (lf 16577650871))) (node (node (lf 82208726765350394861289480) (lf 1135002774548742190) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12282388647) (lf 9150566940944269787182) (lf 12282388647) (lf 12282388647)) (node (lf 8389369885) (lf 97862910623792) (lf 8389369885) (lf 8389369885)) (node (lf 2105535) (lf 801731996492890150) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 1008926174237950042) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 1080977167783411784) (lf 1564847) (lf 1564847)) (node (lf 1876165) (lf 945866978798223434) (lf 1876165) (lf 1876165)) (node (lf 3522847) (lf 882808886426894396) (lf 3522847) (lf 3522847))) (node (node (lf 10805813393) (lf 9150548910053085855760) (lf 10805813393) (lf 10805813393)) (node (lf 6241738821) (lf 860268901815189512) (lf 6241738821) (lf 6241738821)) (node (lf 7584210991) (lf 8560136001704948105224) (lf 7584210991) (lf 7584210991)) (lf 3359063))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 15101075617) (lf 8855446040869469945872) (lf 15101075617) (lf 15101075617)) (node (lf 6241787917) (lf 860280996443275272) (lf 6241787917) (lf 6241787917)) (node (lf 16175194319) (lf 9002893888271801679880) (lf 16175194319) (lf 16175194319))) (node (node (lf 79174032212100) (lf 1008895936393117712) (lf 79174032212100) (lf 79174032212100)) (node (lf 1548459) (lf 927827290783072284) (lf 1548459) (lf 1548459)) (node (lf 64327135158293) (lf 990896931314827284) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515496) (lf 7231871355800711905300) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 88520417976457) (lf 107215270101046) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653868811560468630) (lf 105565330767926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553499295962) (lf 111057050353712) (lf 138553499295962) (lf 138553499295962)) (node (lf 2023615) (lf 91264834207782) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 1117012562409111619) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 131948912214088) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 115461539381328) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 8117459208518689669180) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 117660629778456) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071978770998051014) (lf 1044940126038065160) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663541480) (lf 747674506507878412) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11476787339) (lf 113262784528408) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 8855256902879259574312) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798001593970114710) (lf 108858027065380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615723) (lf 1044916484390387732) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161191059) (lf 1135014320964337722) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 1080969476168351802) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450695248) (lf 97862910869554) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249018081) (lf 8117477210822571278374) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572230805) (lf 8043483056850111528976) (lf 121506572230805) (lf 121506572230805)) (node (lf 47834058006599) (lf 8265105228598277226574) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273269289) (lf 5460866824533992112136) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359031) (lf 7748542345840383574084) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1080981565829988376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583965257) (lf 891817738975625228) (lf 7583965257) (lf 7583965257)) (node (lf 16309182643) (lf 1098955282677366796) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537279629) (lf 927848736091652124) (lf 10537279629) (lf 10537279629)) (node (lf 11289920813158002606098) (lf 1116985074618269736) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139083) (lf 860290894061338662) (lf 138003542139083) (lf 138003542139083)) (node (lf 70926889558077) (lf 103358119936036) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 85771907383428) (lf 131954483134576) (lf 85771907383428) (lf 85771907383428)) (node (lf 1423205656064114716) (lf 981897981350068302) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 106994141370981130044981282) (lf 1098981670956818492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457291) (lf 909830483788398640) (lf 3457291) (lf 3457291))) (node (node (lf 270359) (lf 105562780532752) (lf 270359) (lf 270359)) (node (lf 44535120453701) (lf 1135030259721961556) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129425576) (lf 909801896485879816) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3211591) (lf 9003056051943247773766) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 127554691580040) (lf 864791194482688028) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020455122562727954) (lf 860278798225293332) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 909804095912099852) (lf 2023543) (lf 2023543))) (node (node (lf 11745222791) (lf 1080971124227833896) (lf 11745222791) (lf 11745222791)) (node (lf 1548437) (lf 837765193840148526) (lf 1548437) (lf 1548437)) (node (lf 6241869853) (lf 882810541734133802) (lf 6241869853) (lf 6241869853)) (node (lf 139104664395965) (lf 1044943972181000228) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10330320810210796666888) (lf 136352529055816) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1548445) (lf 1135026965750710362) (lf 1548445) (lf 1548445)) (node (lf 1876069) (lf 108864469598278) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 115454224498736) (lf 3375389) (lf 3375389))) (node (node (lf 1237135) (lf 927820693713305616) (lf 1237135) (lf 1237135)) (node (lf 7181262859) (lf 105014501302310) (lf 7181262859) (lf 7181262859)) (node (lf 16980517099) (lf 882780298319101960) (lf 16980517099) (lf 16980517099)) (lf 3244369)))) (node (node (node (node (lf 155659) (lf 3539291) (lf 155659) (lf 155659)) (node (lf 417827) (lf 1134992876326060056) (lf 417827) (lf 417827)) (node (lf 1495245659191197708) (lf 860290892048072712) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 16040911055) (lf 8560199052099731406856) (lf 16040911055) (lf 16040911055))) (node (node (lf 92368641532036) (lf 1116999919636250640) (lf 92368641532036) (lf 92368641532036)) (node (lf 1433647) (lf 9150512887853136592924) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 1098983322371915796) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130805) (lf 81369229557780) (lf 16712130805) (lf 16712130805))) (node (node (lf 87970662170764) (lf 1008906383028650038) (lf 87970662170764) (lf 87970662170764)) (node (lf 16711688375) (lf 1080969475899916342) (lf 16711688375) (lf 16711688375)) (node (lf 138553297944732) (lf 115461539381296) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105473) (lf 8117369124431514189862) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 1117015865977405536) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 1117010363385823304) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 134153237332048) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 9002920938456868274236) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 136352327729176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 860268902083624972) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 76971182948364) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624500363) (lf 117660831105048) (lf 13624500363) (lf 13624500363)) (node (lf 26941189333009) (lf 105564391145512) (lf 26941189333009) (lf 26941189333009)) (node (lf 16644833494) (lf 6375997476) (lf 16644833494) (lf 16644833494)) (node (lf 16980599027) (lf 9003001981259928535060) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 113262583898190) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109995) (lf 1008908577555513402) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450596896) (lf 1098976173398679602) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17248821441) (lf 9002956955159259398182) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506840682645) (lf 756683907067609104) (lf 121506840682645) (lf 121506840682645)) (node (lf 98530627489893313900199942) (lf 8265123242996786741326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487820840) (lf 630578719991365640) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359035) (lf 990899676335702084) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 6715371533333206204444) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965201) (lf 105012756348940) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 9002857861673805905932) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973579) (lf 1116999920441557020) (lf 1140973579) (lf 1140973579)) (node (lf 16308953267) (lf 963862685006069800) (lf 16308953267) (lf 16308953267)) (node (lf 120410684874907) (lf 105014501179430) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 120952453464100) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3691192343) (lf 138551351337084) (lf 3691192343) (lf 3691192343)) (node (lf 1548475) (lf 1135020368680943694) (lf 1548475) (lf 1548475)) (node (lf 1876163) (lf 909834883244310596) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 891820483057057840) (lf 3408145) (lf 3408145))) (node (node (lf 188431) (lf 981890281547448336) (lf 188431) (lf 188431)) (node (lf 44535120453641) (lf 9150566962934502342742) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960491) (lf 6936723444023752441864) (lf 7449960491) (lf 7449960491)) (node (lf 3162443) (lf 1098989367538090058) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13356032135) (lf 783715955024183312) (lf 13356032135) (lf 13356032135)) (node (lf 10994520702000933650442) (lf 105563585937436) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133605092909203) (lf 860290892853379092) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 945832893065330700) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187857) (lf 837765199141748782) (lf 1187857) (lf 1187857)) (node (lf 134153036513428) (lf 1008911881324986414) (lf 134153036513428) (lf 134153036513428)) (node (lf 53332555767837) (lf 93464864358442) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056863) (lf 120952453726244) (lf 1056863) (lf 1056863))) (node (node (lf 1261025489527685128) (lf 1080977173353726030) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1564735) (lf 1117024661869101168) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 990900776048754758) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 1098993765584617520) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 9298086833846011674640) (lf 1318945) (lf 1318945)) (node (lf 1053962173398212802) (lf 107764958093380) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974501) (lf 990866690986606600) (lf 1974501) (lf 1974501)) (lf 3195219)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 1315073083908046852) (lf 92364614205464) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 61028197556295) (lf 891817738707189768) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 9002956938666584981512) (lf 1974385) (lf 1974385))) (node (node (lf 5033287691) (lf 95668450738200) (lf 5033287691) (lf 5033287691)) (node (lf 61026184060967) (lf 9298140883638609985564) (lf 61026184060967) (lf 61026184060967)) (node (lf 12618104422856248672278) (lf 12818186276) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018101) (lf 8117414150532183326740) (lf 17249018101) (lf 17249018101))) (node (node (lf 1812111379) (lf 1135014320695902262) (lf 1812111379) (lf 1812111379)) (node (lf 2039977) (lf 963870381587365942) (lf 2039977) (lf 2039977)) (node (lf 778331) (lf 127556167467056) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 7453367402570055188518) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537319477269) (lf 1135043458626453624) (lf 33537319477269) (lf 33537319477269)) (node (lf 5704851525) (lf 1117012562409111624) (lf 5704851525) (lf 5704851525)) (node (lf 16040911015) (lf 1044950575089516626) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 8117513251714218213436) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 100616656707719) (lf 117653516124184) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436465169) (lf 860278797688422412) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 7453232280287582666764) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140957189) (lf 131954482479128) (lf 1140957189) (lf 1140957189)) (node (lf 1369121227842846736) (lf 1080969474960392232) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1794139) (lf 120952655151140) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 882796790993436708) (lf 16846315739) (lf 16846315739))) (node (node (lf 46730922074131) (lf 13087801428) (lf 46730922074131) (lf 46730922074131)) (node (lf 9224227824150620029098) (lf 117660629778504) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 909832140706365500) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3260675) (lf 882798990822244394) (lf 3260675) (lf 3260675))) (node (node (lf 121508719730837) (lf 9150341744470226436112) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023109831) (lf 9150593980134220103758) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205353373736) (lf 7748299118475156291592) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3277117) (lf 8560235113882099269700) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 26940786647049) (lf 7895963154052764991516) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192721) (lf 990896930777956364) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724936101522781798484) (lf 8117450174931155845132) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3154239495) (lf 105564391890984) (lf 3154239495) (lf 3154239495)) (node (lf 133602945163411) (lf 8265123222106065813544) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029609626) (lf 990883183862710310) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 990895278289027108) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282159251) (lf 113262784528456) (lf 12282159251) (lf 12282159251)) (node (lf 16980091067) (lf 136352327729236) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 945863680263340100) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 990899676335603760) (lf 3277077) (lf 3277077))) (node (node (lf 1319063) (lf 1135012668878323728) (lf 1319063) (lf 1319063)) (node (lf 57729259970569) (lf 9298239994716249522262) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958123) (lf 747672310303211528) (lf 1958123) (lf 1958123)) (node (lf 3457357) (lf 1098999263142838352) (lf 3457357) (lf 3457357)))) (node (node (node (lf 40133852274697) (lf 107215269789712) (lf 40133852274697) (lf 40133852274697)) (node (lf 12550791339) (lf 1135012669683630108) (lf 12550791339) (lf 12550791339)) (node (lf 1089988771729391762) (lf 891817739512496148) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 9002956940865608237068) (lf 16577880247) (lf 16577880247))) (node (node (lf 44531361882121) (lf 1008901984982138926) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437260579116744491030) (lf 95663149350958) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8389369941) (lf 1044940128319766570) (lf 8389369941) (lf 8389369941)) (node (lf 2105595) (lf 765703199339659302) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 136350381572180) (lf 3959660571) (lf 3959660571)) (node (lf 1581247) (lf 963883575726948424) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 1098987168514957382) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 1044932977064804402) (lf 3440927) (lf 3440927))) (node (node (lf 2214797329) (lf 1116971880478834704) (lf 2214797329) (lf 2214797329)) (node (lf 5436432453) (lf 134153237332063) (lf 5436432453) (lf 5436432453)) (node (lf 1957999) (lf 7305757404690416893960) (lf 1957999) (lf 1957999)) (lf 3342675)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 1315106069256880132) (lf 105565330522136) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 131405532717255) (lf 74773166686216) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323012656) (lf 7231790286609372577804) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 9597722763) (lf 13087801368) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 8264925063722461151272) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134423) (lf 105015977410596) (lf 14430134423) (lf 14430134423)) (node (lf 17249018089) (lf 8560172037099036901396) (lf 17249018089) (lf 17249018089))) (node (node (lf 5570453523) (lf 107215270133818) (lf 5570453523) (lf 5570453523)) (node (lf 33539064487979) (lf 105565599203386) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 882810542271004722) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 9002893904764476096550) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127537679366701088780) (lf 981863889643962384) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125357547602052) (lf 1008919572671791182) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870068535266164902) (lf 1044956066809110620) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195187) (lf 891820483728162884) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630618117) (lf 3277173) (lf 4630618117) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 963883575726948376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62128917192783) (lf 860285394758287372) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 909804095509233676) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940491) (lf 783715955829489692) (lf 9731940491) (lf 9731940491)) (node (lf 1466419) (lf 92364614467624) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 134148203995172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 1044926379994693668) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981044251920580612) (lf 119859855229018) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548349) (lf 136352327729224) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 990896933999181884) (lf 827459) (lf 827459)) (node (lf 3482023) (lf 1098971775352045610) (lf 3482023) (lf 3482023))) (node (node (lf 8117414157133615939732) (lf 9150368766067990708240) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 963883583311200390) (lf 1008926169741606996) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136905372803241) (lf 765686706262540296) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260741) (lf 909835981749305414) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 11342766217) (lf 9150341751067296202780) (lf 11342766217) (lf 11342766217)) (node (lf 47834460741651) (lf 1098983321835044876) (lf 47834460741651) (lf 47834460741651)) (node (lf 16980549875) (lf 891789697402585100) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745239183) (lf 981891932425502760) (lf 11745239183) (lf 11745239183)) (node (lf 1466517) (lf 9298275998224501112872) (lf 1466517) (lf 1466517)) (node (lf 68725987057755) (lf 105014769352746) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 945863679390810148) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429905047) (lf 119857706909768) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 1135024766727454806) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 1044942872669577284) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 1044943972181000240) (lf 3408153) (lf 3408153))) (node (node (lf 1269911) (lf 1008885487811231760) (lf 1269911) (lf 1269911)) (node (lf 7181295691) (lf 105012488036360) (lf 7181295691) (lf 7181295691)) (node (lf 16040943819) (lf 765686708812726280) (lf 16040943819) (lf 16040943819)) (lf 3457359))) (node (node (node (lf 79791760605869319544422404) (lf 927848735286345744) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772115115) (lf 981870486714122268) (lf 15772115115) (lf 15772115115)) (node (lf 64327672045651) (lf 105013293219860) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 945837291111481364) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 82209907356971112272592904) (lf 878304194132918326) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12282388631) (lf 9150666020136072118318) (lf 12282388631) (lf 12282388631)) (node (lf 139103322218715) (lf 105015977410608) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 846767993437683750) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 1008926176385433690) (lf 10537361547) (lf 10537361547)) (node (lf 12953559201) (lf 1117005965339246664) (lf 12953559201) (lf 12953559201)) (node (lf 16443547845) (lf 990902975072010314) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 8117450201319434911804) (lf 3178789) (lf 3178789))) (node (node (lf 12953329821) (lf 9298122862643030704144) (lf 12953329821) (lf 12953329821)) (node (lf 5033730061) (lf 666607518017028104) (lf 5033730061) (lf 5033730061)) (node (lf 7449960527) (lf 7305793433487435923464) (lf 7449960527) (lf 7449960527)) (lf 3424599))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 286725) (lf 286725)) (node (lf 303139) (lf 9150666003643397701648) (lf 303139) (lf 303139)) (node (lf 6241689613) (lf 105012487651336) (lf 6241689613) (lf 6241689613)) (node (lf 16175194287) (lf 891787498379329544) (lf 16175194287) (lf 16175194287))) (node (node (lf 756683911430455428) (lf 1008913528579162128) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1400973) (lf 7896134290838605381660) (lf 1400973) (lf 1400973)) (node (lf 64327672045637) (lf 990873288258060308) (lf 64327672045637) (lf 64327672045637)) (node (lf 1693423836756623476) (lf 7748380189865518874644) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 720655664502898824) (lf 107214598111286) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1581239) (lf 963875885588070454) (lf 1581239) (lf 1581239)) (node (lf 123160135155868) (lf 5369225264) (lf 123160135155868) (lf 123160135155868)) (node (lf 1958111) (lf 990883183661023270) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 1080987066810892384) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 138546787287112) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 115455096930384) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 8560181066288524214332) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 119859653066776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 999912930287337614) (lf 1044909887320743944) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 76969035464716) (lf 1990771) (lf 1990771))) (node (node (lf 13624270987) (lf 10939432984) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 9150404808059149271080) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16711950551) (lf 111063492804644) (lf 16711950551) (lf 16711950551)) (node (lf 8389615707) (lf 8117513229723985657876) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 12886237256) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 1116998273187381306) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738600452128) (lf 945860937054306354) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249018049) (lf 8560199068592405823526) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572230797) (lf 6420223621556246741008) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630151028807) (lf 8855401038958056620110) (lf 56630151028807) (lf 56630151028807)) (node (lf 66528037642313) (lf 630578717038575624) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424567) (lf 8117477227315245695044) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000343173) (lf 3424633) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 1080983764853276696) (lf 1384489) (lf 1384489)) (node (lf 5436416017) (lf 891789698409218060) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056519836713138) (lf 7231970430594467725324) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537246853) (lf 981891931620196380) (lf 10537246853) (lf 10537246853)) (node (lf 11289920815357025861650) (lf 927833887852838952) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733373595) (lf 882810541465698342) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 107756703318052) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237015) (lf 136352328081528) (lf 1237015) (lf 1237015)) (node (lf 173731159187484) (lf 1008919579114340430) (lf 173731159187484) (lf 173731159187484)) (node (lf 1892581) (lf 891820491177246788) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 103359462211632) (lf 3244301) (lf 3244301))) (node (node (lf 270351) (lf 927847086018904080) (lf 270351) (lf 270351)) (node (lf 57729259987013) (lf 1117024657037197396) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621465768) (lf 74772159692808) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3260743) (lf 945866977925791818) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355835527) (lf 107212047581200) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 864793393505976348) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222074355730) (lf 860280997248581652) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 7748542315054057996300) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 1116999921246863400) (lf 13892706439) (lf 13892706439)) (node (lf 2007229) (lf 105564793798702) (lf 2007229) (lf 2007229)) (node (lf 68725718605853) (lf 882798991828877354) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980353213) (lf 111056043720740) (lf 16980353213) (lf 16980353213))) (node (node (lf 10330320810210796666888) (lf 1008919577168183374) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 2072765) (lf 1080987068757049440) (lf 2072765) (lf 2072765)) (node (lf 7852597349) (lf 108858027147334) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 120952453726256) (lf 3391773) (lf 3391773))) (node (node (lf 1564823) (lf 7896134284241535614992) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385788735498) (lf 105014769737770) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974507) (lf 891787497708060680) (lf 1974507) (lf 1974507)) (lf 3293521)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 783718697226534936) (lf 1368227) (lf 1368227)) (node (lf 1495245658788495372) (lf 846751503112175624) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16040911023) (lf 990866690986868744) (lf 16040911023) (lf 16040911023))) (node (node (lf 1138699) (lf 1135014318145765392) (lf 1138699) (lf 1138699)) (node (lf 26941189349415) (lf 1008892084881096732) (lf 26941189349415) (lf 26941189349415)) (node (lf 12544308438262509879364) (lf 1098959680724262932) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130805) (lf 945837291111579668) (lf 16712130805) (lf 16712130805))) (node (node (lf 87970662170760) (lf 1008913531129298998) (lf 87970662170760) (lf 87970662170760)) (node (lf 16711606441) (lf 1116998272918945846) (lf 16711606441) (lf 16711606441)) (node (lf 138553499295900) (lf 115455096930352) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658067577) (lf 7231970444888118886438) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 1135030262339436640) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 1135024762163740744) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 134148203995216) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 945859281344397372) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 138551351017496) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465225) (lf 666609717040283660) (lf 5436465225) (lf 5436465225)) (node (lf 7852679219) (lf 1044912086343516172) (lf 7852679219) (lf 7852679219))) (node (node (lf 7453250302387237781643) (lf 119859854393368) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688745) (lf 927847087629516840) (lf 62125695688745) (lf 62125695688745)) (node (lf 2031830) (lf 115461539381284) (lf 2031830) (lf 2031830)) (node (lf 16980599019) (lf 9003056024455457079316) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 113262785462350) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109979) (lf 9150566947541339553850) (lf 138001260109979) (lf 138001260109979)) (node (lf 17248821469) (lf 882810542942093372) (lf 17248821469) (lf 17248821469)) (node (lf 3162371) (lf 801734195516145706) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682637) (lf 756683907872915472) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217785703672605851654) (lf 8855419053356566134862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 8117197971152999383048) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391803) (lf 1044942872669454404) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 864783497901178908) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192777) (lf 76972189941772) (lf 62128917192777) (lf 62128917192777)) (node (lf 13724936103172250681444) (lf 7453367388276404027404) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154255887) (lf 1135014318951071772) (lf 3154255887) (lf 3154255887)) (node (lf 12550824083) (lf 981877083783987240) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675210) (lf 91265841102886) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227422780) (lf 127550328537124) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5838675991) (lf 138551351017539) (lf 5838675991) (lf 5838675991)) (node (lf 12685107357) (lf 119859653066836) (lf 12685107357) (lf 12685107357)) (node (lf 1876131) (lf 107764957970500) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 909834881834975280) (lf 3457297) (lf 3457297))) (node (node (lf 778263) (lf 1008911879311720464) (lf 778263) (lf 778263)) (node (lf 57729259986953) (lf 8855446079352376918102) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255266891) (lf 7231871349203642138632) (lf 8255266891) (lf 8255266891)) (node (lf 3244363) (lf 990907372917112912) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7305658333200028598407) (lf 878301992559493136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736881380318601250) (lf 1008911880117026844) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605361344659) (lf 846758100181942292) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130791) (lf 990868890010124300) (lf 16712130791) (lf 16712130791))) (node (node (lf 26939175854093) (lf 105564794544174) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 1080969475363045422) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 945860936517435434) (lf 8389402717) (lf 8389402717)) (node (lf 1007711) (lf 127550328799268) (lf 1007711) (lf 1007711))) (node (node (lf 1261025489527668744) (lf 1135020368882270286) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 516155) (lf 1135039060378615920) (lf 516155) (lf 516155)) (node (lf 7852564517) (lf 1044943978019749958) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 1098999263142838320) (lf 3522845) (lf 3522845))) (node (node (lf 2214830105) (lf 963849490866536464) (lf 2214830105) (lf 2214830105)) (node (lf 981897982089117834) (lf 108864469721158) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2072817) (lf 1044909887320358920) (lf 2072817) (lf 2072817)) (lf 3227987)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 1315106069458231330) (lf 1080956277062172696) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 100948774286038799349235726) (lf 891787499385962504) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129454063665) (lf 9003001974662858768392) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5033385995) (lf 107214597963800) (lf 5033385995) (lf 5033385995)) (node (lf 91277957943850287122169870) (lf 6715398561528040243240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12618104422856248573974) (lf 6375735332) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018101) (lf 882786896194338836) (lf 17249018101) (lf 17249018101))) (node (node (lf 3422724115) (lf 105565598990371) (lf 3422724115) (lf 3422724115)) (node (lf 16711688361) (lf 9150566945342316298294) (lf 16711688361) (lf 16711688361)) (node (lf 778327) (lf 134153237332016) (lf 778327) (lf 778327)) (node (lf 8658034785) (lf 882796791798988838) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537050976269) (lf 756683904919994384) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681115941660810297348) (lf 1135026961187029064) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 1044950569250971730) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 8560280145480326545468) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3506545) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 119852807815192) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750412361) (lf 860280996711710732) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 747674509326467084) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946296333) (lf 136352529055768) (lf 1946296333) (lf 1946296333)) (node (lf 1369155862660497448) (lf 1116998271979421736) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 51133398278219) (lf 127556167467044) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 909818389160312868) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944596496389) (lf 117660630409302) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227824150620029082) (lf 119859653066824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 105015977574460) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 8560172049193664806954) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730829) (lf 6862972500923845558288) (lf 121508719730829) (lf 121508719730829)) (node (lf 118211393151111) (lf 9298167932724164952142) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803303) (lf 8117233999950018412552) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 9002956971651933814852) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128485) (lf 8043537106642709839900) (lf 57727649128485) (lf 57727649128485)) (node (lf 101553901350691461298454544) (lf 990868890211549196) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13724936103172250566740) (lf 8560172032700990390284) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5301985295) (lf 107215269986344) (lf 5301985295) (lf 5301985295)) (node (lf 133603213598867) (lf 8855446054063609479208) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 1044940128051331110) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599005) (lf 891820483057057828) (lf 16980599005) (lf 16980599005))) (node (node (lf 14429642899) (lf 10939433032) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021021) (lf 138551351017556) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892515) (lf 990899682979577924) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 1044942872669356080) (lf 3293461) (lf 3293461))) (node (node (lf 1319055) (lf 927820693310603280) (lf 1319055) (lf 1319055)) (node (lf 57729796874249) (lf 8855446081551400173658) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056427) (lf 8560036922513145774088) (lf 2056427) (lf 2056427)) (node (lf 3359055) (lf 1099005860212703312) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40134926016521) (lf 89619861930000) (lf 40134926016521) (lf 40134926016521)) (node (lf 11745452171) (lf 927827290380369948) (lf 11745452171) (lf 11745452171)) (node (lf 1089990970752647314) (lf 891794096455729172) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 9003001976861882023948) (lf 16577781975) (lf 16577781975))) (node (node (lf 44533509398541) (lf 1080959579020197934) (lf 44533509398541) (lf 44533509398541)) (node (lf 11437512784544503578646) (lf 8265069182209072152622) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241820701) (lf 1098971775352168490) (lf 6241820701) (lf 6241820701)) (node (lf 2105591) (lf 7231889380094826070054) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 1008923975214694486) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 981897974504865864) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 111063492853834) (lf 15638241477) (lf 15638241477)) (node (lf 3473695) (lf 7305793462074738245692) (lf 3473695) (lf 3473695))) (node (node (lf 6509830169) (lf 8043744265628499492880) (lf 6509830169) (lf 6509830169)) (node (lf 6241787979) (lf 860264503768612872) (lf 6241787979) (lf 6241787979)) (node (lf 7584211051) (lf 846751502105542664) (lf 7584211051) (lf 7584211051)) (lf 3391829)))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 105565598990360) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 945860934235734024) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991730552880) (lf 7748299120674179547148) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10403029131) (lf 10939334680) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 9150368779262130241576) (lf 131403384971407) (lf 131403384971407)) (node (lf 16577650887) (lf 107764957872164) (lf 16577650887) (lf 16577650887)) (node (lf 2105593) (lf 9002893894868871446548) (lf 2105593) (lf 2105593))) (node (node (lf 10134659219) (lf 927848738104918074) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487963) (lf 963875885856505914) (lf 33539064487963) (lf 33539064487963)) (node (lf 1827031) (lf 882803389875388466) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 891803991053746214) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280084) (lf 864776900026007568) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125357547602052) (lf 1080977167783460942) (lf 125357547602052) (lf 125357547602052)) (node (lf 1908841) (lf 1098999263142862940) (lf 1908841) (lf 1908841)) (node (lf 3227955) (lf 8560181070686570725444) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483200005) (lf 3309941) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 981897974504865816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 53331750412305) (lf 860290892316508172) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 76971183046668) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246859) (lf 878301993364799516) (lf 10537246859) (lf 10537246859)) (node (lf 32439284424723) (lf 981877083783888936) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733439179) (lf 860280998456541222) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 93461709930532) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981046450943836164) (lf 123158188548192) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723570860061) (lf 138551351017544) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 990895278490615868) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 97861903990832) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939724) (lf 864791193677381648) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035941177349128326) (lf 1080983764853276756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621465828) (lf 74770012209160) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293509) (lf 990900775847329862) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 15637749927) (lf 6862972507520915324956) (lf 15637749927) (lf 15637749927)) (node (lf 102158438020456222141603906) (lf 1098955282677751820) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980582645) (lf 7748524300655548481548) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892722831) (lf 1008898686447255592) (lf 13892722831) (lf 13892722831)) (node (lf 2007219) (lf 864791195690647598) (lf 2007219) (lf 2007219)) (node (lf 53332555816989) (lf 93464864096298) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050845) (lf 1044942872669356068) (lf 17249050845) (lf 17249050845))) (node (node (lf 963870385950048390) (lf 123156241842248) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559197) (lf 1008926176184107098) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 1098986074036666436) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 111056043720752) (lf 3424537) (lf 3424537))) (node (node (lf 1269903) (lf 1080943082922901520) (lf 1269903) (lf 1269903)) (node (lf 5302214667) (lf 105012756471820) (lf 5302214667) (lf 5302214667)) (node (lf 16040943787) (lf 8560054936911655288840) (lf 16040943787) (lf 16040943787)) (lf 3490127))) (node (node (node (lf 92918464454791) (lf 89619862028304) (lf 92918464454791) (lf 92918464454791)) (node (lf 129205167055019) (lf 1080949679992668188) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995624981) (lf 81370236452884) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 1044916484390027284) (lf 2039929) (lf 2039929))) (node (node (lf 82209907429036952849072140) (lf 105565330522147) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16577388723) (lf 864793395250806838) (lf 16577388723) (lf 16577388723)) (node (lf 123709890977949) (lf 107764957872176) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 882796790993518630) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 1080983768276009050) (lf 12550643867) (lf 12550643867)) (node (lf 17248559293) (lf 117653516222536) (lf 17248559293) (lf 17248559293)) (node (lf 1892455) (lf 1044946177043005514) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 8560172059089269456956) (lf 3195173) (lf 3195173))) (node (node (lf 15100813469) (lf 8265123208911926280208) (lf 15100813469) (lf 15100813469)) (node (lf 6241738765) (lf 105012487553032) (lf 6241738765) (lf 6241738765)) (node (lf 7449731119) (lf 882780299124572168) (lf 7449731119) (lf 7449731119)) (lf 3473751))))))
set_option maxRecDepth 524288 in
private def p27536 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15123bbc8230a8907463bc81d08eeb1ddc0e847718ef607423a2c77503a11ce63b881d081371d1404d400f8e72003a39ac735001d1cbe397800e864f0dbc193432986de0ca224ac5170929125e28b8496882f146420b441b8a32106a232c38908c942e628985288a4b144c29245278a26149a84dc51d213542361bb908c873f0e2c1cf408d8a3a0232841c20f2105421e1089086a0f30ddc83c50858722421282bc1f920ad418e2e99062a0630e3c8185039871e40e2814c38520510e761c5839ca0170dec80550b7809a1e7a7f9c5011fe542d6027839a854b0dec15242ab86f60aaa216c52108590e861c783a0899f1474267439987160e621f7c38f07dd0fb61c783ec884f148421344258a421092215c52108550c161bc830488e30e44238433b86ee0cea19ac37706690cce1bb83328487083c121423f841e08fa122c20f048911e61c8847888e70e44239423d841e08f21e0c38d0781129628f84a485b3084c16c428184220a021e1c38d07850efe1c683be87770e341dd43bd871a0ef21f8c38f07e10fce1c783f288ef0e4423b44d78a3a135a269c51d09a5134628e84d089ab147426a4fe9871e3fa229ac51b0a6942061c8908086c707f41b150b3809a3fe2858c04f0fdd42be3038624a15b043c0328240a15705a4854c8150ebf21243af42a7847a090c2ca82a6a14f0a8c07280dd0105429626181ea8ee71dcc0e850a380820e5a400c81b10011e9e42487a6a14301940f5483f8ca60e5c3df883e9d133a1c744509f83fa0e0284ec5e50bd6158a84dc18901190a8638582a103d51ab610986b30d5a0b6284cc0e501c200b21cbc383072d3c6635885010dd111d61c884749d0f4264743848d1e31426624284811d09425e1bd80dd201542560ba819e9f6712147d94fb5891a12147da50938312424606c81eaa11f15cc2e2476f8f721dba25dc1790d56116c25d508d8d660cd2296c5130a590e7e024839ea11716442e250898c0618042b14fd9902a211e42488469f73144c0f984ed0a513cb67568fb909063f6223ac64508e93c760be80bf03713a267448f2d09063c727b6cf591d26120c7b64475825e11d2843c38f0bc6158a19bc377066d42160928476a107018412150818a3a147c238507f8b32165438542c5841a0b1283ec2b115e141ee1c8812508e941e63598336a0ef0e4423a4743901e1d0a83ac047011141ce1c6858f077d1fc61078591047d1e5e3f887968533033c14c433986ee0ce2838c3770d660ce2837c17f037d41b60fd80c502190aa61bd82a8a0d715a42d85069854a182e307860b0ac5419e1ea8569072d4196202840307f23e9a831c20b013209ca3dfc80f0f7d418608c803f090a406480a813c8eaf203c3ab47598f6e1d6282fc5510aa61afa7f7c59b1fdd10a628d80df08514176396820507010a5e2fd83730562033c14b505b81ba04321b1c36320b31c841c050578a261c6422a852aa0ab08041c04827818a02fc41380650059414e01a821ca0a31e443be504f8d5e1c6c385503d840640f23cdc09904e10446426879a821704440eb810aa09b0abc4dc504b81be0422824c255049e3ad2823cec704963bfa32cc5630cb217ca17bc37105ed411628f815b005a05ec0f5504390be1e5a820c1d903d2042281fc8130ecf21543b346af8d5e1ab42b1503d81ba043a81dcecb1e0a092c6f54241841e090281cc0a307e13fbe1078feea06f17841f883ed004a40d635a8562a06705dc25e4ffb8a4203a47fd503181460fca40cc81b103140be1bb86bb0c021c2a816c51d06ee1af4385439d809e0e720e1c0dd0402041a0e0c1c103a6070a815c48d022e04fa10dc56b043540a62c4805b0761409e05485570aaa1544140818300594096125902384321d0603d877f109e1d02810c7fb10be1d6a80fc25704310876103821c8f9b1f34426877ca03b188c310870aa037121408c813ea03315bc10e5017827e40563c18755905a1d52809c6c10bd2193c3138562a023053c333900f82da1a24806c7611036212a805c607055140261b8814d0cd20be434487a510be210a046c6b109a5022e04680110115401e34890058d3a1c2a801c0a30bb20fc4290842b0df21bfc31086e90be540061c785e3015a0fc27ffc121023e07aa7fdc6110851369e1bd82a6904f068c0d580bf03d6047c10780c9005a068c0d58da68f1f1484214473b8e761e3a3e4c80f0f911fc642f882e8f8721343e647318e621f0a003c0070002161c11547d5906a1f523f7c38b1ff51e4642687908e6f1cdc3f84009801200043e7c585075d1cce39988268f431cdc3d047c58e661f121cdc38b07351e763e788410fdd1e2e3c5884f0f393ff6427878a9ff715f41cf4ff9871615dc1ce42a386f60a8a7fbc78b109e1e4a3c4c84d0f111e7e1c5839c8f2b1e7c42087949feb205c3a7c8350e9d056e0ab815b005905560ac815500590e061ba83809fe71ac40c084d29fe315cc3124fef80da090a7f6c7ad10be214239ec8170e7a20cc30e4feb80fe02040164fe982fa06041f94fe7841e00842aa82449fcb075c0ef81be8433081c10c4fe3928a21d415888f09fc3386c7ee8fdf9732112c4ef4fdd8886111c21789e89c371114224843316f136c60328da780d207aa1d0c04d074136966d38da5006200d470d4da59b4e36c401d8da49b4f00cc01c803f1b4d) (q (ReplayFast.packedGroup 6 0x199c24a51a989f6216a8d3c2bd0c920bb20e1c287038546962b88396a3470d643d0485b867e216a8d0c52d233f46643d5881ca33b1be48c5519b859e0cda0e1c311038546660a6866905f1465e0ae84a4a32b0cfc833519383ee05b28c6c6670d0d46160a691868387070c8c6872b01ba1be41549185230609e418390830a8e17ca8c8c12d025207aa54ac4ef09e2136c54a4a0d89de13c4506518f808e0512548c4ef09e213a4548518d8402462e1ac8380a313004c00d8088a30f1c5c883c1f7220d46166d382a30c1e0c441839082a3070d7482c518182fe0d3c0dc517f86ee05fc0f5517d89fe14d28bdc17f067144ee03a913aa2f31844074842a8fb7054c3ed49d78862112c22189d6905f140c0ff906e8b931dec41745c78b8e151c2e451779fea03fa0a5c17f029545d60a9866b03a21ea417b5047a27203fa0cdc513029e411c29640ef82ea0dbc0f89175033603bc07987450ebe05928bac7690eca1d7c39c80f102c9456e308915aa2e70a8c8b8c1e5060945be03a816ca2db1a9c367461d856218728b5c16d22d31d843d45167808e02128b2c41922c71f7440b51618f561bca833c71320cd457e84c82a8a2bb0e441c784d0a2b703a415447db8cd60bda24bc4970fb51f863b887e0a2b306140f551578e5a14d28aac6f50df213548a9c1df0f1d45463b781a08edb1db43d8485b82ea1aa442d81a0a29f1dbc366514d84ee369a8a5c1df09a941161a59044a17f03a485f514983fe4432893c377224d451e02390370059418683090b8a28b077c087514380920e6a899c1f3027244cc7dc5141830213fc0df511183160cda887ce111b8e09346ea419d8272067287fc8071025436687f8396a0e31c7c86c5045a22209d41c081d303ae443a3fdc7fb102214b23d0c72b20a905f60bd817d1fd5052e13a90708183030482241498296052416287a10e690ca60ba8328a27f01c40b6513d82f605f40164329867e0ca289dc14d02d941661009058a2731d3c3ba5137900e1f62417c82f0c3944d62969133a15205ba898c58f0ac544be7218e3b07f638f2896c6730e1544ae1ed91298bfe1062893c6b7066e18fe31f870aa24b07f4891c72b070144862d8911f8e661dfa88ec6f90551446e88d840707fe3d3a88dcf5507fa3d8235dc6bb0671446613a90e503be41c288bc1f1222643b619f90eca22b2044293511389e61c4c295511184ea1bd437c833903be4392887d0e50dfe0ce2194c6a90651443639485348ffb181c06e86250ffa043a885c72b0c491ff6130900a892f1ff424b510983f201d4883c52d215205b2882c04d0735440e038821f04c9440610c90ff8f0e1f0287ec39507b63e8a87dc6ab07b612f287cc0810186042a87bc0d7083543d635e84d6a1e70a2408550f18bda158a877c0c3017a00b2876c17509e607cc4098767016e0682875c04b019143a606d810ea1cf0374872c2751b4d216e367876f8ede216a871c24b01f5438606e906ca1bf01841205067a0ce14aa86ec5910481436e2bd8398a1b307fc2818534a1af060426a50d58bf210627d5c4851f55434e2cd83c08213077c08450c7a18e1872868c18b0d7a1352406c139033d1d8e3b1880ca19f0ca41338da6a19b03746d350c181ba4302865c5750b8943267aa84031c8540fe0d0903f0a55431e41b852ca18b0f6c1d28fbc906f206441b50c381ba09d4860c6071b4d42fe3088da6a17b15dc1cc475182021d4430f50bb8e9e1daa849c7370f7941a61fe8edaa0cf1b3c830c82d102541367fa81009d9f094c76750498ef62042823c739102140de02e805f03d540ce0e8881e907303fc30e87518ea220e2815c605085540962b6883ea03f1814312501989e642e2809c4811d15400e07082a290cb181c15248638f662072430c5732005217e2f89012904f012c41342a186f60a8232cc5790cb10a9e10782a690bb0dec8344855806a4092429d049208d14a638b8528909f147484944bb8a2a12ea426c03720cd0a661b9829890930acc8264841840e41823cdc5d30f3520f628a90328f9f0e143e74835807e406240dc56f0439086e103821a901f0e3c81b480b808240aa3dcc56b203d0856103821484df082c1374273841609ca138c20b04e10f9e1c383e68a57144c29543ab870a0eaa1d8c38507610be61b882f8845b08241164229841208a2115c2090455089e104822685eb0dc417a4217840e085a136c20b04d90b1e10682c68587083416144638712118a1d6c38507590ebe1c283ae87670e141d9445f8712117a233c38908cd11861c48460897b145425e44198a3210623b8c7b90ee11ece3dc87b28f571ee43d547638f721d8a3a8c7b90ea1074640d81d08ff3206c3fc476d90361db23efc81b0fbd1ede40d880a8ec3206c3b047878f6e1e1a3d1c7b70f45003e407800e8fcf203c3f34749901e1d223f9c80f0fe5026e41a809a906720d441947dd906a1f723fec8490ff920b642a8852900f215440347f790aa1fda3e9c8550fa51ebe42a87ae8ef7217c3bd473990be1ce2402c85f10091fee42f87fa8faf217c3eb47ad90be1eb23d2c85f0f49208e416883c8f6b20b43da47e590821f923ccc8410f311d1e42087468fc7213c3f14779909a1de2397c84d0e5d1fae42687ea8de72194379482190c21bca40fc8630de51dee42e86f28a8b20842a24779903e) (ReplayFast.packedGroup 6 0x9142a9907b210a124c25f83ab07ba329a901c5cb00a6006c1d7841107ba0fc465346e580820e5c241848d091232bc65d86e5196548063708662a3ff47dc5ff51fd86f20dd418c4cd39996328c65b837906f647dc18a8bff047a08fc8e48011003600742a8855319320ddc1bd82811926083402b83c70b0a0e0c8fe87bb0e620ebc1d8841109260fc483b8ca7195e174c66951fd870621348fe869b197547f62438481091a32cc6578c6108ee051425f81b3194e0ff461851fb8c4a17ca8efc04323be08628fcc05700f9358e14391ed188a0ff46b151f784ba471a8fac217223e16b28efc77f0e66477a8f9d0d9043147261bb837906f608f411f801d239102860508280983315442bf903908220eba3e7cccb06f20dec11e823f238e014c00d8551182a30641f883c708221f3a8f8cccb06f20dec2bf8585048a018460a51ef8882353a8f6c37706f647a62f180ad0501474e01a821aa393154c16c51758e6e1f1a80ac56b2242086a7eec51901ae074266cc1172029335e3be87310f9d1fce3f9878499a718cc3bc4cd1801e1e124ebc9d71fba2de421a89dc999b10c44f54ccb86f20dec663c59b00da0912662c5d92061330e0428cc18036032265fc49909553246360850e98cb197c2594c35a1b20872601c58507552f9625f903092671264420c06307811e562be83988dcb18e41a3c6e1052315e433142838c4e0b1a06ac0d5198a0a2414190db198d0a0e6668c3481ab0a0c099837703b207841bd8375067a0a4466c83471986035461a81b9032e299c18e8cbf0bb60a0400980ad0af2332c3cf879481ab0d1c66180d5063a0a1c65f40d58506324406a8cd70ad600fc10e87830f6a0ddc1ba8341163a04e450f434785220b7c66c4291867a324406a8cd70ad60a0c01f821d0f06208c3c287570efa1fac8f4813317ca0ddc1b6837906f60dd43248c0305da0af48f28cd12036121423181970326065432a8c35067e2bfc570828722ea32fc1488cc08507324406a8cd70ad6319417282dd198a330c1418247042e1e0c3da86e510820c741a38cbe90830ddc1bc837515fe287c1a09199029a07bc3d4876102d10d1e06a8c6505060ddc1bd85db050e09941408c35008e0d1a372cc9101aa335c2b58283048e085c3c1882318ca0c541748cd918060b7466182e5198a0ddc1bd8375164e193c18e833f197e29cc2ed828702860e6c1408c35198e02b41fe8cca8507319416e8cc305ca33141bb837b06ea0a0c554831d197e176c1438281186a004c1a3c0ad07361e54665428381aa335c8e48c9084e71e0c411864e81ab324406a8571198e15941cc40d5992209cc01f821d0f0a1e0c3da884119b20a0c06a91d30dca0d1c1b38cc48dcb1b9466281990dc2334a372c6e509ee334a06ac75723d2324401f820717ca0ddc1b6837906f60dd409e813f03de2d5c58e8aeb160a24cc32f8175029a2d548cc87a903a20354069800e85071b0414191d384e621048e98cd8a3d718e433151d38aea1a64331863919a2120c8e94283908233646488273007e08743c2875723d204f409f91eb050630d40cb82e719890a0e26c80b103de2f941bb836d06f20dec1ba8b1d15d62c1419f8175029a33140d082830eca32fc66082910e7147ae27d8cd2980718bc6018cc2a3d3046408b8cd123ca330a420cc9104e600fc10e878310461e143ab877d0222210466181170c5e0b148f591e90ca947ae24690bd198d47a6648803f0b3e194c09e91e78e1e4022420cc9104e600fc10e878310461e143ab859f06ee0de41ba82db180647946628cd12036121442086550ca61b1419f900915fd47961bb837922c304bc32282d8999b100c66651318bb217ca601c37706f2189c31682d9025e3342139cc6505ca09cc16e8cc28643013c7fc427386ee0dec2b98273050e176c61a8281015a0c84665479587fa331a190c3fd23c909ce66285730642011c648837703d20dd465f831d123224741458c031ff2331c2b88043043a1df43c1879102221ed483182730686332c00686c10bb240e416385f30c4e44c48154003800600141398795058d300e18e8573192214e42a185cb0ba6332c05183f31806087402191e698071df43c181110f6a0b1c1a08343023a13ec66884bf19a50c866608c91180600d46628be506ee07a41b681d906f20dec1ba8255042a1e043cc91e9186a041c07989ab138226fc4dc82bb064217ec18a899913a619a48cc871522c147a66488c03006a095410a87830f6a1df43c88cc503d207640258287197e0c741a09063031e332c051810f0191479e3cf8cc6a3cb0e7466347478e8e1e028e7d1cf0431405609e90150435478e1e7858500ae0ec28f0c03f027a405410c51df878e161483551dd893241ea8edc49923b3163c1e051d78c66047423151d58afa0e7a8e9c399198d474610e91cf8ca647364118782a39718bc32951c984ae33028e3c37906f64716030823c8c3b17ec30e51c386de1aa43bd51c18aa60efc23651bf8422083c152446d88da129231fc6430c7d46f635486cea29b00b484c914ca37700fc10a51b9816e07c40d051b78afa42da8dac7292367080c29a512981ae44a28b2c1f901a2459429651b181b2036c016432782ea1aa41935157840a455a8d7c679060946b626d83db08623f228cec35f0701070e10080dd038646746d351ab829e))) (q (ReplayFast.packedGroup 6 0x284633854b0aa6010c004824904321e043cc85bf0c2a0ada612c7ab18cd30860f481d90219307e10c87850f7e0e5c6108c1f07a63612610c2190efa1fac08c80950c5a145c2314c098dc21a643314095812a0862603c263180b0de41ba883d8d420c62414c2dd02a247940048bed1aa631c401f8763012a08641248cfe812b18b4242811907120024104836d0efa1e143c187eb0eae208c2318465203604f432986550cce053c35384e702ee07bc38786892022212c02a87b703a21cbc04a84bc8ec70b7c6af42b7851e0ada050c37706f602821f0c3d31b19054616e81510086002412683e104361dfc39987630012161c2d78c7d0c2e31a23b1c3d118f90f860a88043070600242c3824d23ca082410d877d0f0a1e0c3ab87bf104620a4246884d072e0f446c287eb023218b480d813d0ef2118c232865503de053c1f086a709ca20f43b1816c97ff0b7c62e482980860024126821b23ca20a43bf87330012161c5ff85af1b0a185c6864bff87a23612414c7850f7e120c1cb83d105be36320a8c009049a085c620877d0f021e243cc8829182201143d58ce502a233fc0048587049a0a3c11582b900a62fbe076808490531df43c48c410012161c126805504561eac67287cf851e33fa3d5c37706f6176c050403d8c2e16ba018c03d006e00c4620403d982200f45fb47458b0a16ba379c2b11435192e31c907683cf15d43cf40d586ee0dec17a400981aa079c004445d8ab20a021d8c6990b7d0d0e1e483d31ac90bd614585db0501079e1bc837b04be1fc2078c74323f1002686d8009001f003c2b58569193d003e6ad8571196d002686d80d519960024103800f1ab635bc02191f7184a015c1e483b104321df43c287830e861efc3da807d00f60e5c68a81f501aa332c6b790db1ab647dc612805707062fcc1bb836d06f20dd407880f318b20a1c1448cf51a82079c18a8aa11552053417a41e797e6035466581e706ee0de4382837b06ea0d0c57f831d1a56479456f8269094a3654397845d160d0d0e1bb836d06ea053417a834323ce2c9a17ac31d06460bd42fbc7a70e890ec661282551a290a6638486fb0c49046e25284b0801f035486d80090236003a0e6c5510be5046e06a90db053219fc665837906f647dc18a823f0afe073408d82590d3630a208dc043023507361bd80d506f20c5411f854723ee436c6658d471abe304432f8259079e073214cc67f19960de41bd91f7062a08fc2bf82991a8e304412c83cf2242474a14ccccb00861f3c08dc21923be1dfc60a873307aa41aa007c0d521b60024103800f05320e0c02187cf04321df43c2877f0e6204443a187bf0e6620a41ea884d091a121c2408bff20d616bc34086830c961de42fb811b00ae47e41d783b100f610cc1ee80d123561064161c7dd0ffd046e06a8ccb06da2fbc6b18c7519d20b7417285d11a4234cc379831d0f560b1c161811b05f12ffe665837906f615fc2c2824518ea35ac0088053003a340c0a2807b01e606cc622482980121f3c8fb882890570d9c2f94829a3e2010c10c877f0e66332c60a83c70b5e301c30b8c1a8f9f010c1c1820706ee0de41bd824704b208f411f91c7239247c400d855118120a043178c05043a1df439887790ba61f3a14cd0db01aa0a6410b80d51996436c6a385850efe1ccc414882b0b5d20a63bf873301aa332c86d8d470b0a20a42d8882b879e47dc60848298f0a1d0c3be873101aa332c6a385850b4e47dc608803500ae01ec8f783ae801f035486d8ccb001e20a46a383cb1a9d20a666583c707a235923efc04318690a661238259238e30420e6c0d51996436c6a38585040e0de41bd82170efa1e143bf87910e621d0c39985b10b5e185438a85f30aa217642ed82451a96339402980610f360ebc60885fb082600d414c807a801f035486d8009039a003c41586e58f0e085a0e6c37906ea091c18c400f81aa436c665800f1a8e16140e685ae87bf15e433185590be5073686d815199fe185c6a7400f81aa436c0048ccb008608643c287bf072e003c6b9815105d231d20a8c579090612246b48d6b0c724802007c0d521b6002402182190f0a1efc1cb877d0e620e0c103837906f616148ef85af0c2a1b94241848923ee003c0298057048a30a461085470aa21b842f9400f8e2a0ebc1d885f90866199c8c6884b10021f7c24a81cd02a210641ef800e8dcb185406a90db0012477c2c2804304321e143df83970e861df439881d903c20de41bd83750dca20a45fd8c8d00c215e412285510be61b8c37081bd190a13dc5344829a3ee0ba4614479786ee0de409182d88dcb1c5402b91f900f60ec40fa814f231a1876806816885330ac430e87970531002664f8cb719a600248fe8ccb19460f1c2c282470b5e325430b8caa88230ac457543ab892612ba004cccb194632dc1e3882510521cc43df86e518c20eac6598bff1976121c1cb803d00120fec6188411194e30662ec903897ff332c651837906f63f9c107857917fe0e5c23d83fb080e32bc6538c310c7204942ec80a30096158c016805318312ffe6658ca306f20dec000803d006e30c45ff8061048a30641fd8ca68757332c6518cb7078e20a43df86e518c220941d582e919750eae6658ca3078e16141c183ab109a47fa1d5c7310706120465791e51932083431787791996328c1bc837b2406) (q (ReplayFast.packedGroup 6 0x320615880cf08aa45dc82b4c7d8156131c1f94c798a3a456263ac203021931b60b881df219d0b1631782c48ff71c5c0fb87fb235531ae1e390a298d30cf40dc41018566040241fc03f202e08623e4c207106a41443cd47758f921e122d2c5ab0ca5168e2b582570eea00f22d0c5370a82168441f83970b4644022d0c5370a8216842d291ce8e7f1e2439f4c67808647ca630c20b051e1e6a01ec56b04ae00f262ac7312051215602a885498a300ec3dc4c3f823a0b1a61ec58700aa094c1154389871212044264c398eb605b261bc04704ba30d6030808898630dac0df47358e6e1cd2616c51b0a3e12aa612c62f0ca9303628f852117fd20de375852a8c3f1c6422a9057106e187a604c6392101301e2ec83ec97ff018c1de4af98d7a062c19c4ae5867e287a531d11b225d14a603690d289d7144c275864d0a523f64343435186a241e252fd19120ed04260e98108905f016c11547538fd61d4a414d17508bd1f3e35884ce8f4719dc2b147978bb20fc23c6c55104811e2e2f183f28eeb447c10c4763862a12ca2d8c4b30b621d66391870a8b97060426b45b1896619c4255453d84b2474a1d7c585079e015c1d7446385f6090a1f2c585079e16c21abc67b232d0d161ab882e864b00ec01a8daa85e709ec0c3833284df0474163826f04390b0611582b90f321e32141c249043109ae7fe877e84130b1c405833f0ca9026e04d820904d509be088877c82a305443be82190a7614dc162878b045105463c4811102a109ae1448c408413026c1f08289185a025461e8209050a30da104c1170ae2010c1c1833d001208241bd837505060b9c62e862f04de09342c382190efa04443bc82c704d62baa141c48d05ce3172137c5710086002410488350c5e045c3be87850f0604443ab8823058a0b1c405813d0caa194c179832503de13ec38781a10d12211c3b441938ae2010c10e409b87c2025404d8d2f032630fa0cacfdd103d064e63680430ae2346c08b81930efa1e143df826f181a1eac6718791001208246038d4119fa0a3c3cd8d350bb206541cb83d11a6d09be3d58ce30706002410480550e5e026469a85d9032a0e5c1e98d36832b120c2448d3b17ca34f20c9c0090432092467e409b87c2025404d8c41187a30b40218571022e08743be87850f061e1c08887570f6a0bb40c982c70c4e1a6c2bc83470cc6315436081990689064e08b8193027e120c2448c5101a631520c9c31d186e045c1c1837906f60dd40cc833f18aa1b845888af305820024104837706f6089411187770e5e172c047828081370f8404a809b18e2347417681930f5615e4672831d19fe045c004837706f6092414791bb15321df418a81110506198a0c9cc7100120ddc0ec81e106f61eac3708ce51aae06f418e81990f9e297a04dc0430ae20bb410e87850eae026c6358193032a120c2448d2701a634a20cacc6b00120ddc1bd869b0af2065437086630c72349c67c8119051e04fc572833f15f10656635800903b207841bd8d29037a0664531828f19f1064e3d58ce08137010c2b8821d0efa04443c8809b0326309418e819504de09b42a1836d801a0b1a0cac4630011064e0218571043a1e0c3da877d0222045c0c9831d058e189c2bc869b0cc61b0429e834483271eac244848319de33c4069c63901431a6c1a3409b8ae2010c3ac8763043a045c1c1800904120db41bc837b06ea1df43c28757027e06540c98797160a2bac17882c1044a088c3bc872f0b960f9406980a101362f9c3ba479786ee0dd458e476386ee0dd418e8b1c8eb300241bb837b0f56319c18e8ae508c70a3c63443e1812a30c41f084631931151616387a30eed14f609c837706ea287a231cc9d00120ddc1bd83750f56324c64a831d0a890f861448c3085c304940a24151845215041624095a3ca025464f8c31195e054465d82e318c2120c3d583e082a3025461881510f56324a0a8c09523ca32bc31681511862327c240853d0f2e31841bb837905b2044c00e82e10caa194c387804100121c040f0837b06ea118c66284b509a6119426c87f50eb204fc09e81ef10b632542a2c28f15c1118e65383f519550b86240862d07060024104883b10461e443f5846308ca124c25a85452062329c170879a8a8b002410485cb0aa215141e08589194514f68f28caf0902156405083e19926002464a828f06f60dd457542e1851e325215bc7890455054604a81510ada327a0a8c09523ca0ddc1bc8c9f197618ec16c82e3022632bc6308483008215a42b2853b0a7a0024104837706f218ec16c801d05c2327465b8c310f56324c0a887530fd6118c2328493096a331465380990e5e016c8ec8ca282a304fc0cc8c091965025604a85710ade1d8a04ac15105ba20a415b8bff10520b740a882b7185a47946288bdf00860254004824918710ade8f28009056e0f846ca8c3518ea092468a4c7597e6010c04a4c3585be36821f0c6a123ca0f842418489091a36646c885750c76480260fc04519850f8e00a802301910f861bc837507c60c6416f824704c630a416f804304321e143df83e1072d2fee125821887c70de41ba8319008647941238263183d0ade021838323ca0024104837706f2322464082df191a120431682b705b2044c35091fd048e098c10c8bfb0efa01543f5872f08ca12d41f18cc518f10ade3508c690ab2) (ReplayFast.packedGroup 6 0x512915c2030c0618143818c751aa6042c0f280d91fb248aa92bd21905d948ae2528391245549565a0842f1665494e9088940a457181438487070e0642240ad89e9245541461c8838f127a414448e523983aa48e27f6cfed237940fe1ae905c8d1313c481f461d8c3a1a22928d0171381493e35486a7164644445af523f8e1e07bc09c864d247d49360448045021946868c28b0c8e7f07dc9048815108e1c5c0a691a10e7e461280bc34f202d492e2cf9080a02f0b4480b52498cba191a8b9c211041e084c8b95247885e48d2922cdd504aa3ae28f2c58b0b85125e06b8437092d32ee65d91e4a487042c8828ca2a48311a4323452d83f210fc296522d8aa6156430945458a3235cc355922c82bb057425741738cd205341b9870f03de1e9439c877b233234840b98544a47f0534334920aa47b201c6b9511185a2444291dc1e5021d48e60f2810ca46f074c1c04fb9829a3ee291ac139072a3a5a919c55b0c2548c62228618a45f05fc1a782c9066d48b64038820a45746c40f552298b1616fa3a0c0350e8214f2646c60d1919489e1688336a44b1c3c3268686a15313b409c85272152059a90ec15d243a0d5a911c7090e0e48867ff8144a43f27a47f5521d8c8a0c1290dc04b02891cfe39f9080a433084c1c886450ac542ae02280889f7307dc09c90ab1f71485e108820f1fe54856389921481d703ac0f5521589de1492909c3951e2e0a3c79a5169a2d20bda89bcd73226e3642674c4d703ba12923d7c14d19d11dbe06b849782a6125a0cfc76f033d1dce3d78772a42310c42218b30a0c341848de4c93821e036c6494497874a19ac24b510784ae09246eb46a58e26441a2a2c6a5044a15127d0c119107d32ee65d8fbb07963e82907d20f1dde092479550ada1be42b2907c25704a23ae275ec25b049e095475e50d39946434c13246d18e1e1934368520d8862271a280c50121ad482e30e8686a4131c5c2964f3b9e760f5479a520782ba0c12902c35b2249480e27880b71cdd433e03991848e7f1cfc8675103a2064612900c1f703ea26c230cc5a70c3147fe6d68e7107aa39428fec063084d47de1e28edea32f113c8cb5193829a1c548c291930c2e1d844259080a3e70b2417651f18a6a074c2694497892e106a8f7c3fb1ca1479e6618eeea3cb32ec7d84cc399863b6a8efc2c923b20d42708ce1104b6095c6e351d983ba0c128e9c14d1a41473e26a84cf030a41da708ceef04aa38428e4c1f72341471e38c852ca3830e5427b81391d3546ee27e84d4a29b169c8a6519d9b8e3b6c1ea8eeea32f169c8ba518d8b0a40528becb690c322c2a21cc439168d45d638c88330a591b4627a86d0a2db04ac0f551658e32113c88351598b120eca8a8c0350a7a0f3c02b8740a01b05b4806868693bf03e44ef514d8e2a40228a0c04304310ade15b877c9feb00740424f3989023ce2417c4d513991a2e7fa80fc838b1624417416f82ee45448b6416b8d16212c3b0816f038a05aa89dc3bf01ca0a8a89ad12b00da1844669418383063faa897c05f094944ae03682409b7736ec1288dc896932d2421b8b66a1f701a487d4ee39b8e3b8c76d51218622171a275c66909d5446e03584a107811cfe019873ea2271c3c819c669029a40ca884c06100be0c12880c71703ee14b27fbc14d220d08ae7fb822aa1f70c0412150d380da0efa61ec01318793b8e1e48ee2a19f42ac29650a3a1721aac82450818cd21a2282bc2dd037141460c584d6a057018c839501782fe0cda30cc7150cd218643448831908e20c27f9c0dd054520ce40b88330c313f9e35085c6987b006c042473f80aa30f439f807a9fbb07ec0dc4fd980c60efa162c117058930262a5854705f6118c00e82d8904f083c413426f8c6609ba52fcc0914bd3f168df914c9f3f07dc89a419b83ee066a2d0c0430b4113ae38784ea99b300fc66c4f1f887e4592704c56923bd37f60fa913a9b5711448844ce38b16338a64cc1f3193132060fc8c809b3300fc10c4c6b8ad231aa6cac3731fb9364606b912a9ae705e487d4d2b84c234aa192c043064911b6339846c864f0cfc193414b86aa052a6b7c1ff22f935ae0ff91409ad307cc889484d870621323cdc20b0f3520d610388349acb037c815451d8a3a3fca6b1c20f0422355e79d828f1e55354e0e981df0219351e2c285871e3d34f648c894d067e230269dc3cb07a23b5a451c89f085e228a69ac4bf07e534ce03190749a5715d434c908a9a53162c2c6870a9a4f07f48ce4d218cd20bda68dc4ff229133c62959163083533be0c084d299d301e48c94a058aaa15342df49eb80d60ef24f4c01d02ae470221dc9eb13d210ec2298bb293d327ac4f484391409338e2ea85730ac527ae228844f086e27aa670c2630115334e2c983be995f019c0f54ca78886111c2228a04882f034421f84169947334c6518caf079e329a651ccd3194637fc1e58e0299a733846578cd3194d33866518dfc99a732bc1eb8f9c99970c2c18a823e994f329c7d74caf87a632ba661c3c707a23b8a65dccbb078e0f147eb4cbb9f8a0f447e14cb38b0e08aa657c3d507923f02653c3d7079a3e7a651cca31c220f1c7034ca387a20f1470445218a42037c0f54c9989be42e2455c8ab115a158a5e8c5130a2e2f42649c62504ca180c1224c8d8c12158a642c53503a6075c26a86ff0f1d)))) (q (q (ReplayFast.packedGroup 6 0x47d419e834d06ce49a49199279164a2bbc0ba92ad0eca48c2934c1f50e2a49e491980b724d14ab63d287ad23320a3c1944fed9fda0ca289fc17d0de64ad40db89d102fa358c83e9271138a169c89f51f5a55a05f482e8d630de606dc8fa92b303ea053437f927916a602dc27b813902d21d6c3ae87a50ece474c0ce82bd02e205d419b8b24a567113482e85f50c3233028fac0eb051608440be92ad20ba358c95e92b30c2e1bcc95a907d036e05347f1913f2102338c42588430ec21e940b491d302660af490f91f4a57b05f4956905d13a14ace0be92ad20ba358c0db85f50c322712956c31124e205f46b18d570de64a0c0db8717220644fc30b844b13a1487e32e82ec836f487c4df415d8dfe1be432e86e92222141a075c1b70c0a45d40be92b3096607fc07592b3036e12cc0ff860322ea05f43848707255903ae8a481a7257a057407552bd8e121c1c11a903704c94ab68a481a72142099481b922aa4cb2d34579843525592bde06880cf15ed03ae384870724ca03aa95dc9cd02ee267a95cc59308460eea0dbd2b30df205f494f8d271aae07fc29a81b70366069c838917503fe1bfc14392b10af20c248bd85470a960bb485082d904ca0074915513f829a4024840821f109644fc13252b7894a12ba208c41116a54ad60f7899ea56705f48ba8955183e49f2958c5d50be52c863bd91c30d4e2c82957c1f901fa03440678ae8a55b2d346c88b6496132b7c5818d9116114aae4dc89c71b222732954c999220626fa953c5d5254b17c42b151c9a32e2712851c4d921462802881c71722064722951d091005942863848707250a42841224b5b86e61dec587866b16b54a7e29184b28d171a2c2955295825e11da90fd21f161927b621789eca4f329c41588a60a4d30ac48d48ae0a4672dbc1588af2a27f1d8489f523189f646e28acc05b22b148ae0228084a43f0ac456f52138e2633c28fac9bf13aa272491f899ea327074c29a51758c4249c2862c44922e9429616d8646a0fb1c544e84cc199822cea6abc9cf1aae2d9a6b1c9d320fa2db2379ca2b0de626626abc2b115d933061588ae69927005c01280c8987f169c4de4955802233021d3c62f187d05f61d3817d192603140408955095e12cc2f6922a92ab08441b2828a915b0d940a081b8915349a4218844312a90e9e18483a69147229493c88a1115a431445743a7874e05f42598c9300fe49842578081073618144548211112a227c45388a3242522a68da8081073617b4101807f0c0a334c300922b017a40e46b18d57114a49e445088af21fa22a21d3c30906220e9a7e0d1e70ade085a1d3c17d096612bc1d38c9300fe46d404085ed0406181466986010bde14346b192952455358e3848707020640e4674849d214933a637f870319d1355e3028703243e42221d4c7810f320aea1d3c17d096617b43028c93010201fc38184af074e25944b183a8874f0c441d343a9a45642244f490ee874f05f430283a7085e2d2a1d3c17d096612bc649807f24c202041cd85ed0c0a334c30a80ed048e1c2437f87070e0640748f38b4b23263f0479583a707520b0437f87090e0e1c0c80e8d571ac648aa8c9cd470ad647d28bec3c70e8945963878b6a9863037c836417d861205f4618817d0bea0c445168a1d24622882813ca2b232e2882618c311145505f62ea8c9322ca080c81380c5253a48cc936929302fa17cc2818c30a04f4594649807f010245b494e926d0baa20ac2ea807f010245b494e86132466080c91c9026a2db080c37c810305124a7c8b685350dc2084c91182eca04f020403f86ff0516061c81392a3066d45b610187090e0e1be40818289253e4a3c29a90ef0dc245b28b2c31122ca2d9c649807122ca45f418491a108862cea83cc36705164a3c6a992a320f145f6188916516d94186279906085e70d3416482f29aaf0a1c6ab5165a2ca0d94062828b03f61bfc82b9239030d415e0bf9057066d45961888c9300e217d48b2830923262ce4222917ca547084c13d82cf1fd5464e941919723262c02950c5790be54a7e2ea87090e0e041408182890be64a3c2a7857921de45b67ff909105d94596649831116d201c41848b3d22ca053458750918e121c1c093916c830f1c2438385df252e42420c1c18703054a76101929b81be043294cc25d06094a5e05485dea52b253448088c1247e24c2949c5570aba184a947c38d251d49be5378b23067e2daa649c7090dfe1c1c37c870324de407425982030612324a937d14524761754384926f0a424a4610184b28787164c1e1528f871e48cc946c0df084d4a2e38b8b668da329b43688a74a5130a3c0e25287806a408a942c06924c14a0e0f981f71411177e2ef8280a45315d491452818b260eea936c54724d949fe5b78a71067e2c9293ec2650612498293dc06d19a52c560a7814d162949e6450842f114949de495842f125d496e92d8a20a477075491d5273945207bc537526f8c2649bc93952758b1649ce2ca8264a4e315cc914517d96ce2ce42d3917ca4df1c2437f87070df234a4914926d8a92184a935c4d70a1949a64b4842f12c148ce2aa9232a4c31c2437f87070df24982933c5dd07e149963848707013b027c04e81eaa4c7019c1df5261a0fe091292fcd73166d497623484a4a4b710bc511514583a64512908d211168e10bc59c52598046) (q (ReplayFast.packedGroup 6 0x17b42f786030c021bfc2fa894916e22d2c57885630e2613bc80b852b164e204435487d71b222d8c18485cb08d22d6a275c6f902e6349c0be84eb13311a262e58469095913ae1a285ed0df205cc69386050c0618040be86ff139e26e44e3887513a621cc0fb920d2412158c40887d7255644a41ec85cb08b211a43fd89ca87bb10c443e4195816e1a220b9c1730bde0d120b9c173062228240be80eb068a06540b985ed07ba137419e8311145a0c245178a1f0d52181451185190e1e17d427591c30cd22872275ca2f0e1e1dca26ec28b0c42177c00d84ea87bb1814301834d0a5a18843f0801907160084450808521a505ce1888172844b0214132417382e606541a280eb044a29cc2f681f507ba0d34533830914ea0cf43028a6b0a321c3c2fa8a650cd2470c42886d087bb1814535851914ea1c3c46188c10c4217d414587e10bbe299c00d927d061201c453283a98cd205348e18c38844b05f44cf8173875213740f78195068a03ac2f682250e1e05cc42183dd105e0d3448b891c905f1814417892e90870844421828a87bb03ac1a2819509ba0ea42f6822507ba210e1a683090e1e07bc4218917816e46a2421caff247e2c721eec1730c0a1f8418483dd105e1c3c5818b1b0d524ab43b9c4fb10a21b3a1eec7e103de18145708ae915be0f741b781750a3203440a6877282e7181437f833d067e0a2c8008173125e414405b84350eef0f6c7324173867a0a2c1088621067e07bc30286030c0217d43f0856315c20a0458d891b122e189c067801b0a3202dc21a927d061238b4738807115fe15ac07e81730e950f76302828b04ce1f84194882f15c508962f68225067a0d345948a0d0c0a2d3428c80ef02722d5a112c9510c0618044a685630c4e2bcc4a7894b0c0a2d34123828b0c4240043f085df016e10d400d8e711c5a3994184856b042e0f7458892610f0e1ddc1128e36905f02dc21a8e488a5b084414543a989ba07bc0ca83450c0a03ac0be85f50bda0ea4387852d1372271c1b980d70a3220bc1a689c3138120be43a88730c0a1bfc145826720021f844e09297105d1f8630186010dfe1be42b1911105a20cdc0e9850d0a6914b638781ef0c0a180c30086ff0bea0cf48fa830910e626e44e38875137e158c1b980d70a32444495d89cd0d4e40ca1d4c345075205f430289ed13c50ea626e834502fa275429687e102fa0d1412380eb03de0ea41a688430a321c3c2fa89b913820dcc4e1c1750d5240cc18489be9087035c4dc43a98c2a18847c98e491da60ea462847e18c0a271a296c1ef0c0a1bfc19e91f5061221cc4dc89c710ea17b44df837301ae1464844814d22224aac95d87e089bb13741a2860516e22d2c21a83450c0a2d2c28c894901d614b4421834d06122c9c587814d01de04e45aa4843816e3922296c9470c0a1bfc19e833f05162c9c2f69001211202dc8888e6507b62d8a0cac311032908b602d822c832b14b451489c30a5a2dac1a2860515ee210c8b280eb032a17d40fa8b2314de2d1c1b781750d5214648198309161514b607583451086270c0ca86050a5a28bc5118a09143e2c8621f91168a5b4a0c421871701d60d144e1819516420d149418b250c0a17d4184852c999b02dc345452d86e61c5c2898ccd14ce299453586a90cd241242964ccd8e2e406440a8811108e333495690811636167c21f9102999b43b457f4b2594c248c45704b218a2618145a68b2914ea0344296836f02ea204439c8a0d829a0c2458841958c0a180c30086ff069a0c2414586210bda0844506916512822c2c2b1866922220b4419b817114522dac1b886ff0bea07d40a68aed16be2d1c9278515032905be27d816e941b0d3438b928308962c84506852b10221f5c511889d1436158c6c89111144d2c86904910310221f5c4828b092222158a4e1c843068a18140be86210612273c90692a890870d145b484dd14e62dc442189c3089635a24e1d0ed164d210e5b48a7316e213cc4a389490c06180407586ff069a17b42258563016e44442858e6e89bb05f44e9434581d605f437c913f1a4e358c379884309ba0dac4e18d5703fe0d1428181bf252e0a2a4e1c1f50896482440a88470e2e1be46938309036e492c88144dda27e13740ff817d01d60d9414585d524f20a0400d92b10ae613ae61e927c89bb44fc0758365051605f437c8d271aae358c379884313862c848f49297246607d426e8309036d137638b86ff0bea13ac59290b909b2137426a8bbe964b19a438b85131022470c5924b21a27e0d94075828b042205f437c8d270de6358c42181f51fc61bfc0bf9017245e0cdc67181b7057a053488191d301f245aa4e1c1f50df2349c2fa91971981210e0be86f9227e349c3798d6301d60d941458211108617c418481b71386355c0ff83450a064a5c0df49c383ee144c83e8fe30dfe1be42fa83710cd22c84666865d202e3c6437490a3138533366718c8d199a440a590c1f7218a11242cf910290870c2437c817d227e349c6b186f301d647246ab83651ad607fc4ea907d0bea06dc1b8866924f227244e692250a2a2c8442152798dfe415a8e4c6f91a4e274437c8d2703ee17d48e452698a964ac2918d0ed2031203627c880ca0331c3c80c513f861244fa417c3290f5a21448de84d909ce20ba8fac99f067e270289fc311227e05f46b186f3036e) (ReplayFast.packedGroup 6 0x10cc53f4b238406412a587c0dd020d2c1e5108b3b167207dc39e45958b2a08fa581c14f160d1cf638c873c94b72c0c52d4b0b85924232419c719106614aa4f6c01713d909be18e826e84a7094c0854b09890e4092581cebd220e36ea57fc1930ae2010c86c4af78ada3bca578c3f51e052ba617d82ec95c716541204ae18b0e093480a4ad195a236cc6da84811b712b46568848d09063852568ce05090a3802545c4831de129d602582e094b729d46f78a5b1b7d29d653a8ecf1d6129d612c824b1e11299e7b68485091a3d4a52dc259049a372a516c62d0ca928367da8e7e9387270c4e3cedd1cf2121477049c387ea39ec2468eea9147228c7a889c31bc9228e45189c3078a379a451c8a31bd5270e1e683d31e99094e2f7811b12c20d9c12949618b1615cc2e1494b94560abc50d477396ce0abc57642d385a637ac7b483d51ea10b4e16983d107ae3792169cdef07a63d5a129d23b228a094c2ea811b23061bfc37c91050be20a1c06180bd018a25840eb82d30f2e1dcc921892b1386175438486ff0e0e1be4370894b138227b4016907f00dd1dce2c991350ee50b4e08d8253220a030c05e80c5228a25840eb923b0dfe1be4308928f138e109c4e1860d0c2217c42ea86e117ca27b464682d302fa0b3411f806e93db00a410989cd828a0bb24e3c60d0be2175437f86f9083a27044e1cc650dd1270637085071296135c0a2925692c348ec8a285d52306046c38486ff0e0e1be4087852101b603743cb8cd30c26490c83f8b3912c22ab24a5c6e10a0e135c092812f05d923fe91d9145021e148493142538df2080c12986e10a691d061ab84ae84a7441410185d50236460c07687090dfe1c1c37c86e909fa33144e084a7228a48ec81e810f25721484309924320fe094c5568ebd1295094e662910504a6186c3a0894b10a609641fa8ec88e832b0c2198aba84a737ac7658f6904a623fc3a047739fe6184a17ec7090e0e488c176909106320b2417e877293831bfc37c86e909fa080c3848703228a48ec81e810f0a424a3c916929301b6334c87792b7024a4a5417649bf888611144c349b986320b6c903499f8c1240c4946425384a6443a4ccc4451596285c568924714b525864a5896104a625962188b7a92c3252c2248252929f1a6c259494ba21e252c4a7824d1b8a0fd46e0494f9ba60fd46e74253929e094c12c8eb8929f3bbc1258f2a9297380c1fa8e0c900f201c6ed8ddf07a23772403cf3b07ae201a48dc91b1bf637cc1e88df69237246c1eb83d51ef5246e7bf83d31f25241e10992a292070104246902491ff015c02a8f009153191494a48a387923d6a450c4ab24ba141a11ac8a1046a3d5c1e28f5c91433d447ad83c71ed1218e222842f1515210e0ee84ab0a0e130c2524831a50649ca417ce1b17311cfe75384811d3510e65a4844f087105f637f87032491046e0be873f06ce0a2c90b860f04ee184406e810b010201fc16983911fb21c0c18a8c752472046a39fc73f02fa0a1c12e8ff28e7f17540be86112072485c307828d048e03b437f8703207a451491d85f1216e43e405e82871fe608bc118927b05a60e4445484d7094a228c18a825f21a625944b0873f120d05f62f7817c8c373d5c1fa8f6286d3404c747423587960f447a6417d8baa05f41b4906d018a0364085828b20f20a020bec315061205f418885f524e208d4038861b00fe43e41b3820322da0a2c91c9079030d08d693e8265228a49d411a92912141201e1e98f368c37186c5168b6d16d207dc22487e18e32431a30dc61b2506409c3ec8717218e468230dcb6716162ce438a85a70c351cf639e85268fb31f64222844916711f6659d844316cd1ede0f7819c8c374204418861a8ee706340f546d18da210041fb8f788da33e2c1fa8f7c8d1309d40bf8353067113ae3548175033d13761b3827505a242320cfc19f0d9d0ea616c82ec868b183c32e92a685a70d9c37f8703005a4a9c32e82d305da049432341959ad2218c1944173a4da4ac2075c54b05b102d60fc8194811f1bfc0be83450c02180c30281730df2349c04783a90bda346c8a484d901d60d9429684eb07da17bc34480b50abe24bc49a893d068e10d432684dc8d132d344a8926516ca158c3ec9017100e35cc59444eb92922d2c21a8af116c6158c6c890170fb248f459344dd87b63f3205ac3650a5a180c30086ff016a158a1d4c173068a023c2f786f91a4e1814301860102fa1bfc4ea89c710ea274c439870f0bda452468d856309b227244e6864d0d4e1b2442c87b71ae6494205ad01709b9023e37c81731a4e0d1430286030c021bfc2f785ed09d6023c5178a2d14462274387889b143628a42b181f9089613bc29588110fae36448948a2707b21a22047c4eb068a17b42f786210df205cc69386050c06180407581f5011e2da44a0893f16d6158c37c8d27168e14648b286ff06ca405c1458b230bbe006c93e8071061217d41d48b0a811f13ac1a286050df205cc6938621089607d42f686030c0203ac1b2828b0a5a400436892092206205c3a787730bbe004c047801b004e49f42b18071255e0c2431381f5241220443eb91030e2e1bfc2fa8b0911fe240c58185cb016a3c7c8c3839b243205241fe8f708ee71bfc80b922f120a4222368c3450c0a05cc1b280eb0516400429684eb0df2349c225851303ea))) (q (q (ReplayFast.packedGroup 6 0x2fd428883d307a20f14201840107ea30ac6d18d7518be367c6c1858f2056107442085d9198a127c262870b203a1b7c2f9426f84de323c28a851721b63584020840308020fd462f8d9f1b0617645f28d9b0232120c23087370f7a32f41cb4c038a32145c6014cf7a126336a65ec5711979336e28a851702321182137c26f216a358242ac125005909be65e85711da630ac767826f1aea015c201840107ea317c6cf8d831a32012c0d980a304aa3b1a137ccbd1da630ac42a8cdb00da0e3410780430ae2100c20083f518be367c6c1804b0146331401684bf05120a1c0918d9b1a8a33dc1378d2c9da73b4c2018c5e9da7011c5fa851108020fd46cf8d830366176405190390192037c08292209da3115c3f2c7e50f01215668c85711d9e03e442a4ecf87ae0f4c6d183211ac10a0e2b882829d8f00d406480ed20453af63c3853c9d731c642954eaf89fa455a753c5e721e11e2e056878a9d2701b47494ea58b7616dc2b14ea381be1be42154e9b8e52181429a81d7085536c66d882449d27166c1df4e8f84860c0c385476d82ea0ca43b691b89d1715bc8e84e85a39a0872740c1f500e6404273fc2432015038680080e107e118f6320863d0e1539f6339870b0c8212926d3c797200203860708da69cf741cc2c7926300da402a73cc6370c6a1c2a730c25f2115394e0a08143213138b686082871bb938ae2b985be8cdf04e40b49021092919b6337866d0ac538562f492a49c071814700c7290c4937be0fa916e9bcf00941f9446f88de135a6eec0dd18e937166e28ab4882310444e44ddb87764a046e9c5970e15372e69485be998333044e24dc595360ac44d54dbf8a520aa430892809b7746fc016909900c20aa2155c20f055536e600b801f010d2d6e5ad8ea49b6b3d447b384891d192a2e5458fba9b67154c93142fd85fa3d547b7848d1d213346043805d00c610aa033c3c100ce1e3a632c1d703be03147ee88ad028646c25bdc5e107d92dbe838844913fd2dae2de8b698e4618925b3c58f0b852d96103824b00aa162e66882148763162c1d84b6386b241725adce97078e3a825a5c0ad23d2466c0164b1b94d62c6c19f8b4c9553293c55c833f155129fe14e8a7e96271c643898b6e8ee71dcc5594b07891a2bfa53ac1b314e92bd60fa92b495e31c549454a678d6246ea528c67b2439293635e911093d317fc87b49c38ce627a24cfc6b7202d1406358850088db166c895415782ae11b2430c38f10c105260a681489333018c89749618c422582450c015003a022208dc5ef02351f6e20083f71e9d1dbe561844915810d469078b0685ef005c00f808884a7018c669419d9d962bfc7a8418787ea3d0208dc6f902361b848d98c6482bb2ab459d82af15cd046e08d8253231225840ce85d500e21b0437f86f90bea0d9c3749143114229fc0ae82030a0613f41f991831332293433f830b094e354c0c3929d06a22ffc15e82dd08ea270c3ed8cbb241e479c5088aa10ede3f042b781ef05ed09361268e889333175408d82532312057437f86f906ce1ba427e83f30406450c4508961033a293418584a714ce2ffc11a8a508fb72664421899f0fb60f141e88e61032e3a8a528c253023629fc5568a51160d299e306884125192946101811b04a629fc6a9818706a22ab416e847506d22c4c57a822115e1293608d825314fe1c0c18c91df030d057608d82530dfe0d9c4509189033a17540ae81fb20ae0a04145415d84a612cc185867f0be2460c08d83672286228453f918912c206742ea80710d8220c44f6928f149a0a2c6a9828106a2057415e92a7191a164c5288cbb1652483c8f38a1115423f042b782f7829a1e0c0b688230eb6193c3d2862905ed29362fa82530dfe1be437484d9230629344f6811b23122584947828b0baa0a0411a815d0b264a9a126ca6707a209345454b49888a2f0a450c0dd033a31d4450499f9382267c4cc4b47808e488a4e0c3c507a23e1a450c2530c1e18447ec86ff0df20d9c374811b231206743cb90e1242e354c91c85f10baa1bfc38188a1138200649534b29888a110c2178bb295c7164c20e8fd894ff0184571486387f63992421c86314fd1f6e3ed819710852c962428e52830f48e40c3828a959b38b41fa8e2a95173f6c2418eae941b416c571424d89021234506824d1d51299e74489c7108609347da8fba94ab28345458e80941b12042468e7c933f3c3c768824d1efd210e73c8e85049a3a723edce331c52093472b436994ce0da47b6461b94aa3d2a1cdc405080e3d4217ec2fd1d26121c74542fd891612247ac419d84a601c408d87090e0e1be42fa8703016201140818105230602244b0801b003a40dc030806302e2210c29a907109fa0e6c91184d90dce1b84662899f031a0bb417e828723be0b4415e9295094e429c30d89c31976067490792551d1209241288a0c833b2844550876f03de05340b6875b0eba1e943b387db033a2b324e1caad241e2c94744824913852c965c282af15e9186e11a8aad0c362c1e7658f69049a3c1230dc61b15e2093476483f51d8d2bc65788efe94ab3b141268efc9087094c08d80450112018c08287090e0e40dc37f86f90e0631941b380c510861ba2528caad0fb2483a526c7d9160d1dbe3b78a53085e2942525d1cf0f2e008c83b909a8edf29545288a4b14a61dbc5264a7f94ee) (ReplayFast.packedGroup 6 0xe3c00680c104de144423883991aba2fb46aa848518e6169429784a709fe372c32983f10c0a1c2c2d786e5802e00a40a24653802649622d2c5a50ca61694060800d097e0e645f68d5d098a17641c785110a260fac3a486e50e751d264df895e8e770e3c2d7815b094a163c20e90050b7d1b965f6800d1aba03041378511002e00bc650856f0be61b7c6e58d290cfe3a1442f46538a32144c70d8bb28b4b13142ec800d01820e646ae85a517da144430285b08b4b2fb41c785190a22144c4b385af203911c626284710b4916be2c686730ac5169600680c10a3214442898b9d096619c41cc8b831aba2fb4222869d0e1618145e14471898a12fc2ec800d018209bc288852f094e0e646ae8bed1aaa372c6948d190b8a1fd4123873b17da35741c785110dda407468086730cf6127c2b19087121635244ba88a719ce4a24804400da1b6003222bcc8d084a10ac05180e700590f9e2ec856280f703041cc400d801a01ec137856707ea0f9c201840108ae028c2388473091a159c1fa83e7014611c42ec838f0b4a2f946d18cb11a1e012c0d980c901da1f922d2c5171b26321c6898cb50096049430b87531802308c031849912b600b2239c4730fbe32d2239c5d917ca1f7c65844718ace146428984811aea3464017804300821fb465a8c9718c61f8c0d9861708e2032222bc3f507ce17642b385190a26315c2398c53090235d468c802f006e1fb45fc87c50fc630ec6018617188e115c0318bee88e712fc69a80130046029c0558bdf0a22366c239848d093a30bc5fa81ea87cf0f9c2018c4887cf10042b380b11952010c6ba8aff025312346248d7d1af629d463d40998a32145404c85d307cd02ee302842880f7003465080bb182614f46508259006a09bc2b3877d0f0a1dfc39887430e66300c6a481291aaa12642948cc90b0e01542d7844d00f504a63c287430efa1fac28a85170c5a119c0058d6100f502ee650800d017635540948c32817709bc28a85170c5a169463980bb1a92300c3e3873708ce047416e8d1e8b4b18b42b385190a26121401f8d190fea1fb43f587870fc620ec10c8653048e16a4045847181da115a05dc06304de18b428a8517008e02142388467022602ea238c0ed0a32144c3f687e3194902ee0238063010a34cc123838d000a047468f8213005a46c405d8d451a5902ee05d81fb02190036060826f0a2a145c1e883cb07ae0e646a48c1300c632840948d550c5a169423e84851ab231cc6998047010a03b42388145031e06cc621803b1a0a1df43c287eb0e92119c00680b888e3091c31685670a2a145c08984670dca1fd2094c06317da24cc24c855317fe11c483b8185002a04a404284ab040614822d2cd190fd620ec3fa87870c5a159c2d28c7318be34ca060c57b01811fa624c8d928b4b00fc2d247538a32144c3f445a1803a0512060c26f0b421d4c2b98d5d194203046218d010a32144c30b8c5101ee3b423f3c2891a611f9628c85130c2e095c3f28456818332843f38c130ae635743a985651a02095c10b877d0e62300c0608d488fcf1d4c3f38d6181f234023f3c5731aba328429e87850fce14642898ca5994a115a3f2c7e5042d34166288d0097c711f42458be31aa91fa607c84571d7a1fa2652c6171a0130ce6a4858518061cc4412803d1a012f8e8ee8c728b4309bc6b08be30ea6152c2b28401196a010c6ba8d9318024774643848d0b42168c6894c01808635b460187cb0f0e1ee46894be3880634146b0826f0ea615946198d9f090235d468c802f006e01043f687c518060fd42a7854d0a9214445f18c0118c6329465480630366028c81c802d023e32f26cfcd05186615246588be507ea32a2682cd6104de1d4c20183f50aca010c6ba854b0a92146428981930fbe1df43c2848d0e621f9c6018d9f1b4606cc76780ed08ae185c6824ecf80963b1e1f181449a0b34145f28d0e9b4731ec5f28c829b3f314c61791dd188d358613787531ac1366e28a8b809b07120468c4d618aca360c0218d75080235826bac4811ae9360e2b98cb89ac3100c1fa8d609aeb0e5c8498d189ac315242b98c5b1b3a36045f28d969a33145428b862d08bd1d4e2a485470ae61d4c1e983d1078a309c6b88fd92236018c6b08bf3080610041fa8c5b1b3a360468c84c720613586915840318b51d4e2b985470a2a145c6ae83cb07ae35246098063108212646aa862d0ea6022c0428247005e011c6398ca1090a117c6a2c7f304351d4e2b98d5d079635241eb8c130182310c2a38841093235543168fd900c6446c06f87531a0234b43fa878718a23282696c5150a2e119c0898119231e31ca2d2c5a504351d4e3168bed0a9e153428a85110a2e063c0fd81eb227a00bc0238c73090a117c3a9901a8183151c4208fd900c62fb42a7854d1a5a48ac06f80bb03f60302696c0450a8e3f64031911b17da153c2a685490a2234b46ac8c1f020a346404e802d030a0fdc8188d4c9a5b01142a38841093235547ec806322362fb42a7854d0a9214542888cbd183e037c0828d190f1e340404e86050c2e00b4090818518e612145df4d19820a148265ec0452062107c05184c703d604140644c8f906a31cc64790531825323e02281b3028a228462fc247042d30ae051802c97eb06b4170426f84de2fd486d8d6107a215cc6d14bf597ea436c6b04bf584de)) (q (ReplayFast.packedGroup 6 0x455c599803701820e6400680c10a321114223853310be12a429a91b303ae27cc091c6050f1d00de0608037024611cc8ab84a70742115c3488b330a32144422284470a0e14ce4f291b5173d141e1c7873b07d212a429a91b303a6076443f89f30b4a16e481a84d289531be439489f30b7e037c2834457806e048c23984a7074203041cc838f001a09bc28c85150a221f1c22b84a90c9a187451b8a311472227c1f4871f0d6216bc29a917503b21c2a22bc26f006e0304091847307321f1c1d0838f088a111c1ca8d5918e611f42028d550fd2126409285d9198a0a240258861207211a406f8e9b1112115a254c399094e146428a8b9516fa0fa425485350e521c7c2f944a98a32129c5be8515172a0fa44b1851103b214cc0ff85a515021f9c4534473806e00342398d9d095211cc00680c1137e00dc0068473080a36723f3c481090e364a239c123006e030413785110a2611cc20084050fd2028c8598bed0bb233143cb87e70932126c2659179203a17cc14486e910c2340439080df1aad1f9e6aa847d1a321fac41d8ca10fce15bc23e86c714591fa686d8c4288e703041cc803704de35642018c5712ea09bc2b68037024603046c987e912b635b402583c5190e12342394975890234643fa8787196a010c40d495b8bb240e4662838f0a261264235846922f2115c143820f11ea33cc66a828f1a250e8600680c11b3a10042028d5d0742316a42fcd9d095310046ae412392ea144c28b8bb910be14545e483e912ee00dc1c7800d018209bc28884a91716131c1cc81230cda0e5420e8d5917da1a744ad8be2937f42dc62d4975806e145c8ab8b3510be00dc8ab80c10a2e111422389752366272a4bac5150a2e1ca438f8bcb07d217ca4adc6b50e15242e28b8447072a268c453c4f71ab1217e01b88358a32145c5ba85170a2614645d28445088e2e9c8da89e68fcb145c2898519174a1c948d98b75088e279a2d2c38f099611a42d247e38a32144c0918b9c8f8f12342458d588e77171c2e2858f1d35187637881c9039e1bb430e46918a2a2d3a238cd71078a357203cc0790e750e7606f842a82473674243848b1aba0e7464540378246146428a8517006e131c2388ba3171211142238bcb1aca27da263c5190a2e144c5d28b8b088a111c5e78d6513f111c626384bf006e048c060826f0a32144428b853109fa0e64238869117362dd45d58445072a19345d38bed1a9235545d483cd090a16f46098c73206e41d2348c123006e12fc060839908e209bc262852f09fa0fa434886050be51d665bf844517751a462888517085607a406f870b0d221b943a98447171e19345c6475393fa19344fd46e596fe111c4f74471801a09bc28b8d971ae2357424083c516fd00de091838f0a32145c2898471097e13143728753174a2e2c20e80370eb21f062228bce8eb3145c289897701821444258866d0eb100de00680c104de1bec3e38399108200da3a9c4c7098a12fc091800d018209bc28885310a5e0e643e0841f083a1f1c88d884103d600de5f68753006e2f723e3c5110b1e165c5f9870a8f8314441dd8ddb0b1e2fca372c55107d20eea238c1230a2a145c5c4844713ee176428b85150a322e8c20f8513179240c463a4123871e003406085150a22144c2ec812308e21b941f683f300260094053879f1aba2fb42d787c108560fac2988b91088a111c5eb89ff03f6407436b850a8f83145428885130df21bfc3028dcb094e1eae5c887a3888a2f5a372c1230a13176405545078b1e10aa238c1230bb2141c23880ab81560fca283c123071e030413785190a2a144428981d503ae0764298897b175a141c372842b093e0ed45de848d0902320c0d685088e771bc40e481cf0dda403a284c509209e12ca372c703083a1292283c1230a3214542898531175a075c24c842b0c0a2f5c2828507089a07ec5b74471824617641f6847109321b940f4870908551b96238849d0bb214440f580a71a6911c609185d904de1454288903107da1f8c240840317022f7c1e28c4707d7128420f81ea82471764006826f0a2212fc26284c708e215b43e383eb0e7614c429784a709fe048c5f98d970f5600346cb8bf3071e030428886e50f82056c0f5841f0842129473e87a28f8309bc2b6800d005e011c6ba84a387a6309a091c38f018209bc28884a30dca16bc091802f008e1d4c6e586050e151d4e2b68bf117ba0f4c6ba41238dca16bc0ad8145094a048c2c78752894709bc2b68393071e030428884030f821f942468041072e111c04d8dcb0c0a1c2c25185af0a4221fa3f2c51117c21f946e547c18f761fac3e08d8319051f063e087870f761fac2468d19106a32c23f2cbe10a22100c617901d093e16bc6b28c928f57322c0208d7508060f141e98c5b1ae2309c2508cbc8e771f1c1f5826f018200342ec8471098a12fc3d5848d0902320c6cb8bf10e761f8e2018c528e77144428981b30096143c2f787490e751eae137800d08e20e4c25f84030f561f8c6cb8d190fea1e1c0c98cb88f57144c1bb8bdf0f5602545f38be9165a0a2418e8bea8fc70e3c2ec84c50182144c4b885af0a2240743efcbc3088a2e0a3e3c26f018200342ec8471098a12fc1c785190a22144c1f89039004a100c62d8bdf18a616bc240901d0be613f45ce47538c8e158a2d2cd290ac511c626284bf0bb2) (ReplayFast.packedGroup 6 0x309c241847b19163674023853107d63ffc0d28144873317841c7857509a109a60ec8223868e14d20bec13b096605b600685150a26129c4bd816d08560ed41f3416d92f60e3c3308c8c827700340be865b0a261bb40e781c90a2a1bbc378800d073218e431d86270a22145c0b68983130a29242838e7906f60de41bb800923da2fc45f48be707622bec58b8b2f04460474233813b04d21cd2283c5150c0a133e2228bda82db144c37681cf0392145437786f1001a0e64324851102da0ec473c86052416111452343b185d22f820b6c5130dda073c0e485150dde1bc400683990ab212cc0b69031253a133a0b6c1330272003432486f10a2a07240e786ed0d0e212c3b0816d1bde01c41d889a520622c8a1d8c1ff20623fa417381b8873315643248b91094e28dc5ca920b0d0e04cc09c884514fa20b432e81ff172e40c47f484f518d21b320bec00d0c7218ec32486f10dde145437685130f1e18141cc8b91094e2e543438845105a05f45cb84f50d910e66006854b07621e742a583990a0d1e7600686390c76189c1e887e71a9a347c3ce83f918851f9e2a583988f3b145428b8287220a35346aa8ce7023a119c3ce809887cf0e3c2bc83e68fc715e4006461d8b4a1c2c3c7867307d2158a2dbc1850059107e0ef841f09ad13466f38562899f111c4ce44c7888e280a137c5190a2a09bc2228b7701be11344ed426f8a3214545d78b9301be111c50040bb873e042a01bc35d0701003601b80bb0a321454289800d175a2e44137878f08a7037c22389fe84df144c00680bb0a2a14645d68b910c0a1e8a060c425084e1c0c03dc1e50949003603d8037017600341378605072203042898453098e1d2430e4453817632fc006426f8a2e144c3c7842501be12644fc844717150036137807b017600dc060851308a6115c1c6800d0f1e14cc0ef898f08d31ac426b400d80f600dc05d826f08a6115c1db838d001a030428986ff0c0a135c0c4818508d2257c5cc802d0732141c22691e521f22772234c0370dfe172c03d81290c0a02ec287811b194d114e28b851317a62e2c35884d703be11143c78605179d09be05d84ab006e114c06080bb00f6144c22b838d04de1e3c29980df0d6909be05d807b006e09bc22986ff0b963242229c0c1006e02ec03d8513072212ac24c8469084a4a3430283a1991a257c4428453130d09be0948cbf084a109c37f914a8253133c26886ff22a501ee1d080bb006e0034060826f0a32145c2898ba512ce25a43f38bb70c9a2ed4338807b0fc604a426784d10b4a07742c784a4825309bc060800d0a2e144c28c80bb174a0e843f38bb70c9a2ed403d87e3148200dc23485190a2643445958b7912d2259c0948a8921ae1ae47528b28825313e43f4407b8a32144c05d8517174a09bc1d087e7176e19345da85b708d2130403d81288f8342242d841298a2602ec28c8517174a2de4338896912ce0e8401b80c104de144459481290e461f023f4c1390fd120d60c590f48fd3072437684eb867e13aa2dbc5130176146413783a10fce2edc3268bb516f225a44b38037001a030428783991652172c28385b70b491f9e05d83a1006e030413785010d621f9c26b8399030a144c28c8a89148204a409c8d4d18e60fe40a2804b18851f9e28c8513017603041d086b10a2e2e9424d84690f9b1464289896912ce14445bc839916520e5438e87c1a1122fb438543a1817614642898b9d07421f0405d80370182144c3e3c971170625cc299860516911f0605d87538a2a144c5de46b592be111c442461d88d23232254c1df084d0e8628b8513017600dc28c8ba517160e843c780df088e27e21d0c5170a2614645d286050f8102ee01b85190a2e0e8430e86b509522e6c5bf84450dca02ec5dd46b58b5e146428b8b8f175611142238bd5017627f2254c61d074200dc28c85170952074c0eb8531040a135437f878f168512a61d080370a32145c2548a35147a11142238a450176266a254c037074212a4392861d1ade14d439d83130d691cee28c851714f62a1c2228447152602ec4d146b58182187426c83a1006e146428b86b5067a0cfc58f8937166a2d0c49c8a4d088e323421489ca8d6b04e437781cb03921bb40cf461d874200dc30e45af8e3e16ba283cd8107ea3572254c3a1006e146428b85070c3a13f435a8b9b0dca12a421446b58e7609bc32686b48e77146428b8ba9171a12a4223842913f51ad613785190a2e2e3c5d58447095210a43a9461d8a2a145c5c485170a2a14645d18445088e2f2c05d89f68a0f0e8428a85170a0e2e242228447179646d44fb4507806e141c8aa8c848a0f20d41d0c3a101820e6428345af89fa464c5334507806e09bc28381298802120420183f50251141e01b826f1a9a0fe41fb8c430a0e3562299c4250f1e12641da81df0b4a135a283c2871942339c2b780990f9a323a22bcce908490e8601b80c10a32145428883a10a5e115c5b98b8112ae256459984fd06ea12a4212849f076a16ba22bc3a10a5e141c28c8037094e115c29980c106ea145422284470c3a181425484fd177d187628a8511084a10a41c6849f076a27c443f85af8e16169635a86b90ac514ce0068519147601e41888ac68a0f14645a0803707421a4427e8447095210a44e444a9818211ce30292b088af2e842228447178e02ec4fa43a1894e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac42d7853523660e3c0e984d30c720a443ca85790dc6292c3cb85d909360094051856304de088c0be8603108613dc643819718ad0a46329879684d304a40e7804f001a15e41ef86630e5218dc31c91f0839f013c04684a70fc904a6027808d001a146428b8795039e129c34c8b7504d22ffc09441cf801a013c28c808d09fe13f43ca85310a5e14440e78a77150a282c5468843088e0e5403c87e313422fb452986631cf21ff40478d00839f146404681cf1446003402784fd0dda07240e585190dde192404684ff039e1f8c3318b4d24aa0e6419e8a4d163509be046851916e6111c4f241cf96c6013a0c4c1890b6d05b60228c2a809f003402786990965013e046804f039e144c28c8b7902523f642a98b9d0a2e2e9424f816d0a2a2eb4006826f0cc61ac43e6426f8d360032027c513011a146452084b30a26023428c8b7904de2a240b6800d0d322e74134813923aa1e7c0278c77079a2ff2137c1cf0a32144c0468515175a2e740b6896912ce14444eb8e1b16f22ecc1ca8bed04de156435c87c084df03140468c4307f2353483680a707e1073e3ca800c82fb34fc698848918dd05b600685750afa151c04685190a262de41348fd902510236006808d0d2a05f40b6871d052105b6006808d02da073c046800d22aa15e436d9130839f145428981cf1722073c04685150a261e8c3958b5e839f023438f81cf0cfe05f4148800c839f073c046800d0a2a144c34a8bd8839f023439285150e52133a0bec08d039e05f439687290a2a2d842228b3682fb05f40e7c08d001a1a54259417d811a1bd437c800d0c7205f42a587290e3e44c20bec425083e1e3a0b6c695018314bc259407b80f610aa046c513011a073c137816d0a9603043e387528183073c04685150a262ef4006816d039e023428980c10c0a1f7a060c6350c7614442898e79205a47b45f38be9165a0c74060416d84de073c046851307420ec44b887e3191a14cc1f485630cee05b40be43b187220e3c1c684568743073c046875284df073c04685170a262ee20e7c1cf011a145c3ac81cf011a145c13789ef01be080c6b2901f0b1e2104087426f8a2e02340e780ed0dc9073e0468515094e073c5218b81178201e456783110d2101e62d58078839f00343ca81cf09fa129c2bc800d0cc614441ef86051cf22fb41d884030266026a0e7c08d2366455c4e4853503ae073c0be81d903a6455c046800d0a2a14445a7915d088e255c2268b850af2181430e41cf811a46cc28b86e481830b9c5f5408d818219fc04684ae82cf18dc31c8cee8277062c35e8336818302340608bd10a2e144c1898b5881830234060813b02ce12bc046800d0a2e1a64222901f1489059e046800d0f2a35bc28884af0d1a1a6413481291082151c306822302ce1cec80f913082cf003434c812900e235bc32481c9039e04e40b3875d0fee09bc26c8395092109be8d9890a84471ac427e870b03b214d209dc00d0a2e1a6c5c640c1811a145428b8bcd171214540468517001a1a6480f84451795023628a808d01be04ec0608223094e131c5ca42238a2a144c4ff8447172103062898515027603045c8813b011a030428a851308a503060068795044602340eb853509b204ec07380df03ca003432486f10dda09bc2cf868510961fe41d083eb01820f146708c16818319242478c1308b2021425280c1002e18d433b83e687d70f4c1e68d488743003432486f10a2a07240e786ed146e276c8068073157e0c4459b426f811a04ec80f826e844702340eb85350cfe07a40068511084639e41a341298252128c6ae413b811a07a40eb800d0a2204ec73c83a1094e088a1d0c08d027605b424d813b011a05b433886fd03d214440068e7903be0d1c269416d81be07a40f285110e1605b41c683b50a261ad43f185a482db129426584248277023406f81e5001a1c0c21184a5072218e40b684a7027505b6381808d03ca108c252800d0c720e4421080df03be04ec53387e30cc504ee30285130fc60e82094c3d107ae304a046c08d027605f40b68129084e0fac2154129801a04ec2398499093e13e420e86e1025113e6358800d0a221c2c37081e109a511ce046813b02fa003423983e902da1a641f5857923f50fae1f4838f001a144c30287490cb105b6259808d801a14442538795011a0fac0b6800c88e71e3c3f18472873313e48a7880c811b003409d8795094e13f475785af0a6a46cc0e9808d093210ac74d8399138a141e2268b3a87d710ac24c85790cc639e45f88bed09060ec20b6c60507bd04ee0be813b02da1e3c21386090c0a0e341f58506899f133c5ca43eb894e14541f587e3088a25fc2b143eb8a2a0faa283c6050a2a144c3d5416d871e04ec00685150a261e540b68477093200a42158c8d0aea09a45c884a707d70fac51b416d801a04ec0be87950a2a05b44ae83e688e315d433143eb8a2a2e5400686490de21bbc0e481cf0dda482c3438139108a29f441681ff20e214d45cb84d90d9105f630683b5085505b609d816d073210ac1da817c87330034302841d245209a623883d1079635220bec42b076e05f409d816d04d20f441eb8d5518260e6429882031ab2021423f804718e50e6609d8223001909a6215849f02760034288826917da35741cc870a84d310ac24f817d027605b4006851107a609a438583991b2e) (q (ReplayFast.packedGroup 6 0x19a4333890506ae24e220bc5ef0295102e3bb84d910ea07e4216892f086a034420586eb08321f5c88a440b90ea10b449784350eee136406881f90fa21fe4205852b0d1620443eb87e9082d1fe6216892f10ea034421a81f90eee13643e887f7127a0e3c1c880b7118614042e58951126a1a8c389852b102620b4204c38f0722102436484811f8d1fde3bb8523029612d42f785048fa31f443ea87d7102e20dc20c4777885a24bc43a8435004e00641c791ad127a1f3446180c92405147613a828a8297251443a842d125e17e4220877712821c643fb8223085a24bc1c8851d029624f448e84db02f11fde38c887503f217e422080d1004e0e2c00c88c3019213c405b868b19e239443f4c3c912551dde43a892f128a11041118875004e00641c790710b5e230c064893d016e1dda3f3c4ff0f9910b6308842c8d4f24743538835127910b61c6838f01d210b23f2c55f00560bb418582d88fc70e341c7860508591f7e30284248f9b06048ae41bd82f605040de47c79fde456a3aec75d00c6022c85580dd0f723a4c7f7929d0f830c2c25947b9a2b6334c15447ab8dbe1b5c38547a3867e3fb23cec4c903191d76024808a8c1f183c312467b8eba2b5a024c06321560124100929b0092460c03183bf0a8e15448d185f28c3b0b24182404980c64624855804908da18745ff929d0961187618c867b0a7226e416482f48c1f163c84744ab89e607cc833443989821afa126c6370c6a0ff410cc2190492183a10cce3904ae3892024cc0d00c60e3402487230f1a18947f8858f2056210406f81230bb242ac8c482f7021a076430e83f28093018c21c80df049a0864024424d84024932024c69b0872018c855929d011201240ae907508da12ac24c824d0872018c855929d186220c43b9830b0f390936907824d0ce11e760ae807114222a845278ab5029a113c8548ab0887311b41d1902b08722ffa3c9ca9b13d22aba21cc4a706261dcc21c8351142207dc55a8a9b155e471c8b189e88f1b18141294439887205723aec9b105622a723acc5d50bae1c2a3a9ca0f0562265a3a4c1d503ca44741c041cd8a8e07323a3c65d07bd1cee172828a8e6b17542ed90cc8de3456c933900105491b968f4834d16951b3631c84768d732adc5b682b313a51ad68ad90008d230acc5584685953e0ac44da403d807a447c628467195d60abc5a946598e46013a31dcaeb055a272231bc6371d6a094476f463784ae092478d46358c6a095c1248f268c6b3ba41288eb68c1f094471745f7909217dc577460983ae0aa22fbc2ad13a116ee05f86528b6f181c04745ab8dee1c0c31244958ae2319a1e1c6050785107e06e82a88247037c09142c38892107a0a7c667029e11042fc80d108320b0c24a45398cf6481a299c82923c5147e1f984d50f1914462f084c507e513e62dd866c89ab1e2c85f83ee81e303c43c244d38c72133e25f8476899705342fb91d2898f05d419f81a0897b09648a844a395720acc4ea449183de444a247cc2d1cf111ce28f912c88af154c2a585c488a718fc16c43b18e2220e20e3c54b0be505e61ed86ab02f235cc1d88809038e1f7420c441f89e21cf220ec04710a90fae1b8814d0ee10fa633a83e7859a0c121d8c52b21fe12f21d0c43f1ad10e6635b9226816b112c05a436d8e2246f2175c5950fe2189215fcf591c8a100c7b542b7856e41a477342b787f2100c76c42ab8bb20fca148cf7f1ef60f2c7bb426f88060ff46bb426d8aae153c2df42698ad22bda05cc03b043a1d1c05c422b8aae153c2e042278aba153c2f942238ab615342f9420b8aa215242df415184220aaa018c37b0e52181c385400799fe001c1058287188233fc1bb837b041647a46a583f91a9d001e64f800706ee0dec0188ce523d2176c1438d4b050231041c3809302a20cf40ec837b06ea31c478e819714c10546620803b19fe002412482dd1a3a088c10a81510efa002c3c482268447310401d8cff0012092410a877d0f120444115822305d218bc6af422b8012092401d8215057e2d94608822b01da30f2115c7810f320ad2111cc4119fe00241bb81e903b20dec54c82c7001632cc6ad82631822041c07989b6806333fc0048c9f04920cf4133828b0162025404d8d1d063a0ba46af856f0c5e085c3be879102220db4136400799fe0024697828519ca082c0038c1100aa093c1448c410062023464f400799fe34bc00382850416339400482891882327c111803b0492352c3cd87910efa0852003cd2f1ab6001c1448c4119fe0a141058c9f18a21e043cc81e903b20c54086800904a20dec11580f71a9d08ae4dd8c3f0571001e67f80091ab609446978285041633941158d4b0f361e4c3c88ffd0efa327c00387b8845733fc0048d5b04a20dec1ba91ed04162a6a111d1ed0162327c00481e903b20dec67f820b0492353c086826301ee269a10cc57316cd082e004828f19c9073e34c90ca8377082c048872e82fb112475c408d8122023429c8537045609c2046c219011a1df429f879104e1023615b821880f30dec307870a809f4224312400d8a3200340468515009e145c5d18b77094e2ec451f807915920c445a2416798ca41b2094c58f0775003609481cf009e0234006817d03fe41c46b7818102ce1bd426a86630a9240e46b582eb037505f6094804f011a003428882690e3e) (ReplayFast.packedGroup 6 0x24720f6c42d125e066c49e81db87b624d40e8c38b071e24ac93b8408833713f422d41018236439a043d0e100ef01dc043819b03a20bbc0ed842d03da04045b19205118a233c464843f0e260c4445d889100e63fda080c2ef03da076c216830d03ea040446288cf11961c4418888bb00e60e8418988cc8203076c26c835b062605340fa837105de10b40108555071a0e3c1c8905d213e1ddc18886f70dea1be412185cb0e920aa425280cb0dd6144c271852b1022205c3eb87390e9e040447290cf1325040608088d911b6237447390d509721fea080c1f500e60402186c1db09b210b4448831306b6229445a88b70bf24174459831111260acc19441ed861a0d8c0f68890861b0d7439080210aaa0e0418881d71cfd07b60ed84d9085a0d743908381062207b20e8c19b00ee021c0ed830d07ba0c1c0e843dd860e0f720f6c1f503fa081446288bb1192232c068807309c61c640f6852a87bb07d421688bf121224540fe831306b6244c387831111a601cc1d0912312210e8606884410bf20acc2d48750861b0c3444b43298b52187a186c30700ed07461b188be833701dc04381db03360744186830712290c36216830d060e2422186c30d16c62c84183890e861b411418388fc83db0acc82641d183da41140ed81f1085a00842aa838f07220bbc1b8814d06b22d8c18681d1123e248c28c80d1087e35a4408873902e205dc49084d70dea1bfc1888381048618220e8c1f109b210b40e889690e2643b485c41d182ea05341b881f10a32034439c81d10eca1ec426383290162099c145430d83e225bc49289910a3203440ba843f07d620748808313132907b60ed842d03da034445241ed83b607b4183889683db10b4186904503da05d444c430d8a3222920f6c42d03da207445288b916c60e8445941ed86e20bbc82281f10abe00842a6855b0aaa0e341c887b30ee2051c0a98311048622e444c88ab0652129413387030549066e2f7818f004e00640648077010e1c841b0838103a6411481f81db09b210b41c5838d071e0e4420c80b71cba312c7288e651cda38fc37086d71ce6135c3168481033625b4159831111b1066e05b81f101a20f6c20a898112fa248445787190d1620cc0ba819b0a65076e0ed8b63110d076e26c81db10d20c34445904510e207b41ee81f30bde465444743dd885a0f72186c1db10d207cc216887d09b217e438c843d0a56206428e888d0e4e10b443e8519071a0e44822887106de07b440f866506b20c341c0886f03aa19ac25288808a3b1c6426c81db10d207cc216887d087a14ac40c85f90a320e341c8904510e20dbc0f6881f0cd2199c4378357110107b61c783910d461aa4355888f11061c841b0923709ad076e216887d0a321364183886f06e20c4c44687170cd2481444585f9087a07b4408877b03b6411443841ed8e2e14920edc38f07221a8c35585cb1105021e03b81db0626021c1c6839106ae2d8c258408790de07b4189888d010e0d8c22d886911060d745b188870e2e448c0eb88672016087c8cf8c9883db21bc189888d010e2d8c443888f06b24494891886903da075c43390192016205410f87a72331021e0438a0510f200841c58019071a0214651408790f200842a6838b0aaa00641c68317010e170c65141db80ee076c1b1851c8eef1ddc4c6871913251dde38a871713111bae470898d131222cc4bc85a91d011476902822283b701dc01380190192076a271c43f08aa25b220bc6f50701076e188842d07160e3c0ed845b06c2417420c8417016e39948f78e6e88b70e3c1c887ce83b7088c1ac872b0c0e41141bd855f0042156c2aa912303a6075c0ed915d20161afc7474419889610d44b44417871e231446491ad118d052e73b8e1701e63dba03bc0770c0e052a03bc42d125e21d41c78391086a01dc48e8835127a0f6c20c8417016e230c1a9851c883310b44978077123a0e441c78835127a0f6c013838b00320e3406490e50d12079449a86fd094a24e422d8fa5072a24aa20bc38f1cc901de0a58077081717bc4a8407780ee102c4a08875085a24bc0138019071e1aa420b88c3019207c405b84fb067e1ebc734876507b61eb4636915d1279105e1c5838f0fce24f449583db09c63e9c07ec395126901de205894110ea10b4497843507160e3c07e895100ee07c446187e7127a24d487e892a88130e547d140fd90ea009c1c58019071e140c27e88c3019224f449a892b016e0f6c1ca8e4e80ef13641b7842d125e10d40688519071a0e3c1c886a90812230c05b8175067e1db43d782670eca1dac3d688050e721d3c6b9814701fa24f463682a509ae1bf4252893902a6241411788d700ee24aa204c6a909b210b4497843501a21f9c49e893507b635cc40488050faa1f7442884190dd61022205c875085a24bc21a838f072207e43bb84d90fee24f441a891d082e254438986a90a56204c416840b129224d432686c88f5f02dc263440b881610b449787af082a21d421a814b004200641c687d10b7a24ac46b808700ee381a3e8cb6902951ebe3bb84d910ea10b4497843503f2105c4a887130a5620441c8838f0fee24f441a891d01a2146490991c30f5e24e41d2892a8f5f1f444a4877709b221d4216892f086a07e420b89510e2614ac40a875f02960e341c88357120a227449587af16d6235a3e8c38d0722))) (q (q (ReplayFast.packedGroup 6 0x8ac1078037042616a48088dd712ee088429c890c82ef1cac693836e82a3083c52d4037806e05dc18b921706a6054421f841711110c5e1d88037062e485c435840b862221ca18bc3b1006e083c10891bf05461be40eb83172316235218bc037237e1c0c8b98211041e1bfc38386f910ca03b41bd854f0836240418b840b1b96099220dc03702ee084410788650622250c38c8419841e0c5444d8947230a4404038881504ca211c925415182a2083c108886512d505de0bb83b111be0c4449f4417841e084443243b1806e083c1088865006e054490b83b1082e0d4c444843f12d5105e2a78557048e083c2e18350876300dc90b824702ee083c1088017130e22141598353214e40ea1a9c177006e05441d8835311090ec60bb803702a21154220896686a710f443d43498a7212ba0fec0b703e224b42fc80d1076225320a8c0e90c2205420bbc037041e084443291bf0df20a8c0eb853502ee13f41134177806e485c107821110ca46fc37c82a303ae05dc29a8c930a1a0844373828a82ef41c41134037806e23ba0b7c211051602c40b74165816214b2043c21304220d4c04340ef818a14b201bc0ef11f617bc47b8165006e1c6410288f482cb0d244768177117a05d407788fb230621b40b28037040a02d447a403781de00dc47d417782ee03be0b28417117a0d7c0fe912311ee1c44077834911da1aa43658857112a0d7443681f5060e23ac189840911f1105e1ac818f082b08441ae8c93051505961898311060e22544758415117a059409c88f2882b05dc18888d1112a0c4c47c833d069223b4109801f0422005c19f88bd03fa0d74891886d010623dc11580730b52377c18e8df081df0c44077833d0c92084c1768313060e04cc4758165912a053447c88d1067a0d24476801f0422005c1ae886d010601cc0b2875b0f4a474c8cc831d1b7a09246ec435da3061e84113416583ea01cc0b240ef81de22f418988f911e619340bbc36311f503be324821302ee23ec44a835d05da0c44183813311d6053482c88d1112a0d24476801f002e21b40418073181e03bc6f141778626192444a84fb11f20d640f7870f069223b410982ed060e04cc475817708121da21a4c21304220d2419981d3082e0cd219dc18b0675102e00b801f0109059e00c8166881319a40a6875f0f4e211c0b491d30d0e04cc8d343eb8c22499a1eec4990a510e9606f810e87431a3434a870a872318141c7c7230d4218921c6c38d0fb63d841fa8f54871b3d7c7b383fb1ea10e2e3028b688677084c10886bd06750e060f984f1089633321b7cc930a590d6e2fb8dc486532d4c34889c882f315cc2f9401980320c4c0bc430d8ada0e5a14bc5ff092d08b60218e8a8447046c2f941ed9d9638247a841e38dfe1ba20edc403090239aa0e8cf7d09023e520d0c36f0e2a07420bcc4b302f212cc0d084b300321b9c82e41d18bf215120d0d1570031066e38f91b2832b07ec0628b0e82f3006410283592246088a0bbc33f212900de390803682a709246e8410187fa3e3207ec0b71901035e12582491bc1032e0f1870a811b15c48a0408782fe0cca03bc5170a2a119a015c72720a9009e01d808c8043162411640199256021c4a08027003225441c5838d071e4a3449784370042230c280893d07b603f47d14021810e2504495838d004e0e3c946892f086e01dc47880d70bfe144c00c895106e6157c0158021071615541c881f309e2149c40887d7083636441d2893d127220d4065835705b224d40b88245120a0e5439c8f1705e23dc2043c01912a2066c49e8027071a0e3c94681db125d009e49589350202009c03b80871fc60e2c1ca8f54820300644a8802708b624f42708934804f009c0588087128a21d403b88f109b2054c6408940804f21d400c8951004e25040bb81790a0604020bcc077010e3f8c1c5838f14c505de00c8951004e25040cd893d00ee021c7f1838f072205dc71e84b71c8105de013894102a601dc0438fe31c85054e00c8951033624f428a8077010e3f8c4a288f110ea033c1b984d90a06230c49a844d03e205dc07f90470e961d340ca9043100a1d9c49c8297034212ec0a98267067a24745858904820302dc461402790ea009c0fc807711e2021c4a285fb1fc61f82065c38f072211a2043c0190815009e22a843f03da251200cc30d128a074400c808724a500660e8894109de0c344a287130032230c0bc807711e20e3401387cd127a0ca440888130fae20b46c886cf125e0cf46b287e310ea24ac0658fe503f202c4080868a804f1b040e88027096a1412194c1d1242a2502013c1d1128213bc3898019118605e41c78391127a20d449a83290a56419c409833d105a1b24324864d1292009c0d987e4804f01dc01382f4865307444a081f711390c3630a830c83a3006446187e7127a24d41868087125e0f6c0e8430d8d82088a0f6c087125d06561c6839106ae24140a6889c82f30e3c1c886a90d4d00663608223010e49dc49a818f00560e2c00c892b113a051491a410180ea2272043c38d071e1f7a03bc1010446021c03b81010386230c71689412182099c4a88179032a430c48e417980ee070c716842d24a5040603b81c3020224f4358838f0722135c0e9807701ba046c8668287021904062f78945085a24bc0f69253010e230c4a084df00ee17e438c81790202) (ReplayFast.packedGroup 6 0xc1b28c93003e0d74001835906ca009400b8037055a033c10780b706c242ec71390e31c6100960f888c0802f005c00fc00306b20d9c4a6401783fa005c1ae8087003e000c1ac834d009224643028b6b128e1c3c46081f1122d005e0fe840b0006005c2238359124d005e0018025002e0d941ac80c91c7e02dc46041fd80060d6446a401f803e07f421a844712a50d860f884fb0f5d07f643d801f085e21da07ec4f101f9007e00f800306c207f41b588c083fb0d7400183670a4a00dc1c382b103f914061ac8003069a24621b5c36b00050e1e1c3852512850e1e2f7801f86ba021c2928003003e0d3448c803711822534001833d041e324c27d80b70eda0a3c71b401f8a3a021c00f80250aba005c1f88c93010a091c0018213041e08441728e3f1e0a3cc479f8ecb1bd63d7c6d28e8d00aa02441c381170a01147628e852586b2000a28ec037041e23546dc82ad2075146e0358cae81cf039c0164505818e02fc0ad450388da3fec74940018002002c09e446582321192280c2070b1513e62da85370b65138e2c98dd28033006432c44e180321b9226fc01922bd0d1600c834489a3006427c441d803210720b6c01902d9132e00c8e14898f00642d2418980320622027c019009d12ee00c8dba8973006489e44b78032319224bc0190cd9124600c8e5288f30064753446f8032241a0c1c019030511a600c8c8c88b70064671444180323f1221fc019236110f600c860a886f00648a3442d803243ba20dc0192139106600c9088882f006442e44158032209a207c019209d102600c86ae82ab00640aa415b8032056a1edc0191fd500b600c802c876300642b143718c82130423c436f807e18bc745435d80060d6443941498c6205221aac53906310d4e37f862481970784065434f8a9e155c2e2417783e605da19dc35522310a0e021828284d315c413440318a3600c20c2c18508dd00360068c7e866700346854323801a354218fc00d18390c5e0068d8a85f300346c442c3801a333a14ac00d1a490a4e0068cac84db0034627424b801a35e2115c00d1b0d08960068d8e841b00346b341f980320a3401b9098830f0dc4819417b83f21a2a0bbc71320c10526106814882e32ca4417416f869e415a0a8cd3b198503ee31c8a5e81df05ec456408786ca000a024c03710e60ac44a14003800603bc024408381be1e3a001c0030bde01240018363010e020c00f820f002e0892041c8d5003e083c00b808314b5035e88084091029021e350826c80930dbc02480030e3e46cc37089ec8093105402480d7127e250c38c808711aa112420c40d7800603ec2f780d681f72434183893e81af1054480830911aa021e01b88c1128607cc2fd82af058501262f78003809205444a6800301ae246419d80871276230418a889b128e07bc387816e81af035c0a883091201035e18a8151128e0544296889b01ae07d40f78873018a230206bc151129a1c3c29680b101ae21cc06291a91181035e0a8894d01f6035a0b2c00d1a71035e38786a910b21b2c3268930800708440a8852d129a012401b837301ae000c48c8d3d0d52031443980cf062a0c2444d8947120205340fa870f0cd203ec3d482f91a420a54147831f2066048e0068cec81f71d846fe8926800705444a68049048e00dc1b9821304220c6c19d8335066605dc0438cc512761a8c0b8890111821454273850d00060a541498315113612444a340038426083c1088f251d763be42e990630f221df410b82150a76000c78640d7842205442968049048e083c06b8eb11dea061c48c833b06ba418c3c8877d06a6023477f40d78a5a05444a680d710e603141138d3d11820cec27d8cc51276048c49683db0a1a3d8206bc151006e0dcc10980cf01ae03ec48c831d064633ec18a83091136251c48081f5099503ee07680fb0a59035e076852d01ae03ee0438c9281af054410882131e5e337c29680b112320c7c06b889b00ea249a06bc037019e0dcc184889b120207d4178913901f501260a88037003e084400b831702ca235448c852d009234f40628873055a061c06b831d1d7e092c0418dd881af084c00f80171d86020c06b41878426083c1088ef5063a3bea024c15111aa0f6401b828d041e061c15782ad128621cc091892d04563acc12a8dcd00923c442098f12845700dc108828f04923b020c3c52d02a22354107861b1e8e42cc0c3416582a205941d888c102a2235401b80ef10e60ab4107852d044e36e468d822b06ba3b241258de8876305940a8803711aa2534460893f09de0ec4156852d018a21ca1d8c151129a1c4c108828b006e02c40628873019e07e422591770a5505961d8831702a224640a8841702ca13ec207441782a207bc44d440f898e24c43b587d5081e0e5449343b182a2253218bc151129a084c108833302fe054418b88c086bb331478143538a9e005c3cf4317806e05441098211066605fc46a81771202088419d893b09ce0a2c19d893b006e083c662850d1e4a3c1c15682af10e6250c09183db125908ae00c85610a9e15742ab84d082a30d740a841778426083c108833506661bf48ec4151862208ac6dc81770a9e155c0a883130b8108ae0bb905d045600dc43588e311d20ac40fc85fb08aa13bc39e422b910a237c458807302ee263c189898b11be221400f8017130e1c4404188b103ea)) (q (ReplayFast.packedGroup 6 0x30c05e8b390522246c031810502061e341ed8b6b0c4a12c437d815b03d631e4055850b0cc1006607682890f4220f41a980ed050e0a243d080030bda02f4062825107221c8c00c86250c0a499c13d926f0a1e4414330427b85a20cd2076c2971c5a31d40858d5301b219ac70083530c0603b400184790cde0a2c13d82f48cdf042c33585ed18ea036471683910d4a0bd2335c26305af1a841c840ed852e46d40858c7501b6036494e8e2d228603b487c82631c020d4c1b28315011e15ec3948b63124e08660b3876d0a1903b614b91b50216450c94e8c7501b21e5c17380db1aa6308471682030c2a03b41c8873d06ca1a84253850d1c020d4c0448bff09ae00bc22c8b6305ae15ec65d81510ade08743c0879905760d4431b840304310b5e5108a6916022ccc59a8b1503de19ac33742978ec6042c16b83910d361c8c450870706f6181c861909708a60a5a383d18907220b5c35082f50bda1a960018d530732006216bc10b05ae0e4412882e50626450c2878b39145229bc8e08b5085af0d9416b45b581361992293c4311f923eb41fe8e6e85af000c012427b800609ec19b82d707b513be3ac91e880930124517425184a24a7a274ca2f143e1c4c8de4251862a17bc128422195ce088458040a981520a0225bcf2d0e0e3ecc23d425184a20e468d1831885830d9425b4297986e0bb2128c72304a2000c17b8365052d0946391802504a20a5e350810b01764514857835305d60a1c1448a5b0f420ce45568aa90b690946350802507221c8c30a80ed0b5642bc31282eb0bce02ec2f686030f1a468c38480710a464a0c9088037052e1eac28787cd0582094214bc523052e1cfc38986a51fee2c0a218c7a520ca1d22128c43109d209447b344e989de13a45ab42518862149c8b182508f9b2d345a08a2314d61c4c89942c1a1560a241769219133109467e98fbf1cde3ca47d68d4700b60ff41289129058117ae427876c80c342bc312806124c1106e2f5871d0836102423947b3a0e640ac87446e58dca0d72030c21f001201848a285a482ef0cfc0bb47b18c0e165237ac5a50481060631c82ec8197060406541e1828205fe0a1802c81970784065817f0de91ebe1e68ed68f57011c45081448a03002428047a993d611b48d783ba8f4b3eb48328e548827104c7a244c98992417a3bdc6750c391dde76a8df904b23e5a26dc4db09e2295a347c45305d900de3478036865f0cbc09582d8860b0de40aa802d03d604ac182476d805a1e5c0c2476b886e0bb23b2c01f05d902ae0c480aa856f0adc3b28e288ed30bb48c082d8852f2cfc5a68b1116ba0a5c579473f94421cfc51444059d063bfc4818f0a87ef10141fb84011c9d139656a84e514b119de24786628b3b19dc2ce4765856e2b323b0ce3f1ea2101c7b3475f90a637923acc399210d1d462d9840307ea38f2296c1050a591d367d88fab1d2d1d2e4da807515891bae8b8900a8a5b040c1b083da883b107404d852c86d70ddc1ae836b0dd500de2af80368e930fd4734473f943a289450d829714451bd62af86be82a305448f391f71dc90d4e37a83528e7b169411e472b8a02153a393c67506b919b600d866c8e430b6c182470b891211ea383c47b091a3cb2375c6b7076119b6008866c8dcb11cc33b83b08da32c0459e919914411b3e26392408d97120c2468e748d93387471184811c3d19e627183be8ceb19e433a83b08bc317841ae46af9cc6120472f46ab8d261a7c1ae465b8cb61aac6fa83c51be51aae1e683d31eed1a9e24c83ba8d4707640f4810e8d2b043c0f488fe85230a444e08f93078e3e0a0c1c00303060ce21e5c6951bf60f2c6fb46958d2a3e1c1e68f928d2b1a541e5c3cb07ae37d234ac3cf1f051a462ce84088d1b04247ee468b9c9203dc0798df68d0f077c0eb84910371198636886611ef519b600e84ba8ccf46743338dc107ae3b7a333c3d107a637220d7c1af034e07aa332c48f0a6e0bb2330c6d11f220fec7c4465b9f0637dc1e48f7a8817125c20546598db6123a324c25d21bd18fe1848cc68c7b161c2d146318402043222dd22d08b5187e28082448c3701748fe460b86ee0b3c04e802c8c1306340f545ff8ade36622fbc6b10319174e0868d53026210fa2e5c60523c917061fd8401090e3f322dac10b0512246a2d9ce3b1ea20fe47a7457b846a094c16940bba20a15ec05d45b195f222a22d4c39d19a11696034806503d5164e1ea8259092911f60d181ea88f7164c23d8eab090e3a6223dc47b08fa3a7a2c9c73f1d59162e05481ea8b13062c19c83372002486441a456381060efa28dcc2d0a35138e61684e2874330b41d0455f985a1d622aecc2d0f55114e616845280f330b403c455b985a39f22abcc2d1b950276616809c8aab30b431e454f985a36c22a6cc2d1a51151661685b08a6f30b431f4533985a45fa296cc2d232110de61684368a4b30b4893451d985a40da150cc2d05411406616907e882b30b420a440f985a401a205cc2d081d0e1e616901c86d730b48174361985a3ffa1aecc2d0e1507ae61681ea832330b428d83be822b04540c8813e84c3018413090dc841f00d480a41fd80763a2a0f8c56f1849059e2f6804f0b7211e2064c4fd2365021e3898daa80932b9450440378cc2196c1d8402586ca059a00fc2d905b62be200bc0030a02000c1ac83651182) (ReplayFast.packedGroup 6 0xbe021803a80430084185918901160b5c22d802f02361c6c04491c5021d0226450918901160dec25d841f219a011c14284df05d900be16b802108b60c4c18580891142462417b808b005e080c94e87971bba47140ae80dd049a03ac0c280d505160bd42ed85f324da1aac19683310ed5061618982e5065e129c83b847f072a1d32075c445085e2b2a06ec5c302f100be16b802108b60c4c18580890eba46240458071005e05743b984431626037414582f50bb605e4075878b07b20b540c58fdd07ce20c4278852b10261f4c2068b5b032e0a42075c31302ba1dcc221830b238a22848c4808b00e20934280813305da0cac7ee830481bb1dcc5898443067a0d341b283e7106213c42958813105a13a47fb860115be0abc550402f85ae008418588a101161cd406e85f30a8e420c7f9828504ea03ac83687aa8043022c8c4870705ae171c044918905ee022c01083070386460c31891c5058209345b18359030a0bd2010c2b7011648e46a980890eba4a3461082d70b8e22848c482f7063218d40ae8371049a12cc1018c75086e10fc01782ef042a0b9c3be8cbb0f12044401042ef866e0bd2010c31905de0b6c557842f16b618ec16280211ee50dc617b808b05ae30dc3248551074a0dc4574463581ba132663a84b286e30b9c95086db0c6a080216ac2e505ba30dc34b828a84030c6416a9054821f0d9c2644089811648e46109189025e1e5c6a9852103f64a742ec82d70e160c2c044839d12c2046c11a92a1040219ac16e810e84030b9432f4089a31204bc3cb870b011648e46108d530a4207ec100929d0556228416b806315c60224023845b0d3e1aac1b886b1098a2d4c08784450ec11c2e0459189025e1c1e3cb86b7a53a12ca352c3790e4d1386800839d22f21bfc27046978de217aa342c3fd1ce1061628790d1030903ae1a285f301d60bb2338c7752051178e2f1828102761e2a337c80f06b919ae145812f200202b43c5864302760bd232fc36706ca043a321c7c722f10f9e1f38a708c77055471b83fd1e4518de08d855c8c6b0de42bc83450db61b4c33a811b06b91176288835c869f130c23b432b8656117416c427984f20d3a300c367162628ac7fb8b0c8b8715442a485c2807700ec01f8e1c86e30bf41b883688bd71e2c09d91e88b6741dc1b44501956628445898f9e860b293c3b9847f16260c1226fca7f238a439c22943719266138c24c83708993035408d841f07ee1aaa23fc6711561116e32f843185ce0d1201bc697006d105e218841685630ac454b443188620abc15989bc88632bf41568a06882f1a1456d441388d210aa202c43d05510fde35982f484471cd411190cc87cf293c1578a60866f0b2419b86fd0c390e962a3855110550d3e11c83b0868b4a842ed828a838f15640e3432f8ab2152c4154305a266284216bc01901150b561ac831885a300d45fd420f84b2083a08ac62108b500e601c8114857f46fc26f421984320d1214bc219082d09ee35b827a81931c7c064426180864692110c643065d086690b801683b7087c280418387ea076a0aacf171e2a0fe4719410f8a1e043c17e8a9103062a3a097c7510b663d7c1fe8e3e821f0afc7488f55160e3b32061cf551caa03dc7d640bb8c762ac2030c9c5055a2b9a00cc5ef05ae46d41018729017638041a987090c0a17b400c810b021e48ec87980c50186036c001804f0bd6143200cc2d7017638043028353236a1ca400c80c5018602f414480030432018416b8e2d040602ec7008603215a17b439480190512000c0278103017a030c2d582cd07ed006605d801900c20b5c63a80d90bda1ca414b8213009e0b541ed401985ae080c05d8e0118ea017450692390bda16ac39482f7009e0f9c00c40bb8d420b5c101872901760e94351810b24761ecc11082d70176080c1d287b3021e036c879923b0bda38b42e290dd0b1a055416b810b0186080c0878003087e48ec09792b68177098c16b8e2d04c217b4101834f0b8a163405d82d1018602f408183f700c10b462f685c505ae38b4130923902ab46bc03040bb8bda17142c6845705ae38b413080bb236a080c16880b1018602f40818095070e0554197851d215505562e2858d069e0c140aa861d09921472168c5ed0b8a163416b8e2d04c231d491c80d905a201821fbd10906090fbe7a184131e8d09567b38e0f04aa3bb21c8c3f708610d4623f870b1f6d0ce61f683ef0aa20cd600d824085af1f0403042d185b6187417a4297a47216ac94c412b825607aa0c2c527152a1392076c003087d01862f7801981da00641018729030a0ddc16880610cd616e414b42d185ae061400c91b501da031470083530c02180c30285ed05121624286418580321ca410180ed030a018433585b90d460a5e91d88ff04431a8414486210006059c2ad84ae80c31ca410191b5018602f40628e0106a6018430282890006099410cc07f043106168d182d7003217b470080ed0512000c20c86271c5a02f4302926706a61ca417591b5018603141c8867f0d36129c28680bb250206140a28221052215ec5548251852e0542110caad04a20884202429786a2095c1248637078a3c82128c3510c6a0fd431b418389ee13ec5e24019803202ae35084b280330064076828705120d4c0558183228a0ce2055c0ed05121e8412880c524de02ec00c80030bce)))) (q (q (ReplayFast.packedGroup 6 0x166c8bc868a8cdf176c10885f1081511068ad866e861f09941878cc6838311040e0447588ea14ac17646f5835a143a365c1ad047911060a081430881095616782f482ef05dc36580c50dea143c59987630fb22ab427a82548deb1b2c2f8811b04461bd43b1815d1d963da46f5825915591bd637a863f073a05c60b8844912c91bd61328a5b0edd1b2e0bb865d043e0024144800316661b243b1825b0c260f7a12dc2ed15d211dc32484c315a2096c55646c9809604a476343df839a00dc1ef465d84ca02fe52d8aac805b02fc063802c86e304ac1b8464985da11dc1b446138da61b6c32e86128253087c00481288c7f18fc23644f78c9213da35dcec51e96378c7a1853d00ae335a0bbc28b06ce0d341b28b3f167205dc5344697893211d2159c2b31675128e93f8aa909460acc8fa4297a17e3a4c14b8db305451a4626584090c8d1a2e0f18da701d510063ec80dc87370e6c8648f6687370e6c71d84011c7d06e60ef81d703711a160e682408cfb07342a7466f955a3f84335ce111d963da412c8dea8cbf12547654455967e2c6419f8a6887af38141eb8fba88a326b456184551581113e228844f1365195e07787688b2b16541ae40e781c6039a328c065085513967eb8fb107aa384a0f1c6f903c5136e26d84e48c933e5474a84831ef918d61da859c8c27076c265418388060fd40c14101820239320d6c1ad034a07aa2ccc6d70aba138c309459583b6184a21cc6d70c8210e2065c23f0b2a032c2cc855c8c3b301c30e87968c6316342ae461d9ad6194a304c40f0aad0dc63728370888b111c22289f28c030ddc1968007092a32720bbc177163102be057815a8977073489884ba8bef0d3c17645e18bc20f441e98e0c8bc33f2c1ea8e0a8bbb3ebc7e884811fad061620181848b8718ec20183f51c690a8626082a08b632b4426183d707aa1d321a4c2dd06920c621aac2dd06a916a62d0800687f33ea41fc8e568307060c73345a19b1a12046c24593800617c420486e88b17000c2f886e90dfe1a42134c2690ade15ac7dd4571970e29e42738b808a57155483d44f78eee3b5424a8f7c89eb13d427b8a8283a307447cc407394662af403989d88a4f3f3c7ea84811f5914965088a4f1f722a82274c6cf031908f600885a0819708fc39e823d0b2a166427485530196004400e89cc8a371bf4280c7030dc913c616e847705ad13a611f873d0442076a26fc6fd0e061c1437244778b6245820c0c8a9030211da266c23f03b61acc10f8009047e08f439e81db003600742fb44c395163ed475484811d3912ee26384d681770e5405d44b78d921b2c5928e5888ff293c05b89aa86fb345c62e80f3185109f6292827d06f911ee28d81eb0322038c016445b8d1603dc07c8da888a73cd479c8f3c814b02942c5437d8a4a0df2221c4430f5e3702221c3c507a6370a21bca6d169e139c5ab4433801235045708c9c885f126494044219bd63b2c7b485931ea107de0fb80d6882b02b434b440d836643aa1ffc447088626c2053c0a703d501be0ef806e87e32554120406180c22ab21f3c48f08e109f613e83b08253050420a406780ce04a21abc01d06ad0f660ed86f4874b15341d84391935a112c560437d8d760ec21b8c35d09c619f21abc01b031a16921a8c6570a761942157c2af07e2133421081ea869f114c93482d8869729cc593833f16e10cc669b83d11a810bbe3a382ee865f3dcc7b883c71ee90cb65368b57067e2c7200fc2ab003e44c2177c579087a198c2f4812a85ab0d348f9418b94aa271a075c3910a4e03ac0c54291886611344f242518a5e0bbc28642019ef23dec1fc8e4682571b6c36986a481d7101c431408b836206a40f5402181160064095837b04020dd401090ab02ba018c02287090b520de405883190cfe44140048007012a026c1f0857105060e5417482490f0603ac4118d2323963632100c12b004242ac0318d031a120de41ba83190cfe441464a80b1000e025404d83c5008633e41748d170c5e409458484811a2229d4686412b825600840458105215614740d187aa8257008488282010116008409586930d360414855851d0e4a14d40d388a100320c2c14382890abe18dc2f982ed0a1a007e2a5801e8257080435082010626008485580630116080412882d5018a00641968b5b052204ac1f3813908fd0a460458021008a30d4148432d9652110c8bc877285ab0c4c04580210032011461a832c84a3080404580212156018c350823500321a6c06e83130fb10806128802101160414855851d00be018c08188a12312031425991570e5a417410082d509861d02128c021220a0942196c15d05230a1c7f94251804242ac0458019020a171c19784b300be011461a831907d2031403182870512429c196815d0a6a0a4412886f70e3e1874554432f8042441401090ab00be011461a831907d212cc04580212156018c082832d071a14d47518c18865b008404581052156147403188a1095e0d3c1ab43058312135a17bc49318a904ae4a58a10824f049c09542ef898e0d7216bc4b708f6122c1a842d586ea0df41a5860885831d4c50b42af8bba17820e1c1c305f90936933866e838712fc1b4418b9ca20ffc7d1418587fa3ef2087cfaf0d0a3f2a06ecf511d963dac5838e8c80f301e487d82a081130a3c0134021a286008201dc6e5095d) (q (ReplayFast.packedGroup 6 0x15cc00182f5022a1acc30440ad86ce00b4145801704be05fc81f85730d4216fc8ba85530b1a08fc660812f073647b4056812c847f1c7c1bd84050aba08ee0eb853484730a444f98435173d08de31d81c51f7a3e741fe86ae83432c145aa8669163a2d4c5a781a1168108ce058921b0135088e18991208443093c1248dc683f3082c0bc41d18ae6070636986db0aad06f63508556834f355c6b186f303ee06da0c4c309031106560a1815b035906260978d571ac61bcc0db8af103ed05fe01687631fcd052e35a91e8805b00b45b1814a82ef07e4151415d95ba2b642798a5c829700b4094c3130965047e7ef844d08922772084c29708d903f6800828a81af105c06d82c12402035c33d40db85622a92065cf671cde03cc70740bf817e26d2061c55d0b1502fe38b899701ae26a205bc0fd153d01e652e80b7136900b601682e7005a0a2403c81770186031c06d80cb017d036e13283090211030e32e80c300f207340e3802d0512089c0bb836505ca036c08f824081b7014415980db094e0c2c1218b33003a16ca06dc2b306322ccc257823706d2036c17e40c3818601e40e381cd005a0a2418482e5048a047e00e810199822ccc1b482fd099e04ba061c02d01860b944e2850701b9030e0168079044e05dc1b2828904620c541728051138a2ccc257810101b613d4061814b091a36dc0798e2081b714c4297850d0312036a080cad101e612da06dc49d09360a82016c0db005a02fa06dc02d04c902a60808f80805b047c016807902ee057405480cb018a0652065c203020e036c34240a9805a057403c817701520a1c094817e815300b40ae807902ee069c0ff821f00120a2c2ed80a90a5e032c0e6830115d2090403281ac834f00b40ae8079032b073411f8241047a2ba20aec02d00f205dc0ae8203043e002418481cd228a153a084c203043e0024084415d805a087c004807902ee0c240ae81ff02520a1c2ed80a9039a071c122865700ca01a4365415d805a0c2403c817702ba00b403c817705160c240e68245003a006c660821f00122ccc11e82ed05fa0cac29885a482530a2c0948ae902b905fe0e683f082bb07340e38245003a0194034895503fe04a429983a88213042433e40a9837e41bc054402d805a047e10f800900f2089c1ef40c784062c3a016c15d023e00b403c830b018e05fc17684f1166505fe145812902fd031e0ae830b0d26087c00481770e4a157c253811f005a01e4113828704ea0a743558475018e11540bf84f705da0b5c2b88c09044212ea0bfc23d039a090a0aec02d06320c0c1808ae902ba42fc145812900960b8474992b682bb00b418c8237023e01e4077815d1665047e0bb903d005a14bc298819505661a4c253830b1666047c0bf825a823f087c004829d053611d41b4811f06c201a40af419586320c0c1808ae9023e05fe364828a823f087c004827504ee0a7414d835d035a07ac1b0879c818f35ac0e386be805b087c0048079044e0f7c18a8233045e08c41238079044e05dc08f81ff018e06f4077802d051503be143829d0381031e0ca81ff051a087c004822709fe071c2578b3301de124c1438129018e14140d38cc5217e0bb4324860b03224584205411f82fe0c54117823100f212bc599815d217e0a2c2788e9305da486c092811f094a1c0c86686c882bb0a1c0ae84f503a2392c7a48f971daa37e41ee80f3097a3e120bfc07902ee40f418a822f095e2ccc0bf828b038e14341f186c90ec905fe10f8009050e09d413b829d08aa40f40bf8797025a127c8bc417f825e080422d810113c219344f1415d850e09d414e81c108a904b6297845c81df0a2c32b80ef04ee05fa03cc367044601e405f409fa002400a03cc1770006088c38f85e90be2184c03c846d02ba027c29a86e903c6075c358842b06720e3204fc46d043e0024838871f0a621b5c26683d90cea077c63e84270b2901e610f80090006184c11181770e3e01e429a859303c6075c2cd823904760a9c21582870cdd01e610f80090006184c838871f09fa14c436b81db0996137403c8357048501e60ed80030bd217c433a82fb0d4a01e4348829d025a063404f828a85672ab415989c484470d9c0bb840904ca088c001871f0bd217c418a83090c2641c422086e923661ac46608453998a0e32220c21f00121c7c36b84af0c3e11044aa42238be2000c204826504660a1c85f8c19045e0a5c146824702ee1c7c18a86130446164c83886c907c613f425781810926102c32480dd05222e12205cb330316130c5688269042e1df439891e30816185c4ef440b88a63f0c7de87c91d411026204817704ca087c004828b00061c7c2f485f1062a0c2431f810b19820e6c36b840b0a0212ba205c21f00121c7c27e85310dae1e2c39584a90b2910260bb84018e3e0dec00185e90be20994145823308160a74204803a82ef05dc143810b0801102e1088233053a102a220c6370dbe137a200c177050e0a142208497155a100452d4497888205dc143828504ca100624b8cc10bb64a8409780ad0bc60b7420044979982176c14382850be20e6c09786d70dbe31f40ed84ee888305dc143828504ea12cc3b184970882176c2f98c09039a43ec950844105360dec18582ed0c861bd4337d00101d5125e3b184b302ee0dec2ed8287050a08442f884970d3602fc14e866f0aba) (ReplayFast.packedGroup 6 0x28b46c2402d8056008418a8139005a00ac010803d01aa012411a8219011d012601585f1007a00b409c80d50df2008412e8c3d002e41c411a8c1f011e1bc421e85af0092189c0108235011e0a340a88269197641c481f870904ba091c36081e3051614c414f8275095e2d1c10b803b02ae1df43c18781031a1e24411879903d6487c0c08655028e0af474384c30b0e169c34082291456041c15c40d58042097461e806301ca04aa01dc273042d00b60158021062a04e438f802b0042097461e80170bd217c41b3802d20e2307c06a80c30da600ea061c71f0bd217c4061851b095d00b638f8c3d002e17a42f88063245600b406a816b022a1b4c074416b84761ee209cc02b0ec6008208ac3f70dd100b62f485f1005903a632c8370807b00f401580c7862a0082024c2850dce08ec151403d81d2012401e811b050e00ac60f80c706c63304838811f027100f6024811b005630f4259903f007a330408a403d809212cc0158c3d07d600f429880ea807b03a402484b30c2200ac61e83eb0b5e41c42f88017087a0a3481f802104ba091c37c853509b21b9c37084af051629440ab829f04ea2d1c0c0811516663a240c584c3096e161c01e816a818f0114010922b04ba00740bb404981d217a42f8802b09661c7c010825d009241c40cd86e70dae12bc001859d0dca132c61081570465012601584b3187a01248388c1f0229012600b802b00420974259903f0e3e03a40248cc106760a94154866d050a075c04280c70a6a005402386e10d1d05ae15b81a104d2085c13582368273008412e82471ea23c147ad8ecb011a1df417b84ac81d300ac0108315005603a42598021027200ac0b5811b021d05ae09c802b048e080c03181e9000e325404683670efa000c6108cfd022202c414380bd085a026c04a8cdd083a0ba467c8d0d1a2e0c741d3402d8dce035401641398056018c61e812ba4560456097839b09fa0aaa016c6e7000600b2074c02b00c617a42f8875d048e0974259903f01ca03a4101810f0e0a07a400383670006308405880bd085a026c1f08095083a0324174849500861a4466285a90afe0fd42d18d7e821f1c7c031810f05121b6494e8678821f17a42f88003005a066a074c71f002e0124660802d04760aa2072c75d04a6456c047404986ea0dec660402d8dae1b7c37284e3108100ae015802d1146039401582d3005900ae01586a1009200ac2b986a3041616fc8ba81790b1a15740cd84b28057012408580c505120a1c351802d1236328c333880700da045433f802b061e1a4c34f869b08da157c074826914b6085c3be878306161e44411810f039a2aa434a831b15f2080c8318cc50a16136c2f08fa6821f01b4360810f06a22ad43b987190a4904560168049194604540e692910d290456016804902160a1c651806d0bd212cc087c6a324764514101871f0d2a14848d985970b3103962c786a11c55012607286a10091041e8b48dfc809303942b9820b10560122072c02d00920a14651806d05a603941ac835a81cb00b40248285194601b407240ef8e1e061a029c5390f51012602486a100a607e40244053809200b47f380530d421c7c7f38573002e16fc8ba85530b1e163407081d10aba155c29a86b103ae104c6039071061203ac1f186ad24360bb2070c00701c20f141e98c1480a701243508053009200b465385730b7e163c45182231ac62bc418481a681c3001c1a18c1a80a7012412f86a122b60dec2f485730b7e45d42c682a50aba038414380ea809300b4029905d00920b4c65180e506b503a627283d707a20f4c70c40e58c7e099206bd23313a9031e2f485f106f219d409580c2809300b4651804900db42fc0634049802e014c82e802d05a6328c48d804901ae0ca403684a706321264143827704ea128c0728e9306aa14e416f85b081cb35ac8ad8ffb076e147a036c02d1946035c2538319093e12642f882ef0b620b741a4859b0d21012606b849f094e0dec82e830904ca087c1188e93217e3fec308828704ee09d42008049025a03ba024d27f065a0124036834b229a04e453240d79b7e039407483bc80db49fc1a5832d00921c542d3914d162247d4326807502d5014e01682d30966041c01680d709661a6c3338269050e0c94146806d0626328c1698017062a0c2c343821d1fde190c6df87b90efa296c21d849900a61e244d591ff065203cc2ee8cb31ba902fe143816f05e901b601682d300da035c05f8107862a0c4c1ad40bf805a329c65182d300da035c70880be81af42fc65180c7852e3a4c2a3913a80db00b41438ca723fe01b41698e1106260c5423f406d805a329c1698e11194601b405fc63f04ca0d6c20b867b060e1c5c16080d7240202fa036c277051a0a1c0168667064a329c1698e11194647fc10a87810f3201b41888307056a3fbc07986f1015b382c1fe8dfe80db09d413b802d1236328c1698ca7050e005c056806d0ec6128a056c2d31c22099437886b9156a169c087406d8be20f74294861300da166c24f86910ec6118a016c02d0d4207e40bf9071005a3f9c01686a1015a05fc38f802d22ea15cc2df858d23661a8c2ae40ad805a1a8405683e3050e00b412f817f207e1c7c2b985bf22ea16341528cc10466155c2ae86b108a502b6016817f0e3e15cc05682032082031c94e810701b2045436c81bc822b))) (q (q (ReplayFast.packedGroup 6 0x23a0b6c6230ae6006400b83870a9a13442e2414f87ca1d141d791e3029e47e207cc0f902d905be02382e082db0f34943416b8d42423a0afc4bf0f15056e12e8020821f1b9408741558d520cfc25541538aea1a6423886dd0daa123c1d241518aee422a0a2c6e101d1041e38e85750da6179431086590749037e083811507a60f1406f81531145045608a903a825304a4172905c8287450c00f403b8ade00ea0a0c33d0515047e250811e811f331c328824480630c2400f83530b56023c0a082650ec61ca4018835d0c3e4a144aa8065035e45220a0c08f003e48ac60f805f00ba06bc8a48762811f007c18a8141096609942d583530bda0c54184872900620d7430f81db011e181400d824d025d050600f8315187a050425985ab06a61ca41ae86050f2e04ba0a0c01f06a60c542db86250e52151205dc0bb00c104ee2f7801e8273018c8b3412d8e2e07da029c46d00a503b60fd81bf0282050c076412b80320486882801e823f01ac0af411b9d9637ac7b484bd1eb503b60da80ed035904561109244821f138c1e0406f89ae01bc182410da05a0bfc09d41078ebe214c6e082491b9d0406338808c81fb3da40f68f5a81ef1c8c07ac3c30c4903a62bc867681cf17bc01740cba07203f204fd10b063100b6065809f005903962dd840c80fb1d0c005807c81bf110c77140dd965205c206cc56f05a103563068634817f175c21c40bd86120082057c6bd0b11029e0ee81e5015d027e07c80f71b5d020628480a7055500f60f487090f1d00be86d801e805b37b407a8e4280570fbc35d401f8056007c012c2630041007e0158021003e0b9c00182e9005a0094058809b07bd009600f82e7005a0d1200fc02f007a000c00f87090dfe1be4184802b018e097405e802d004a30f406a8081011e05cc11a809f05da03741a781ff017e45ea04fc003004a035461e87090dfe1be4381825d008e0b7404280e700be186c36580c3198a06ac1578cee8103000c01280d5038e1c2437f86f90e06027c34480810bed035600a8ff4810300940238491010a017c36590d7210a2664257402f85b60b941428289003e0c44184802b018e097412380bd005a4ac42b2802f011e05cc11a812f0d6e30f4090402f8bea3fcc308809f025e0a3401782b71976085c3be8081072a08e45828b5b065e0dbc30c8b5281031e240aa8107038a3e6a01ec01f0e1200ac01e8c1f000601fc08280df02360bb201ec02b0516000c00f8309018e02f401681c7007a0bb406a817301b2020403f8d5309c24a3206cc0c7011e08d41768311187a177c167810081ab1c2437c8275053e0d3c00a801d0992021201ec02d0056000c063825d017a011c16e80c3021a4a3408a401f821e0c44184802b018e097405e802d00e2071c11380d506ca0bb40728025187a00f405882872456026c00e805f00ba007c16c81af0a6607fc074838c807b0d941888309007a06e414581ff085640047f0818881ab00b4113810f0056031c12e80bd01aa020420f807f073a047c14482db2472089c25984af040631d42e980d9087e1e5c235850d01d5047e17684b30406046c63a80d904aa10fa08dc0b1023d03560878311061200ac063825d017a00b4038811b050a0a9409580d5046904ae12e82a5183e30f41888cc1025e04862ec83f303862cca08dc02b183e30f401681c7018e02f403882ed05160af42ed811b05020b3c0808235036e1bcc6b1814d23a62bd48b54101983e040208fc103085a026c093411b8cda09d4042801505b1043e17280030056011c06380bd005a043c1ce8025022b0b8425984af028a194c0ad84a502421e5c37b86fd24d646ca087c2e50056011c0638c3d010a19b402f805d021a12cc0ff853305ea06cc0d185350df61472086c047047a021204fd15b013d00be15b802f042e1df43c4810d021e055431e83f8821f04341fa85c30806071472d410d8c76071472e81851f39041e3c887890f363ccc0e28ef681cb0a9415482870371035e073842a815302a4100848103063e3a06acd6301ae1044326870f0219030e20a828a817b00b406185d52542030c06a802d00560084113831504a60084040842315c61c2412e806301ca041c35b8289017a041423782ec820f008409780df817a14b206ac02b00c648ac06182530c222b8c010812f062a023a061c02d020e0354015857900c6030a06ac02b005a041c01080d509420c441238063039a089c1df80df0272080c94e8429004a02c41438289198a05b457c8c79000e0f840218007021e0cc41ca832c821f115459f8601086619346a1410d9ac61bcc0db8af50cd2053480641078056008418a802b00c600b40e683c1093e008412e83bf22b624cc0e38085008e48ac61e8071086212cc1848311020e0da4599839b025e1114684812c820f10446b186f3036e035c16b870f0cd205343268531201a00f457a40dd823e0372074cd571ac61bcc66081b7194e461204fc09f07d503560e68840818707348988562807b0d9432b402d805a046c01580c700790126662828a807b00b4015802104ba01fc259803d03361b9c37084af0006030c2ce8c210996055c216403d805a12cc101802b0042091c01e86c1021e07a40048007001e066c064810d0dc2331425780b1050e12641f082170efa1e0c3c8882300920f4468a8d7f18c233d2024c5a11b1a) (ReplayFast.packedGroup 6 0x120424684870ada1bbc0e581c90dda024408381650dce0a4c006822b036a05bc085831f01e602e40cf839513c5041e13381408133026409040bb852a0b7400640a9878e300a04cc1070e520ccc8828323050e048c00c822505120a4c82e804310361df43e180990496306430290bf015202ea083d10506460a1c09182250526010c40d877d0f860264083824a828b273c55982ad15d9041e60c8605071e12ca075c5190a2e015c1e483ac8103020407540018dc6000c00040f18a7a00d407840018002041a032c00100c901a60008068821f000408741438002054a09bc00102d903b600080ec8063000401840e9800203a2040c001010104ce000852a82630004365412b800206ba093c001024d00de00080368253000433c40fb8002138a07cc00107410276000809c81ef00042aa40f580021532077c00106b90396000871d0d62153206ec45708e103161af80c5004204a434640b18002103a052c0a501b9022612f808881370e3c84540558002126407d4027848e008452d400f8032007a004cf690b0a3d6a003c075135d000686d801f0002167c14c4001800e0ddc1bd8001001e002462c83fd1afe47a4145400f801e007a004c0b102ed000617280010136001c2018009043e007c0168021022a0152007c02d180900061728009000e345465b82830f06208c3c287570efa1e243c88249001e32240728bf305ce36842468039050a33d4048828f004e09c40058059000214fc2a185cd0ba220fc0f7822903fa03bc32a40e582ee3162071c4990c950386246856d022e18bc10440db935a10d455d407d807e17fc8f0807d0f09022e2b0808a809706ac025847c80570f2c01540b38152183a045c55301150256108827880e3025403080710256018204ac365012a0d9c59f409594d213ec534806100322cec3888a2103de0cf457385fb06e624a41a68b1906da1aa40ba84eb10b62164428882d026e02c405988190f5a05f41938b39253a2cc428c8d9502922082038c019012a0a2a030c0611982271457380db019e16dc59e85ef005a2cfc0708a691c021c3c59c844b242a0e0440a80710f4e099410f83090da103866608061005a036c2db89c51c022ce422580db167a33042f78b3f0e1e018401685b706120d945808a2103ee380459c40db862a0182054c02d0c49029e30280a58032275a04ac2870286042a041c58f005a05aa01ec60d0f1e075c21283b50772163c0418ffb007a02942cd858f0eba296c1ad831306b6462c20b835b0e1a1cb41bf867b014e0d6c183809503ee0b02053c44f08a1029607b80f50e5212c201ec60d084a020c01e858f0b36151c132839f0061023e1238020811316440b5407b808615ac12b821b223e45f2034c57322ea16fc31881cc80cf00640168299006101969158c1f00ba017c0d7405b843e00244aa806500d206ba024c6250c0a15ea016c6230c420124058802d21b600640728289002e16d40b34049a1b616f431086230032005c03380490e0a1c0425984af05ba3384174805b0932191c0b3405b85ca07a4123842b01c2001c00483750c3a2714097837d0ada09bc15b8c45189a2fdc02d80f8809318843118019002e012429b81668093188c00c801702ce16f425786210c4616f401681450b7215cc00c80170836022c2868019002e16e42de802d00ce188431185550ce605142b9808b096601ec82e853106d601242ac90db09b2069414580890ab6051c0f2808f04ee0652047c4250516063c2ac8133048e00641408c3d011e04bc15b8325042a1e0c3c087b50f32029458e83410151029600c80a5138a07d40b4875b100a497c59840a58c2a038c15d408f943e288c5138a1b24b644da044d11b032202947fd828080f7188c31085b90b7a00b403381450dce06d42b98019002e143404584ae809315640a2857318fa01ec2b9804880cf1884311808900ce199406d404985160124047808b8ce61b3a037d09f20ba143a033c019002e188c0b385bd0c42188c044802d0dce0f9c2b985b921b615642aa85370116077463e81a900ce029c37e85bd0032005c6708e6100a201bc28640a78112022c31085730b7200b437381a90032005c128850e80cf077c3c78019002e019c83986731386006c1b584e8811700b437386210112188c29b85550b7a0a1400c80170b72436c0458181014e446c0988ce100a211ec0d8817e814f005c2ad8179014d06062de84ae81c701d422380ad815a36b2045c57300f71b9c2578537091e155433984730d9e2dec288807b0026008c071911b08f6022c0bfc5310a1d023e20a85eb200208bc0474089a1b6026c00382470032338402ac00906ee0dec201826f1956342460d91e900aa02220bccce100a102260448cea82ef012c04d402d805a16f4259402d8b7a188c29a914903a607540eb81d9095e00b42dc85730c42188c00c80170bce059c13e86e50ab6131c024878f20e639ec00d895505e901263c58048805b1884311853503b216f42dc8019002e12bc20d80e922ae45242b985e702ce0a2485e86e50aaa131c07583f3187a194c16b8437005a272206dc6230032005c0b3409581b626a2025d0b5003e1c2437d8625180a16e42de8019002e0ba43808705009602c48828479012a191c17084b314ea4522083c579020e07020b9d2290aea18e420c41718e5242ba047c52922f2)) (q (ReplayFast.packedGroup 6 0x1a640f385c70cc6005403b80e50d9900160018deb1ea2213413080051ed1010676587bd0f06000c6f58033004617fc33581150d4205447a8830d07ba228a011cf65000637ac0118f6b0c5a3b2c01a856f00823a3408c848500861df43c287830fd61d5c4118465027e28b425a818f09ce1b042868f66808701047468ecb00463dac00185ff048e19ac08a86a102a202e2020c0031bd63b2c0208f690a7a01047b480231ed63d940018deb0f0a1efc85a83891ea101060018deb1d96008c7b58f6506423d4424082dd1e7e022478280d90efa1fac8eb86a10755008e0118f6505d23a34241803fa1b63d42011c00300460454048866a8047008c74690b1001e3d42011cf65001e3d4401190bd1ed1008e0078f511d9615ac7d091b70181003e7658393000612542108005808a228a001c0051d1a023c0128f691d9600fc8a1800322863d440028e8d091a3dac34d84af011e3b2c0028e8d007e00947b491431ea2086c3be873109063d940ad8f05092612647ad8235205100160238021000a0ba47b5807f0166450c7a8800f0972008c2438f6705ca06cc91c80ec80473b2c010802522863d440218f69048e000a007cecb004200941748f6b22863d440218f69048e05bc7b2848100050016023808522860174002839a801715cc2c786a10015000e7a8859f001e3a3432f83d5046a008c0018f6a8047167c7a8800f1d1a197c169823500c615a406382df1d963cfc10d81170efa20fc3f580c12456041408184af00aa124c8eb8f64801f3d4432f859f05a608d40078138800737ac0ad859f1e0a009c2c380031ea201042b68ecb04361dfc39985ad0c2a007a001c0bd0b3e009c7828f51091a01046f580630ada3b2c010821b00921df43c2878300063d1c08887571046038479f8059032e38fc91581050146008c08f809c80b33e8441f8f650226191424c907680933d44021821b0f0a1d5c024880b05b63cfa024c04905120e6a024cf51091a1a0c021821b0f06208c3be81110706341c26c82db1e7e045c31781f1058a0b1c66c82f102ea07bc024885b0f4601640dd40bd817a37aa060ce3f032e0b9c7a340b98ae602e205dc8a3033902e601286a1017602e445140bb9eca00947a886a11d96120c24a82472116045205cc58f001502ce1728002815315cc00540a387b6040c09340918b2201da046c5510a92002a03ec0f50015004e400801280f70ffc1c8400b80161712024c0491871017e2b3825900f9017602e805f026101be3d8809e800b001460f406583b60902026c019002e1062000c0010b91012e00090468093000439c403b80021dc2009c001103d003634d8019051217bc88287230d420e3c006838b215e180c0248c19002600ec7ec8e93061e009c556403b8d4219fc18a8ccb004e036c07e401380de0e32006c0190512441409d872316d20e2c8578603001a01bc03880651946446c1df926302562552006c019002e17b4391804f0c4e0e2c60c8b690c0642bc14491050cfe1854330800d014e004c01d8fd51dda3f4c021807b1d163efc3538526807717041fd8fcd045a3b9a009cfad1f623b6c7d786c704ae00ea006cb690032129c8ab9149250201c460f8ca2800300340008013008b15d42c786990b7e00b40e7400d81de012c0098293062e1a6c12c83d5009a0034022822b0c721254244834705f1013617480128097012c18f8013009a0004115869b093212ba000c00104190136000820d0122004c031829321560ba412e800d06660b0c06087f30505012e009804b23aa0c8a025c091002646dc6094045890633dc42640058096459a000c0130af2001411580b9064601141e38001062d0116046831f009a1cc44128091008a004c002822b01720c8c1d185150a26000418b8585011e41ac33f91eb01462e0c5c080c920e2307a051c0130c7202448f583470dc60be400183fb0912092c00680a30f2e049423480d680030004009408d80260014115808d062e000634c800123d5023605c832301d61f2c3c3853d0525013605c8323002602cc05480e8800b0244002804d0fde004a002c005064501de0e785750d32002e01685be800b001424180bb01ee01da002c0050f761cc407940058026146428a851701ee336c03b846108be0014005853b0a820e5c1d983c90f961e1c0468bfd05c6302a046c00d002600841718247011a326a07bc7ed0f8a03ce05480f3004a0c5a079c0eb063d03a61618d2b062d03062418cda8123024411580c100260034171829501de145428b811d0c66119c3fa878703260a4a060c0c1045602460778393012203bc009826d01d20ff412540e98bb234d401184d2818309b407780130906336c39b87bd0af203cc37083fd049644c42ec8019002e03a418b884d18d60c7c1068c3d15c6018c288810f01f20302074c6e10c46188434c80e881e703bc1c9809081df004c3ca832280ef18cc08e807681731e54009404b80be017402540b38a32145c8ac409981ee04cc842849b098203ba009d0db0132004c048c26d05f2101c1914013803e179c199809101320894136832307fa092c00984c5097e08ac68c87f50f0e02cc18b802d026d02ce62882928027006400b85150a260fb41f986050026008c06b838f01661ca45de40918666026411283230122121c17c409184da1204048812304560ff40af824a8123) (ReplayFast.packedGroup 6 0x17800121b6019a000c02f000a00041028359224500060008003000a1ca4041800f0d42004c142828905ce1cec18c82d50e4200340ea910c800700143948003002e00042b989610106003c3508457004a17bc2f383190012050c006800705e60b54005815903c100362b9807d017e1d02005c319021a1432004c3190bde45248868e9b03a607540eb80cb066e402c85e838d00c2196c06f8aa8800f1dec18c4005805e02ac000c5ed0b560d4c00c80170012008c37c86050c06013400081290022001418c800d006e10bc852828a800b0064902835912aa0a2a000c0090046181c003800b014e000400a8a1300e22a8c560831306b204b4002400b8012008c30380070c0a00645b1800a80130084004801b0c4a1ca400e80070cd645e4052401d80120c1c00a8aac80370c1c00480190c0a181c003800b8016005686d80148017036c03880008013006400b800b0012007423c40098016009c1858009002201b418383a306a6006407d872900f600045088145220220443eb84b101aa1e4a008c01121b6007a008c287050a17b42f385ef004618143038603009a334c008801b00d61e7c140899f015e0e640e9850d0101008e5b4809e803f0a1c14280210016009c2f685ab0032005c183801f08f20134027872900f6000401182dd05960b24028814b13560afc0568a1100ea01c2011c0c30dd600f4029401f8aa6007688d83e8801717b42368fef021214a4281817104ee025426a82cd129e002a003c027000e0bac391806e800f0c2c00387290965001e00e8027060e008423685ed06a61894032800700221e7c00a807100560a24097401d86160c1c013846d0bda179c2f783530032005c19e84b30e52380c0278065019600443cf801500e2007413d8287025d007600d833d00320bd422a805b229100566518021003e006401840138b1a02a2007c5730c42026a005c54b011500260028ad916c62ada002c00f15b611240048a5d00162b7400281551555003e0048a5d000a2aac0ba800b15ba0cfc3898019016a26d2002c005001e286454f800b15ba1c4c004852302ba26d403c80cf08961d2c0bd4005800a2ada007d045156d002e55b800b136a003c2f78adb0012297482280b6801f002452e8ad309da2aac0ba85ef15b607cc0be88130ece002c03c87b71431002e8c18ab68013039c56e8ab7018a26d41838a19154e05340438ac4800f181c3018605066a499a002c311000700640108121021500060028e8d0046002c004800101a63daa000cecb000637ac0198001048e008c22c8d070ade17fc3be877f0e621ccc85e8f6904ca0f747ad8007079e004c078400980160004004802d0d4201a2004ce8d0006003c7b5842100760022007cf51091a1082005c00b1ed600140008247002a3d446da800e802b002c7b580051d1a3d9c16f82e71e7e3d1c08b8199217a3b2c7468001048e008c0018f6904ca15ac1ee8035107d004e8c691e3075e1d1431586290d0646ac2fc80128017436c0028e8d1d963d9c2458001048e000c7a88421092a002c4514005800a0004011800304ca0ba416e83dd1ed63cfc3178006800b3b2c19080230002091c00186a104be12bc782849309320102000c001217a00147a880230002005400e8f6b090e3d9c2468e8d00521a744b08098805300147a880230002005400e8f6b090e3d9c2468e8d08ae171c0469085098204da00ec69900ee037436680e50b8d0056011803f000a000400e8015005204940ab8e8d007202347fc8f511b6a12347b58173028501067ad8f511146040201fc4af00731a84000401d8b1e12648ed83bb003a41dc2a5864108ae172c0584001800a0004746803900763dac246803e8077008c31c80e3002a1fbc0508db48073000400280359d1a00267b48ecb0ad6081c001866b1bd63d6c1e78057070a00cc01184591a0e14f408d80f10efa1e143bf81f5026a058439887430e661cbc0a780cd012e024c025400185d23dac7b48ecb0ad6000c3358023000a37ac68382e505ba3d1c79f80e70a7a18bc3c18823000e1264004864f0d8a1b0c00090db05a5000629e877f0e66083c27c85810b060002004c67f0c9a12b482e8ab8800f000c6f58f691d9614f43bf87330f0a1d0c3be87310ad600d4103866b004611646838f5b0012046c1c283cf07ca0ebc3a28779029e1a0434185fd0b9e0002002c0051d1a001c85a80030841001e00180051d1a0c847a880230d423b2c00388a315fd001e22b91dc800b001435080070b1e02a2003c0031bd6010400286a1017642cc0a8810b022a001c0394005800637ac020816302c2008c22c8d071ed23b2c00280430eaa3d6c00483cf0a7a046c107877d0e62478c1d791ab01a21ffc401874f007600e407f404380863cfc01184991ed23b2c002856b104612bc33f869b23963daa021c697004501060018deb0066008c00287551d9601047b5813d022e3cfc0228f6900861a5c7ad4045808a008c0018deb006600143aa813d022e3cfc0898a150c8a084c08a859105f60b6c1d882d90fe209fc23b4045800637ac01980050eaa010409e81171e7e3dac01186971d96000c6f58f5b00863da42bb8f5111462c1a021c3cf00bd01060028755000637ac019813d022e0b7c79f40058f7a1e0c01180031bd63b2c0208f6b0c7200142be853d1ed2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27536 : (runProg 6 (evenMask 217) (s27536,get4 s27536 0) p27536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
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
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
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
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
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
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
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
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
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
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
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
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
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
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106 h108 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z792 79),Z4895,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z1935 38),(R Z5963 u82 82),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2834 127),Z6842,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z179,Z4028,Z179,Z179⟩,⟨Z1075,(R Z5155 u100 100),Z1075,Z1075⟩,⟨Z2144,Z6146,Z2144,Z2144⟩,⟨Z3073,(R Z7052 u82 82),Z3073,Z3073⟩⟩,⟨⟨Z378,(R Z4426 u32 32),Z378,Z378⟩,⟨(R u92 Z1375 92),(R (R Z5598 u32 32) u100 100),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2384,(R Z6363 u88 88),Z2384,Z2384⟩,⟨(R u127 Z3256 127),(R Z7311 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4700,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1656 u88 88),(R (R Z5769 u100 100) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2595 49),Z6619,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3491,Z7696,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3771,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,(R (R (R Z5002 u32 32) u76 76) u100 100),Z922,Z922⟩,⟨Z2019,Z6014,Z2019,Z2019⟩,⟨(R u118 Z2886 118),Z6897,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4084 u76 76) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1174,(R Z5236 u32 32),Z1174,Z1174⟩,⟨(R u108 Z2224 108),(R Z6195 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 (R u92 Z3117 92) 108),(R Z7138 u104 104),(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4496,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1454,(R Z5658 u32 32),Z1454,Z1454⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6414,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),Z7367,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z695,Z4760,Z695,Z695⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5821 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2655,Z6706,Z2655,Z2655⟩,⟨Z3559,Z7740,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z966,(R Z5032 u76 76),Z966,Z966⟩,⟨Z2040,Z6062,Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R Z6953 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z284,(R Z4146 u32 32),Z284,Z284⟩,⟨Z1248,(R Z5273 u100 100),Z1248,Z1248⟩,⟨Z2327,(R Z6238 u88 88),Z2327,Z2327⟩,⟨Z3177,(R Z7191 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u90 Z491 90),(R Z4540 u32 32),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R Z5725 u32 32) u106 106),(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2515 49),Z6522,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,(R Z7512 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z722,(R Z4838 u32 32),Z722,Z722⟩,⟨(R Z1815 u100 100),(R Z5845 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2695,(R Z6754 u82 82),Z2695,Z2695⟩,⟨Z3641,(R Z7779 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1006,(R Z5091 u32 32),Z1006,Z1006⟩,⟨Z2105,(R Z6102 u82 82),Z2105,Z2105⟩,⟨(R u90 Z3006 90),Z7006,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z340 79),Z4240,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1321 90),(R Z5443 u32 32),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u38 Z2353 38),Z6298,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u118 Z3220 118),(R Z7256 u82 82),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z567,(R Z4576 u100 100),Z567,Z567⟩,⟨(R u86 Z1541 86),(R Z5744 u32 32),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2538 113),Z6567,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,(R Z7542 u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z749 79),(R Z4866 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1879 38),Z5883,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2743 113),(R Z6793 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3738,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4910 u32 32) u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u38 Z1945 38) u54 54),Z5978,(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u127 Z2846 127),Z6853,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4038,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u118 (R u86 Z1122 86) 118),Z5168,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2154,Z6158,Z2154,Z2154⟩,⟨(R (R Z3096 u28 28) u44 44),Z7067,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R Z401 u104 104),Z4440,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5603 u32 32),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R Z2397 u106 106),(R (R Z6374 u88 88) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3261 127),(R Z7317 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4712,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5774 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6639 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R Z7705 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z939,(R (R Z5008 u32 32) u76 76),Z939,Z939⟩,⟨(R Z2027 u104 104),Z6026,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2914 49),(R Z6907 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4096 u76 76) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),(R Z5247 u32 32),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),(R Z6203 u82 82),(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨(R u63 Z3128 63),Z7160,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4515 u32 32) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,(R Z5662 u32 32),Z1471,Z1471⟩,⟨(R Z2477 u44 44),Z6434,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3298 127),(R Z7379 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z707,Z4771,Z707,Z707⟩,⟨Z1772,Z5826,Z1772,Z1772⟩,⟨Z2665,Z6720,Z2665,Z2665⟩,⟨Z3578,Z7745,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,(R Z5049 u76 76),Z971,Z971⟩,⟨(R u38 Z2044 38),Z6071,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2965,(R Z6985 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z295 u102 102),Z4176,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1262 90),Z5287,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2331,Z6255,Z2331,Z2331⟩,⟨(R Z3198 u54 54),(R (R Z7207 u82 82) u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4548 u32 32),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1527 90),(R Z5729 u32 32),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2526 113),Z6535,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,(R Z7518 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4852 u32 32) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1822,Z5853,Z1822,Z1822⟩,⟨(R Z2699 u100 100),(R Z6761 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3649,(R Z7799 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3980,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1037,(R (R Z5138 u32 32) u100 100),Z1037,Z1037⟩,⟨Z2121,(R Z6114 u88 88),Z2121,Z2121⟩,⟨(R u63 Z3025 63),Z7012,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4250,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z5456 u32 32),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u38 Z2359 38),Z6314,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3226,(R Z7269 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4636,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u90 Z1545 90),(R Z5748 u32 32),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2544 49),Z6578,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3454,(R (R Z7549 u88 88) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z754 79),Z4879,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,Z5903,Z1911,Z1911⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6798 u88 88),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4926 u32 32) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,Z5990,Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R Z6866 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4052 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1132,(R Z5177 u106 106),Z1132,Z1132⟩,⟨(R Z2162 u44 44),(R Z6170 u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u108 Z3105 108),(R Z7091 u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4460,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z5607 u32 32),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2401,(R Z6386 u88 88),Z2401,Z2401⟩,⟨(R u63 Z3266 63),Z7344,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z676,Z4720,Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5779 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z6658,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,(R Z7714 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z949,(R (R Z5013 u76 76) u100 100),Z949,Z949⟩,⟨(R u38 Z2032 38),(R Z6034 u82 82),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u49 Z2927 49),(R Z6918 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z247,(R Z4106 u76 76),Z247,Z247⟩,⟨Z1192,(R (R Z5261 u32 32) u106 106),Z1192,Z1192⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6211 u82 82),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3153 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z455,(R (R Z4526 u32 32) u106 106),Z455,Z455⟩,⟨Z1493,(R (R Z5709 u32 32) u100 100),Z1493,Z1493⟩,⟨(R u108 Z2493 108),Z6495,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3318,(R (R Z7404 u88 88) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z713,Z4780,Z713,Z713⟩,⟨Z1789,Z5830,Z1789,Z1789⟩,⟨Z2671,(R Z6731 u82 82),Z2671,Z2671⟩,⟨Z3595,(R Z7753 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3873,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z977,(R Z5063 u100 100),Z977,Z977⟩,⟨Z2048,Z6078,Z2048,Z2048⟩,⟨(R Z2988 u26 26),(R Z6994 u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),Z4194,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1268 90),(R Z5295 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2343,Z6270,Z2343,Z2343⟩,⟨(R Z3203 u54 54),(R Z7238 u82 82),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4552 u32 32),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1533 90),(R (R Z5734 u32 32) u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2530 113),(R Z6543 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3399,(R (R Z7524 u88 88) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z741 15),(R Z4856 u32 32),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1830,Z5858,Z1830,Z1830⟩,⟨(R u49 Z2718 49),Z6770,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3671,(R Z7820 u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z141,Z4004,Z141,Z141⟩,⟨(R Z1046 u22 22),(R Z5145 u32 32),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2130 u106 106),Z6130,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),(R Z7019 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z359,(R Z4328 u32 32),Z359,Z359⟩,⟨Z1355,(R Z5462 u32 32),Z1355,Z1355⟩,⟨(R u38 Z2363 38),Z6334,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3242 63),(R Z7282 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z618,(R Z4658 u106 106),Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5752 u32 32),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2551 49),Z6591,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z7590 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z760 15),(R Z4884 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1920 u102 102),Z5931,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6815,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u22 22),(R Z4935 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2001,Z5998,Z2001,Z2001⟩,⟨(R Z2880 u54 54),Z6882,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4076 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1154,Z5210,Z1154,Z1154⟩,⟨(R u108 Z2217 108),(R Z6182 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3111 108),Z7131,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4470 u32 32),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R (R Z5653 u32 32) u100 100),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6399 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),Z7356,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z690,(R (R Z4740 u32 32) u76 76),Z690,Z690⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5783 u100 100),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2635 113),Z6670,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3547,Z7729,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,(R (R Z5020 u76 76) u100 100),Z961,Z961⟩,⟨Z2036,(R Z6046 u88 88),Z2036,Z2036⟩,⟨(R u113 Z2946 113),Z6929,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4120 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1205 u22 22),(R Z5267 u32 32),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2313,(R Z6223 u82 82),Z2313,Z2313⟩,⟨(R u127 Z3164 127),(R (R Z7181 u82 82) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z472,(R Z4532 u32 32),Z472,Z472⟩,⟨Z1497,(R (R Z5713 u32 32) u100 100),Z1497,Z1497⟩,⟨(R u49 Z2510 49),(R Z6507 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,(R Z7468 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z718,(R Z4802 u32 32),Z718,Z718⟩,⟨Z1810,(R Z5839 u106 106),Z1810,Z1810⟩,⟨Z2680,Z6747,Z2680,Z2680⟩,⟨Z3620,Z7765,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z986,Z5069,Z986,Z986⟩,⟨Z2083,Z6090,Z2083,Z2083⟩,⟨Z2992,Z7000,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z328 79),Z4224,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1287,Z5308,Z1287,Z1287⟩,⟨Z2348,Z6290,Z2348,Z2348⟩,⟨(R u118 Z3212 118),(R Z7249 u82 82),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4564 u100 100) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5739 u32 32),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2534 113),Z6555,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R Z7530 u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4861 u100 100) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,Z5864,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6779 u88 88),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3682,Z7839,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z161,(R Z4012 u100 100),Z161,Z161⟩,⟨(R u86 Z1053 86),(R (R Z5150 u100 100) u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2135,Z6138,Z2135,Z2135⟩,⟨(R u127 Z3062 127),(R Z7043 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z372,Z4362,Z372,Z372⟩,⟨(R Z1366 u28 28),(R Z5493 u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2367,(R Z6350 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3250 127),Z7303,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4680,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5764 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6603 u104 104),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3465,Z7689,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z767 15),Z4890,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1928 38),Z5955,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z2814 63),Z6835,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3724,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z793 79),Z4896,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1937 38),Z5966,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z2837 127),Z6845,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z188 u76 76),Z4032,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u86 Z1110 86),(R Z5156 u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2145,Z6147,Z2145,Z2145⟩,⟨Z3082,(R Z7054 u88 88),Z3082,Z3082⟩⟩,⟨⟨Z380,(R Z4427 u32 32),Z380,Z380⟩,⟨(R u92 Z1376 92),(R Z5600 u32 32),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2390,(R Z6366 u88 88),Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R Z7312 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4701,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5770 u100 100) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2596 49),Z6627,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3493,(R Z7698 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,(R (R Z5004 u32 32) u76 76),Z934,Z934⟩,⟨Z2022,Z6015,Z2022,Z2022⟩,⟨(R u118 Z2896 118),Z6900,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4090 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),(R Z5237 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2225 108),(R Z6198 u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3124,Z7142,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),Z4500,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1455,(R Z5659 u32 32),Z1455,Z1455⟩,⟨Z2454,(R Z6422 u104 104),Z2454,Z2454⟩,⟨(R u127 Z3295 127),(R Z7370 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z702,Z4762,Z702,Z702⟩,⟨Z1765,Z5823,Z1765,Z1765⟩,⟨Z2656,Z6707,Z2656,Z2656⟩,⟨Z3561,(R Z7741 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z967,(R (R Z5037 u76 76) u106 106),Z967,Z967⟩,⟨(R u38 Z2041 38),Z6063,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2956 113),(R Z6955 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4148 u32 32),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1257 u26 26),(R Z5274 u100 100),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2328,Z6242,Z2328,Z2328⟩,⟨Z3184,(R (R Z7202 u82 82) u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u90 Z502 90),(R Z4542 u32 32),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),(R Z5726 u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u49 Z2518 49),Z6530,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R Z7513 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z723,Z4846,Z723,Z723⟩,⟨Z1817,(R Z5847 u106 106),Z1817,Z1817⟩,⟨(R Z2696 u100 100),(R Z6755 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3642,(R Z7781 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 Z1016 92),(R Z5095 u106 106),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2107,(R Z6103 u82 82),Z2107,Z2107⟩,⟨(R Z3012 u106 106),Z7008,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4242,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1324 90),Z5446,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u38 Z2356 38),Z6306,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u118 Z3221 118),(R (R Z7258 u82 82) u104 104),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z576,(R Z4582 u100 100),Z576,Z576⟩,⟨Z1542,(R Z5745 u32 32),Z1542,Z1542⟩,⟨(R u113 Z2540 113),Z6570,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3439,(R Z7543 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z750 79),(R Z4867 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1880 38),(R Z5887 u82 82),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2745 113),(R Z6795 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4913 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1946 38),Z5979,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u127 Z2847 127),(R Z6856 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4040,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5169,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2155,Z6159,Z2155,Z2155⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7085 u88 88),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4442 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z5604 u32 32),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R Z2398 u102 102),(R (R Z6375 u88 88) u104 104),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3263 127),(R Z7319 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4714,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5775 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6643 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,Z7708,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z940,(R (R Z5009 u32 32) u76 76),Z940,Z940⟩,⟨(R Z2028 u104 104),Z6027,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2917 49),(R Z6909 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4098 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1181,Z5256,Z1181,Z1181⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R (R Z6206 u82 82) u104 104),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108)⟩,⟨(R u63 Z3140 63),Z7162,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4516 u32 32) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,Z5683,Z1490,Z1490⟩,⟨Z2478,Z6438,Z2478,Z2478⟩,⟨(R u127 Z3299 127),(R Z7380 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z708,(R Z4773 u32 32),Z708,Z708⟩,⟨Z1786,Z5827,Z1786,Z1786⟩,⟨Z2667,Z6721,Z2667,Z2667⟩,⟨Z3579,(R Z7748 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,Z5058,Z973,Z973⟩,⟨(R u38 Z2045 38),(R Z6073 u104 104),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2968,Z6988,Z2968,Z2968⟩⟩,⟨⟨Z300,Z4180,Z300,Z300⟩,⟨(R u90 Z1264 90),Z5289,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2338,Z6262,Z2338,Z2338⟩,⟨(R Z3199 u54 54),(R (R (R Z7208 u82 82) u88 88) u104 104),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4549 u32 32),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u86 Z1528 86),(R Z5730 u32 32),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2527 113),Z6538,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,(R Z7519 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z734 15),(R Z4853 u32 32),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1824,Z5854,Z1824,Z1824⟩,⟨Z2700,(R Z6765 u88 88),Z2700,Z2700⟩,⟨Z3651,(R Z7800 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3982,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1038,(R Z5140 u32 32),Z1038,Z1038⟩,⟨Z2122,Z6118,Z2122,Z2122⟩,⟨(R u63 Z3037 63),Z7015,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,Z4318,Z349,Z349⟩,⟨(R u90 Z1333 90),(R (R Z5457 u32 32) u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2360,(R Z6322 u104 104),Z2360,Z2360⟩,⟨(R u63 Z3234 63),(R Z7271 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4638,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u86 Z1546 86),(R Z5749 u32 32),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2545 49),Z6586,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3455,(R (R Z7551 u88 88) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z757 79),Z4880,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,Z5911,Z1912,Z1912⟩,⟨(R u118 Z2790 118),(R (R Z6799 u88 88) u104 104),(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4927 u76 76) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1978,Z5991,Z1978,Z1978⟩,⟨Z2855,(R Z6868 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z201 1),(R Z4056 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1135,Z5180,Z1135,Z1135⟩,⟨Z2189,(R Z6174 u82 82),Z2189,Z2189⟩,⟨(R u108 (R u92 Z3107 92) 108),(R Z7094 u88 88),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨Z406,Z4464,Z406,Z406⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z5610 u100 100) u106 106),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6387 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7346 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z677,Z4724,Z677,Z677⟩,⟨Z1712,(R Z5780 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6659,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3519,(R Z7715 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z950,(R (R (R Z5014 u76 76) u100 100) u106 106),Z950,Z950⟩,⟨(R u38 Z2033 38),(R Z6035 u82 82),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u49 Z2932 49),Z6922,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4108 u76 76),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1201,(R Z5264 u32 32),Z1201,Z1201⟩,⟨(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R Z6218 u82 82),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108)⟩,⟨(R u127 Z3154 127),(R Z7177 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z459,(R (R Z4527 u32 32) u106 106),Z459,Z459⟩,⟨Z1494,(R (R (R Z5710 u32 32) u100 100) u106 106),Z1494,Z1494⟩,⟨(R u108 Z2499 108),Z6498,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3320,Z7444,Z3320,Z3320⟩⟩,⟨⟨Z715,Z4781,Z715,Z715⟩,⟨Z1791,Z5832,Z1791,Z1791⟩,⟨Z2672,Z6738,Z2672,Z2672⟩,⟨Z3596,Z7755,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨Z980,Z5065,Z980,Z980⟩,⟨Z2049,Z6079,Z2049,Z2049⟩,⟨(R Z2989 u26 26),Z6995,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z314 15),Z4204,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1271 90),(R Z5296 u106 106),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2344,Z6278,Z2344,Z2344⟩,⟨(R u118 Z3208 118),(R (R Z7241 u82 82) u104 104),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4558 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1534 86),(R (R Z5735 u32 32) u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2531 113),Z6546,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R Z7525 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z742 79),(R Z4857 u32 32),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1831,Z5859,Z1831,Z1831⟩,⟨(R u49 Z2719 49),Z6771,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3672,(R Z7827 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z158,(R Z4006 u32 32),Z158,Z158⟩,⟨(R Z1048 u22 22),(R Z5146 u32 32),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2131 u106 106),Z6131,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),(R Z7021 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z365,(R Z4342 u106 106),Z365,Z365⟩,⟨Z1356,(R Z5463 u32 32),Z1356,Z1356⟩,⟨Z2364,Z6335,Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R Z7291 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4660 u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5761 u100 100) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6598,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3462,(R Z7598 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z762 15),(R Z4886 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1922 u102 102),Z5943,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6829,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z888 u26 26),(R (R Z4955 u32 32) u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2002,(R Z6002 u104 104),Z2002,Z2002⟩,⟨(R Z2881 u54 54),(R Z6884 u82 82),(R Z2881 u54 54),(R Z2881 u54 54)⟩⟩,⟨⟨Z218,(R (R Z4078 u32 32) u76 76),Z218,Z218⟩,⟨Z1167,(R Z5211 u32 32),Z1167,Z1167⟩,⟨(R u108 Z2218 108),(R Z6183 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 (R u92 Z3113 92) 108),Z7133,(R u108 (R u92 Z3113 92) 108),(R u108 (R u92 Z3113 92) 108)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4471 u32 32),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1447,(R Z5655 u32 32),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6406,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3291 127),Z7359,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z692,(R Z4745 u76 76),Z692,Z692⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5817 u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2636 113),Z6671,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3553,Z7733,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z962,(R (R Z5029 u76 76) u106 106),Z962,Z962⟩,⟨Z2037,(R Z6047 u88 88),Z2037,Z2037⟩,⟨(R u113 Z2947 113),(R Z6949 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z275,Z4124,Z275,Z275⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5269 u100 100),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2318,(R Z6230 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R Z7184 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z474,(R Z4534 u32 32),Z474,Z474⟩,⟨Z1499,(R (R Z5714 u32 32) u100 100),Z1499,Z1499⟩,⟨(R u49 Z2511 49),Z6510,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3328,(R Z7471 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z719,(R Z4803 u100 100),Z719,Z719⟩,⟨(R Z1812 u100 100),(R Z5840 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2684,(R Z6748 u82 82),Z2684,Z2684⟩,⟨Z3632,Z7767,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z989,Z5070,Z989,Z989⟩,⟨Z2084,Z6091,Z2084,Z2084⟩,⟨(R u90 Z2995 90),Z7001,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z331 79),Z4232,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5310,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u38 Z2350 38),Z6291,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u118 Z3214 118),(R (R Z7250 u82 82) u104 104),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4566 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1538 90),(R Z5741 u32 32),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2535 113),Z6558,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3432,(R (R Z7532 u88 88) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z746 79),(R Z4863 u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1873 38),Z5866,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6783,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3683,Z7841,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z164,Z4018,Z164,Z164⟩,⟨(R u86 Z1057 86),(R Z5151 u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2141,Z6139,Z2141,Z2141⟩,⟨(R u127 Z3063 127),(R Z7045 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z374,Z4366,Z374,Z374⟩,⟨(R u92 Z1369 92),Z5501,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u38 Z2368 38),(R Z6351 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3252 127),(R Z7307 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4694,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5765 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6607,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3467,(R Z7690 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z786 79),Z4892,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1929 38),Z5958,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2815 63),Z6836,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z794 79),Z4898,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1939 38),Z5970,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2840 127),Z6847,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4034,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u118 (R u86 Z1111 86) 118),(R Z5165 u106 106),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2146,Z6154,Z2146,Z2146⟩,⟨(R Z3092 u44 44),Z7058,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z390,(R Z4428 u32 32),Z390,Z390⟩,⟨Z1393,(R (R Z5601 u32 32) u106 106),Z1393,Z1393⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6371 u88 88),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3259 127),(R (R Z7313 u88 88) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4703,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5771 u100 100) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),(R Z6630 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,Z7701,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R (R Z5006 u32 32) u76 76),Z935,Z935⟩,⟨(R Z2024 u104 104),Z6018,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6901 u82 82),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4092 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),Z5244,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2241,(R Z6199 u82 82),Z2241,Z2241⟩,⟨(R u63 Z3126 63),(R Z7155 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4512,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1464,(R Z5660 u32 32),Z1464,Z1464⟩,⟨(R Z2475 u44 44),(R Z6423 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3296 127),Z7373,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z704,Z4763,Z704,Z704⟩,⟨Z1770,Z5824,Z1770,Z1770⟩,⟨Z2657,Z6713,Z2657,Z2657⟩,⟨Z3572,Z7742,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R Z5044 u76 76),Z969,Z969⟩,⟨(R u38 Z2042 38),Z6066,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2958 113),(R Z6958 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4160,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1259 u26 26),(R Z5275 u100 100),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2329,Z6250,Z2329,Z2329⟩,⟨Z3190,(R (R Z7204 u82 82) u88 88),Z3190,Z3190⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4544 u32 32),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5727 u32 32),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2524 49),Z6531,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3366,(R Z7514 u88 88),Z3366,Z3366⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4849 u32 32) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1819,(R Z5849 u106 106),Z1819,Z1819⟩,⟨(R Z2697 u100 100),(R Z6756 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3644,Z7795,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z5116 u32 32),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2108,Z6106,Z2108,Z2108⟩,⟨Z3018,(R Z7009 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z343 79),Z4244,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5447 u106 106),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u38 Z2357 38),Z6310,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3222,(R Z7262 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R Z586 u28 28),(R Z4584 u100 100),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5746 u32 32),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2541,(R Z6574 u104 104),Z2541,Z2541⟩,⟨Z3451,(R (R Z7546 u88 88) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z751 79),(R Z4876 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1881 38),Z5891,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u118 Z2781 118),(R Z6796 u88 88),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4920 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u38 Z1948 38) u54 54),Z5986,(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u127 Z2849 127),Z6860,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4044,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1129,Z5170,Z1129,Z1129⟩,⟨Z2156,Z6166,Z2156,Z2156⟩,⟨(R u108 Z3100 108),(R (R Z7088 u88 88) u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4454,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u92 Z1427 92),(R Z5605 u32 32),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6378 u88 88),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3264,Z7328,Z3264,Z3264⟩⟩,⟨⟨Z669,Z4716,Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5777 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6650 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3501,Z7711,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z941,(R (R Z5010 u32 32) u76 76),Z941,Z941⟩,⟨Z2029,Z6030,Z2029,Z2029⟩,⟨(R u49 Z2920 49),(R (R Z6910 u82 82) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4100 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1188,(R (R Z5258 u32 32) u100 100),Z1188,Z1188⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),(R (R Z6207 u82 82) u104 104),(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨(R u127 Z3151 127),Z7169,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4522 u32 32),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1491,(R Z5689 u106 106),Z1491,Z1491⟩,⟨(R Z2479 u44 44),Z6447,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3300 127),Z7387,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z710,(R Z4774 u100 100),Z710,Z710⟩,⟨Z1787,Z5828,Z1787,Z1787⟩,⟨Z2669,(R Z6724 u104 104),Z2669,Z2669⟩,⟨Z3589,(R Z7750 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z974,Z5060,Z974,Z974⟩,⟨(R u38 Z2046 38),(R Z6074 u104 104),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2977,Z6991,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z302 15),Z4184,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1265 90),(R Z5292 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2339,(R Z6266 u104 104),Z2339,Z2339⟩,⟨Z3200,(R (R Z7211 u82 82) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z518 15),(R Z4550 u32 32),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5731 u32 32),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2528 113),Z6539,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3393,(R Z7522 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z735 15),(R Z4854 u32 32),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1825,Z5855,Z1825,Z1825⟩,⟨(R u49 Z2713 49),Z6768,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3661,(R Z7802 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3990,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1044 u22 22),(R (R Z5141 u32 32) u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2125,Z6126,Z2125,Z2125⟩,⟨(R u127 Z3045 127),(R Z7016 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z353,Z4322,Z353,Z353⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5460 u32 32),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2361,(R Z6323 u104 104),Z2361,Z2361⟩,⟨(R u63 Z3235 63),(R (R Z7274 u82 82) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4640,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1553,(R Z5750 u32 32),Z1553,Z1553⟩,⟨(R u49 Z2549 49),Z6587,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R Z7556 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z758,Z4882,Z758,Z758⟩,⟨(R Z1918 u102 102),Z5915,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z6802 u88 88),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z4930 u76 76) u106 106),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1989,Z5994,Z1989,Z1989⟩,⟨Z2859,Z6873,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z207 1),(R Z4062 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1136,Z5186,Z1136,Z1136⟩,⟨(R Z2212 u44 44),(R (R Z6178 u82 82) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3109 108),Z7124,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u1 Z411 1),Z4468,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z5611 u100 100),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6390 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),Z7354,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z683,Z4732,Z683,Z683⟩,⟨(R u38 Z1723 38),(R Z5781 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2633 113),Z6662,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3521,Z7719,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z951,(R (R Z5015 u76 76) u100 100),Z951,Z951⟩,⟨(R u38 Z2034 38),Z6038,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2940 113),Z6924,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u38 Z260 38),(R Z4112 u76 76),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5265 u32 32),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2295,(R Z6219 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3162 127),(R Z7178 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z463,(R (R Z4528 u32 32) u106 106),Z463,Z463⟩,⟨Z1495,(R (R Z5711 u32 32) u100 100),Z1495,Z1495⟩,⟨(R Z2504 u104 104),Z6502,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3323,(R Z7446 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z716,Z4782,Z716,Z716⟩,⟨Z1808,Z5833,Z1808,Z1808⟩,⟨Z2673,Z6742,Z2673,Z2673⟩,⟨Z3602,Z7756,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z982,Z5067,Z982,Z982⟩,⟨Z2050,Z6086,Z2050,Z2050⟩,⟨(R Z2990 u26 26),Z6997,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4210 u32 32),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1277,Z5303,Z1277,Z1277⟩,⟨Z2345,Z6279,Z2345,Z2345⟩,⟨Z3209,(R Z7244 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z550 79),(R Z4560 u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u86 Z1535 86),(R (R Z5736 u32 32) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2532 113),Z6547,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,(R Z7527 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z743 79),(R Z4858 u32 32),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1834,Z5861,Z1834,Z1834⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6772 u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3675,(R Z7829 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z159,(R Z4008 u32 32),Z159,Z159⟩,⟨(R u86 Z1051 86),(R Z5147 u32 32),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2133 u106 106),Z6134,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),Z7026,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z366,Z4354,Z366,Z366⟩,⟨(R Z1362 u28 28),(R (R Z5466 u100 100) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u38 Z2365 38),Z6338,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3248 127),(R Z7293 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4666 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5762 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2569 113),Z6599,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3463,(R Z7615 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z763 15),(R Z4887 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1925 38),Z5951,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2806,Z6830,Z2806,Z2806⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4980 u32 32) u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2015,(R Z6003 u104 104),Z2015,Z2015⟩,⟨(R Z2883 u54 54),Z6891,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4080 u32 32) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,Z5218,Z1168,Z1168⟩,⟨(R u108 Z2219 108),(R Z6190 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3114 108),Z7134,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4472 u32 32),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1452,(R (R Z5656 u32 32) u106 106),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6410,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),Z7361,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z693,(R Z4746 u76 76),Z693,Z693⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5819 u106 106),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2645,Z6691,Z2645,Z2645⟩,⟨Z3555,(R Z7734 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3847,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z964,(R Z5030 u76 76),Z964,Z964⟩,⟨Z2038,Z6050,Z2038,Z2038⟩,⟨(R u113 Z2952 113),(R Z6951 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z276 86),Z4130,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1235,(R (R Z5270 u100 100) u106 106),Z1235,Z1235⟩,⟨Z2319,(R Z6231 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R Z7185 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4536 u32 32),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1500,(R (R Z5715 u32 32) u100 100),Z1500,Z1500⟩,⟨(R u49 Z2512 49),Z6518,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3335,(R Z7473 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z720,Z4811,Z720,Z720⟩,⟨(R Z1813 u100 100),(R Z5843 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2691,(R Z6749 u82 82),Z2691,Z2691⟩,⟨Z3637,(R Z7769 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 Z1004 92),Z5071,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2087,Z6098,Z2087,Z2087⟩,⟨(R u90 Z2998 90),(R Z7002 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z334 79),Z4236,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5312,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2351,(R Z6294 u88 88),Z2351,Z2351⟩,⟨Z3215,(R Z7251 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z557 79),(R Z4570 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1539 90),(R Z5742 u32 32),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2536 113),Z6559,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3433,(R Z7536 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z747 79),(R Z4864 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1874 38),Z5875,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2738 113),(R Z6786 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3684⟩⟩,⟨⟨⟨Z165,Z4020,Z165,Z165⟩,⟨(R u86 Z1058 86),(R Z5152 u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2142,(R Z6142 u104 104),Z2142,Z2142⟩,⟨Z3068,(R Z7047 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z375,Z4424,Z375,Z375⟩,⟨(R u92 Z1370 92),Z5506,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2377,(R Z6358 u88 88),Z2377,Z2377⟩,⟨(R u127 Z3253 127),(R Z7309 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4696,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u92 Z1644 92),(R Z5766 u100 100),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u113 Z2575 113),Z6615,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,Z7693,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z787 79),Z4893,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z1931 38),Z5959,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2820 63),Z6839,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4901,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1942 38),(R Z5974 u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2841 127),(R Z6849 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z190 u100 100),Z4036,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z5166,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2153,Z6155,Z2153,Z2153⟩,⟨(R (R Z3094 u28 28) u44 44),Z7062,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4432 u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5602 u32 32),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z6373 u88 88) u104 104),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3260 127),(R Z7316 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4710,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5773 u100 100) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6631 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,Z7702,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R (R Z5007 u32 32) u76 76),Z938,Z938⟩,⟨(R Z2025 u104 104),Z6019,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,(R (R Z6903 u82 82) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4094 u76 76) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1179 u88 88),Z5245,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2274 108),(R Z6202 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3127 63),Z7159,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4514 u32 32) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,(R Z5661 u32 32),Z1470,Z1470⟩,⟨(R Z2476 u44 44),Z6426,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3297 127),Z7374,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z706,Z4769,Z706,Z706⟩,⟨Z1771,Z5825,Z1771,Z1771⟩,⟨Z2664,(R Z6714 u82 82),Z2664,Z2664⟩,⟨Z3575,Z7744,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3860,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,(R Z5048 u76 76),Z970,Z970⟩,⟨(R u38 Z2043 38),Z6067,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2961,Z6982,Z2961,Z2961⟩⟩,⟨⟨(R u86 Z290 86),Z4172,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1260 u26 26),(R Z5285 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2330,Z6254,Z2330,Z2330⟩,⟨Z3196,(R (R Z7205 u82 82) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z512,(R Z4546 u32 32),Z512,Z512⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R Z5728 u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R u113 Z2525 113),Z6534,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,(R (R Z7515 u88 88) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z728 15),(R Z4851 u32 32),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1821,(R Z5850 u106 106),Z1821,Z1821⟩,⟨(R Z2698 u100 100),(R (R Z6757 u82 82) u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3647,(R Z7797 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3976 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1023,(R Z5127 u32 32),Z1023,Z1023⟩,⟨Z2109,Z6110,Z2109,Z2109⟩,⟨(R u63 Z3024 63),Z7010,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4248,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R (R Z5454 u32 32) u100 100),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2358,Z6311,Z2358,Z2358⟩,⟨(R u118 Z3223 118),(R (R Z7265 u82 82) u104 104),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R Z587 u44 44),Z4634,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5747 u32 32),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2543 49),(R Z6575 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,(R (R Z7548 u88 88) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z752 79),Z4877,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1897,Z5895,Z1897,Z1897⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6797 u88 88),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4922 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u38 Z1949 38) u54 54),Z5987,(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨(R u127 Z2850 127),(R Z6865 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z194,Z4048,Z194,Z194⟩,⟨Z1130,(R Z5174 u106 106),Z1130,Z1130⟩,⟨(R Z2157 u44 44),Z6167,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u92 Z3101 92),(R Z7089 u88 88),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4456,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u92 Z1429 92),(R Z5606 u32 32),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6379 u88 88),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3265 63),Z7343,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,Z4718,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5778 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),(R Z6651 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3506,(R Z7712 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨Z948,(R (R Z5011 u32 32) u76 76),Z948,Z948⟩,⟨(R u38 Z2031 38),Z6031,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u49 Z2921 49),(R Z6914 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z244,(R Z4104 u76 76),Z244,Z244⟩,⟨Z1189,(R Z5260 u32 32),Z1189,Z1189⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R Z6210 u82 82),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108)⟩,⟨(R u127 Z3152 127),Z7171,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4524 u32 32),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1492,Z5700,Z1492,Z1492⟩,⟨(R u108 Z2492 108),Z6494,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3317,(R Z7398 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z712,(R Z4777 u106 106),Z712,Z712⟩,⟨Z1788,Z5829,Z1788,Z1788⟩,⟨Z2670,Z6727,Z2670,Z2670⟩,⟨Z3591,(R Z7751 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,(R Z5062 u32 32),Z976,Z976⟩,⟨Z2047,(R Z6075 u104 104),Z2047,Z2047⟩,⟨(R Z2987 u26 26),Z6993,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),Z4188,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1267 90),(R Z5293 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2342,(R Z6267 u104 104),Z2342,Z2342⟩,⟨(R Z3201 u54 54),(R (R Z7212 u82 82) u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4551 u32 32),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1532 90),(R (R Z5733 u32 32) u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2529 113),(R Z6542 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,(R Z7523 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z737 15),(R Z4855 u32 32),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1828,Z5857,Z1828,Z1828⟩,⟨(R u49 Z2717 49),Z6769,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3665,(R Z7819 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z139,Z4000,Z139,Z139⟩,⟨(R Z1045 u22 22),(R Z5144 u32 32),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2128,Z6127,Z2128,Z2128⟩,⟨(R u127 Z3049 127),(R Z7018 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z356,(R Z4326 u32 32),Z356,Z356⟩,⟨Z1341,(R Z5461 u32 32),Z1341,Z1341⟩,⟨(R u38 Z2362 38),Z6326,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3239 63),(R (R Z7275 u82 82) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4648,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5751 u32 32),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2550 49),Z6590,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,(R Z7563 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z759 15),(R Z4883 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1919 u102 102),Z5919,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6803 u88 88),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z4934 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1999,Z5995,Z1999,Z1999⟩,⟨Z2878,Z6880,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z212 1),(R Z4072 u76 76),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1153,Z5209,Z1153,Z1153⟩,⟨(R Z2214 u44 44),(R (R Z6179 u82 82) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u92 Z3110 92),(R Z7130 u104 104),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4469 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1438 92),Z5645,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6398 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3270 63),(R Z7355 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z688,(R Z4734 u76 76),Z688,Z688⟩,⟨Z1736,(R Z5782 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2634 113),Z6663,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,Z7727,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z960,(R (R Z5016 u76 76) u100 100),Z960,Z960⟩,⟨Z2035,Z6042,Z2035,Z2035⟩,⟨(R u113 Z2943 113),(R Z6925 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4116 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1204 u22 22) u32 32),(R Z5266 u32 32),(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨Z2300,(R Z6222 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R Z7180 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z470,(R Z4530 u32 32),Z470,Z470⟩,⟨Z1496,(R (R Z5712 u32 32) u100 100),Z1496,Z1496⟩,⟨(R u49 Z2509 49),(R Z6506 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,Z7450,Z3324,Z3324⟩⟩,⟨⟨Z717,Z4801,Z717,Z717⟩,⟨Z1809,Z5834,Z1809,Z1809⟩,⟨Z2678,Z6744,Z2678,Z2678⟩,⟨Z3613,Z7758,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z983,Z5068,Z983,Z983⟩,⟨Z2055,Z6087,Z2055,Z2055⟩,⟨(R Z2991 u26 26),Z6998,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4212 u32 32),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1280,Z5307,Z1280,Z1280⟩,⟨Z2347,Z6282,Z2347,Z2347⟩,⟨(R u118 Z3211 118),(R Z7248 u82 82),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4562 u100 100) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1536,(R (R Z5737 u32 32) u106 106),Z1536,Z1536⟩,⟨(R u113 Z2533 113),Z6554,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R Z7528 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z744 79),(R Z4860 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1837,Z5863,Z1837,Z1837⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6776,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3680,(R Z7831 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z160,(R Z4010 u100 100),Z160,Z160⟩,⟨(R u86 Z1052 86),(R Z5149 u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2134 u106 106),Z6135,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),Z7033,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z369,Z4358,Z369,Z369⟩,⟨(R Z1364 u28 28),Z5484,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u38 Z2366 38),Z6347,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3249 127),Z7297,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4678,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5763 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),(R Z6602 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3464,Z7688,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z765 15),Z4889,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z1926 38),Z5954,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u63 Z2808 63),(R Z6832 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R (R Z4991 u32 32) u76 76),Z917,Z917⟩,⟨Z2016,Z6006,Z2016,Z2016⟩,⟨Z2884,Z6895,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4082 u76 76) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1171,Z5220,Z1171,Z1171⟩,⟨(R u108 Z2223 108),(R Z6194 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 (R u92 Z3116 92) 108),Z7136,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R u65 Z434 65),Z4484,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1453,(R Z5657 u32 32),Z1453,Z1453⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6411,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),(R Z7363 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z694,(R Z4757 u32 32),Z694,Z694⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5820 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2647,Z6699,Z2647,Z2647⟩,⟨Z3557,Z7738,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3848,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z965,(R Z5031 u76 76),Z965,Z965⟩,⟨Z2039,Z6058,Z2039,Z2039⟩,⟨(R u113 Z2953 113),(R (R Z6952 u88 88) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z281 86),Z4140,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1247,(R Z5272 u100 100),Z1247,Z1247⟩,⟨Z2326,Z6234,Z2326,Z2326⟩,⟨Z3175,(R (R Z7188 u82 82) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z484 u26 26),(R Z4538 u32 32),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1510,(R (R Z5716 u32 32) u100 100),Z1510,Z1510⟩,⟨(R u49 Z2514 49),Z6519,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,(R (R Z7494 u88 88) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z721,(R Z4827 u32 32),Z721,Z721⟩,⟨(R Z1814 u100 100),(R Z5844 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2694 u100 100),(R (R Z6750 u82 82) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3639,(R Z7778 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 Z1005 92),Z5090,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2104,Z6099,Z2104,Z2104⟩,⟨(R u90 Z3004 90),Z7003,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z335 79),Z4238,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z5432 u32 32),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2352,(R Z6295 u88 88),Z2352,Z2352⟩,⟨(R u118 Z3217 118),(R Z7254 u82 82),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4574 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u86 Z1540 86),(R Z5743 u32 32),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2537 113),Z6566,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3434,(R (R Z7539 u88 88) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z748 79),(R Z4865 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1875 38),Z5879,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2739 113),Z6790,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3686⟩⟩,⟨⟨⟨Z173,(R Z4022 u106 106),Z173,Z173⟩,⟨Z1064,(R Z5154 u100 100),Z1064,Z1064⟩,⟨Z2143,(R Z6143 u104 104),Z2143,Z2143⟩,⟨Z3071,(R Z7050 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z377,(R Z4425 u32 32),Z377,Z377⟩,⟨(R u92 Z1371 92),(R Z5587 u32 32),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2378,(R Z6362 u88 88),Z2378,Z2378⟩,⟨(R u127 Z3254 127),(R Z7310 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4698,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u92 Z1645 92),(R (R Z5768 u100 100) u106 106),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨Z2594,Z6618,Z2594,Z2594⟩,⟨Z3489,Z7694,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z788 79),Z4894,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1933 38),(R Z5962 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2826 63),(R Z6841 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27536 ok27536)
