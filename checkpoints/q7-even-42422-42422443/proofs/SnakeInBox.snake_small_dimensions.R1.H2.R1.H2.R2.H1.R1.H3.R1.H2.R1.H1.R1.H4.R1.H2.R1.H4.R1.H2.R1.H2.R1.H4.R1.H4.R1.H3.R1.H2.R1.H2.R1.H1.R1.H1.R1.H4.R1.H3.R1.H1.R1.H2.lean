import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s30585 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 57349) (lf 57349)) (node (lf 221207) (lf 113260167282716) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 12819333180) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 134152767569976) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9740061028098951421958) (lf 3178861) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1035927981531652230) (lf 1008906378532012084) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 53331750412305) (lf 107758515617860) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007283) (lf 8560136028093227171896) (lf 2007283) (lf 2007283))) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (node (lf 133053390676114) (lf 8265123247394833252438) (lf 133053390676114) (lf 133053390676114)) (node (lf 15101272279) (lf 93467615510536) (lf 15101272279) (lf 15101272279)) (lf 114852675792889672658288700)) (node (node (lf 963870385950048390) (lf 11677319192) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109995) (lf 747678908379611156) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 118757188632596) (lf 1892547) (lf 1892547)) (lf 3178765))) (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 1564815) (lf 11274715176) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 14496235583) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 127556503011396) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033287691) (lf 3309941) (lf 5033287691) (lf 5033287691)) (node (lf 15637749897) (lf 15033172020) (lf 15637749897) (lf 15637749897)) (node (lf 12470512451469747699730) (lf 1099000917913403462) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781943) (lf 9002947960054632546364) (lf 16577781943) (lf 16577781943))) (node (node (lf 936828446616682632) (lf 1008919579315667022) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772796967) (lf 9127321608) (lf 31339772796967) (lf 31339772796967)) (node (lf 999919527894007962) (lf 828737104401334280) (lf 999919527894007962) (lf 999919527894007962)) (lf 2105583)) (node (node (lf 84628054252200188107210760) (lf 1135009369000722456) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723570810909) (lf 1004418175557320724) (lf 68723570810909) (lf 68723570810909)) (node (lf 2007269) (lf 97867675353126) (lf 2007269) (lf 2007269)) (lf 3293461))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (node (lf 15100813469) (lf 9298140890235679752232) (lf 15100813469) (lf 15100813469)) (node (lf 8634058124478159274122) (lf 16376389748) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541480) (lf 134153975529546) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9887580933094851559428) (lf 286744) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1548459) (lf 123157785346106) (lf 1548459) (lf 1548459)) (node (lf 16443449493) (lf 1004421478118785104) (lf 16443449493) (lf 16443449493)) (lf 17248755897)) (node (node (lf 12013723795) (lf 9664102416) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 74772965220360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 107761535320076) (lf 1843423) (lf 1843423)) (lf 8658067553)) (node (node (lf 14698111123) (lf 756690502795198492) (lf 14698111123) (lf 14698111123)) (node (lf 1581247) (lf 1004413778718703654) (lf 1581247) (lf 1581247)) (node (lf 16577781927) (lf 103365502009386) (lf 16577781927) (lf 16577781927)) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3408225) (lf 13355835527) (lf 13355835527)) (node (lf 88858040197222780681601030) (lf 7600923345159537033262) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100949364644900102929432590) (lf 1099000916973879352) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 15570108508) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973575) (lf 864786790262095907) (lf 1140973575) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 119861129461846) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 127550328922204) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16980599003)) (node (node (lf 10182836931263069331460) (lf 783712100156669976) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416639145) (lf 860288693293219852) (lf 12416639145) (lf 12416639145)) (node (lf 843877) (lf 828739304498331660) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 85835946946058649289785356) (lf 927827290380206108) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 565315) (lf 882798991828877354) (lf 565315) (lf 565315)) (node (lf 1080992019110461608) (lf 115460666966066) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3375413)))) (node (node (node (node (lf 548869) (lf 3522881) (lf 548869) (lf 548869)) (node (lf 1319067) (lf 131951865233436) (lf 1319067) (lf 1319067)) (node (lf 12027664488512300269574) (lf 14966882372) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441600868452) (lf 114361826410556) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 756683911430455428) (lf 3309933) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727112241161) (lf 927843783054671924) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101206735) (lf 107759388057668) (lf 15101206735) (lf 15101206735)) (node (lf 2023543) (lf 909828287046959160) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 12885450816) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864371) (lf 122606687084582) (lf 64325255864371) (lf 64325255864371)) (node (lf 1794139) (lf 107761266884616) (lf 1794139) (lf 1794139)) (lf 1153060609606975676)) (node (node (lf 48929945346057) (lf 100059182432280) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150619963546) (lf 9932890132) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1089999768121016514) (lf 134150351650836) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3293453))) (node (node (node (lf 873778601320824964) (lf 3260747) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 2214830105) (lf 102265856147496) (lf 2214830105) (lf 2214830105)) (node (lf 12175328519692063694914) (lf 1826908) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040714415) (lf 114362497499206) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 10994736874783047434250) (lf 1135024762163740724) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430134419) (lf 1004418179181199434) (lf 14430134419) (lf 14430134419)) (node (lf 16577896633) (lf 1098981670956793916) (lf 16577896633) (lf 16577896633))) (node (node (lf 1204243) (lf 864770297587499024) (lf 1204243) (lf 1204243)) (node (lf 65424633258023) (lf 1004400582565707784) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057755) (lf 972852292477452296) (lf 68725987057755) (lf 68725987057755)) (lf 2056431)) (node (node (lf 3959660571) (lf 1080969471201902616) (lf 3959660571) (lf 3959660571)) (node (lf 12685107357) (lf 1044916484390510612) (lf 12685107357) (lf 12685107357)) (node (lf 7986815079) (lf 108862791794726) (lf 7986815079) (lf 7986815079)) (lf 3375389))) (node (node (node (lf 1613957) (lf 3277145) (lf 1613957) (lf 1613957)) (node (lf 1008911880453062800) (lf 864786790262145070) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14027366541) (lf 1004411580500721714) (lf 14027366541) (lf 14027366541)) (node (lf 140753663492304) (lf 127557308317776) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 1206980094371930116) (lf 85766403686428) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 12617859212) (lf 117660629778496) (lf 12617859212) (lf 12617859212)) (node (lf 134154915823764) (lf 114356457824336) (lf 134154915823764) (lf 134154915823764)) (lf 1153056760913395896)) (node (node (lf 14161436819) (lf 105562780467216) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813337) (lf 74774039224328) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843297) (lf 115458116829196) (lf 1843297) (lf 1843297)) (lf 8657838145)) (node (node (lf 8043618171440365453450) (lf 9297915703657241051164) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 91265841201190) (lf 1581121) (lf 1581121)) (node (lf 62129454243881) (lf 114360618450986) (lf 62129454243881) (lf 62129454243881)) (lf 3424553))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100617059377319) (lf 117659421818926) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967751) (lf 1004421476776607804) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846315699) (lf 134155988795496) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 13087653934) (lf 5301723143) (lf 5301723143)) (node (lf 63225878454323) (lf 123159932829786) (lf 63225878454323) (lf 63225878454323)) (node (lf 118211661586583) (lf 127550597431391) (lf 118211661586583) (lf 118211661586583)) (lf 16846250203)) (node (node (lf 1237015) (lf 10469212184) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 1004411577950584844) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 8560136003903971360780) (lf 942183) (lf 942183)) (lf 3260675)) (node (node (lf 86322065875085) (lf 1080949679992504348) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 936842187357421610) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 11946262578) (lf 7315742795) (lf 7315742795)) (lf 3506487)))) (node (node (node (node (lf 286739) (lf 3227973) (lf 286739) (lf 286739)) (node (lf 1826977) (lf 8855446047466539712540) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 13556768842) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 127555966140476) (lf 7584211023) (lf 7584211023))) (node (node (lf 92368641532038) (lf 3457393) (lf 92368641532038) (lf 92368641532038)) (node (lf 12416524455) (lf 1135009369000722484) (lf 12416524455) (lf 12416524455)) (node (lf 15101206673) (lf 1004413780866187334) (lf 15101206673) (lf 15101206673)) (node (lf 7986667575) (lf 101162318266424) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035389081661512712200) (lf 14631329882) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 33538930286613) (lf 122610042732607) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961290) (lf 118756383326216) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1056891)) (node (node (lf 48929945329673) (lf 123151745187864) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738222026781) (lf 882786897200971796) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258181) (lf 828743701471100948) (lf 7047258181) (lf 7047258181)) (lf 3440913))) (node (node (node (lf 4630585349) (lf 3457359) (lf 4630585349) (lf 4630585349)) (node (lf 2214797329) (lf 8855301938875533361192) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 15571083368) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 70926084186217) (lf 13288439878) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 11745452171) (lf 7084387493895012302902) (lf 11745452171) (lf 11745452171)) (node (lf 14564352197) (lf 122609103241290) (lf 14564352197) (lf 14564352197)) (node (lf 17248985321) (lf 1098986069003436100) (lf 17248985321) (lf 17248985321))) (node (node (lf 5570207763) (lf 702640710196887568) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 882780300131205128) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846489067610) (lf 7674512144379207122956) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 2023647)) (node (node (lf 3959644171) (lf 14630469656) (lf 3959644171) (lf 3959644171)) (node (lf 16980123837) (lf 1004396186532397094) (lf 16980123837) (lf 16980123837)) (node (lf 6912794663) (lf 11140825126) (lf 6912794663) (lf 6912794663)) (lf 3522845))) (node (node (node (lf 2617319431) (lf 3178845) (lf 2617319431) (lf 2617319431)) (node (lf 1384581) (lf 1008901980485484590) (lf 1384581) (lf 1384581)) (node (lf 13960298636) (lf 860290895269298232) (lf 13960298636) (lf 13960298636)) (node (lf 7986896979) (lf 14093615186) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537279629) (lf 92362466721827) (lf 10537279629) (lf 10537279629)) (node (lf 11142328850567594852366) (lf 138551351017536) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 115455097012306) (lf 1761367) (lf 1761367)) (lf 2056315)) (node (node (lf 29138736029715) (lf 119856431841296) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737953542185) (lf 1004384090159480844) (lf 35737953542185) (lf 35737953542185)) (node (lf 106390194929471084095537184) (lf 9396125708) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 17249050817)) (node (node (lf 51129237069845) (lf 7895990175650529263644) (lf 51129237069845) (lf 51129237069845)) (node (lf 11806492703664705601568) (lf 122606687453222) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1621353597059760168) (lf 127554758180906) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3260715))) (node (node (node (lf 22541666164743) (lf 3228003) (lf 22541666164743) (lf 22541666164743)) (node (lf 127005875314855) (lf 138550143057966) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717199) (lf 909834883244310596) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329415221) (lf 9002839868166017318962) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745239183) (lf 100060054863924) (lf 11745239183) (lf 11745239183)) (node (lf 92487031301390908245950482) (lf 138553498501216) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061472918) (lf 76974940848136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2072701)) (node (node (lf 5838675991) (lf 92362466721816) (lf 5838675991) (lf 5838675991)) (node (lf 67623924949035) (lf 1004418175020449804) (lf 67623924949035) (lf 67623924949035)) (node (lf 942147) (lf 97866467393556) (lf 942147) (lf 942147)) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 7084387479601361141788) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 105014769844266) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 108863999754296) (lf 16040943819) (lf 16040943819)) (lf 3359035)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 1826971) (lf 95668786282536) (lf 1826971) (lf 1826971)) (node (lf 1035945575865442498) (lf 13959422032) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194347) (lf 114362363281476) (lf 16175194347) (lf 16175194347))) (node (node (lf 1812045835) (lf 3178869) (lf 1812045835) (lf 1812045835)) (node (lf 128105521160359) (lf 1135012667535654964) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728595) (lf 122608834805830) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 891816086486958140) (lf 2023607) (lf 2023607))) (node (node (lf 114909770817677) (lf 16107724912) (lf 114909770817677) (lf 114909770817677)) (node (lf 11363716799950966136882) (lf 666607518017028104) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 138003407855819) (lf 134149546344456) (lf 138003407855819) (lf 138003407855819)) (lf 1007727)) (node (node (lf 84626873552489231146975240) (lf 1008906378532012056) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570860061) (lf 909808494965243924) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443580645) (lf 9002857866071852417044) (lf 16443580645) (lf 16443580645)) (lf 3178773))) (node (node (node (lf 9463472261) (lf 3162451) (lf 9463472261) (lf 9463472261)) (node (lf 6509830161) (lf 123156577386536) (lf 6509830161) (lf 6509830161)) (node (lf 15772377291) (lf 1826924) (lf 15772377291) (lf 15772377291)) (node (lf 13577380161132323209296) (lf 118760812511306) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 15771984011) (lf 123157516910646) (lf 15771984011) (lf 15771984011)) (node (lf 14161584277) (lf 122609103372362) (lf 14161584277) (lf 14161584277)) (lf 16443580601)) (node (node (lf 10134659219) (lf 8264898028930557345808) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 1004413776705437704) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 93467883945996) (lf 794719) (lf 794719)) (lf 1827007)) (node (node (lf 10537361547) (lf 1008919572671741976) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 1004403883113906214) (lf 532543) (lf 532543)) (node (lf 15638257831) (lf 7305739406784581795878) (lf 15638257831) (lf 15638257831)) (lf 3473695))) (node (node (node (lf 10134560903) (lf 3293533) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 7084387489496965791790) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 1004417078461595704) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 14496268376) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246853) (lf 13087604776) (lf 10537246853) (lf 10537246853)) (node (lf 855780147877691534) (lf 119860592590926) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106488855) (lf 1099000918718709842) (lf 48934106488855) (lf 48934106488855)) (lf 8255332411)) (node (node (lf 10182728842672787832836) (lf 9298086833846011674640) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11511056563710617616408) (lf 9395757068) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1153045214564909264) (lf 7453313345080875483148) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 17248952545)) (node (node (lf 33537050976269) (lf 819740897712701468) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231151800) (lf 1004403883382341674) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257833) (lf 101167015591986) (lf 15638257833) (lf 15638257833)) (lf 3506479))) (node (node (node (lf 79790579942186610048679940) (lf 3178857) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 819750800968704134) (lf 837769590141796404) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8781650092566125265038) (lf 1004417079266902084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1675403390463279156) (lf 7453331383668640809016) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 11745222791) (lf 117653516083252) (lf 11745222791) (lf 11745222791)) (node (lf 133603213598867) (lf 9298122896727891165262) (lf 133603213598867) (lf 133603213598867)) (node (lf 189122443157590) (lf 81372987424776) (lf 189122443157590) (lf 189122443157590)) (lf 68727329366109)) (node (node (lf 14429642899) (lf 1134999473395925016) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 1044940126306500620) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 108861583835156) (lf 1990885) (lf 1990885)) (lf 3227913)) (node (node (lf 846763051944411276) (lf 8043645193033766928412) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1459221259480481796) (lf 12819251250) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15772246187) (lf 118759604551736) (lf 15772246187) (lf 15772246187)) (lf 3522875))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 90117) (lf 90117)) (node (lf 221199) (lf 117658213859356) (lf 221199) (lf 221199)) (node (lf 56630687948871) (lf 14966816828) (lf 56630687948871) (lf 56630687948871)) (node (lf 1639371844329750628) (lf 107764756545596) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9740061028098951421956) (lf 3195245) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1384489) (lf 1080963973643681844) (lf 1384489) (lf 1384489)) (node (lf 62127843434513) (lf 122608700588100) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549861) (lf 846777892263657528) (lf 16980549861) (lf 16980549861))) (node (node (lf 9346855575561) (lf 927848738104918074) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089973376620322962) (lf 8855446081551400173658) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1777879) (lf 97865662087176) (lf 1777879) (lf 1777879)) (lf 114852675792889672121417788)) (node (node (lf 13745439023113) (lf 1008901980485435416) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010609527555859234970) (lf 1004393986301149204) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 9932865556) (lf 1990891) (lf 1990891)) (lf 3195149))) (node (node (node (lf 1204363) (lf 3162443) (lf 1204363) (lf 1204363)) (node (lf 1826959) (lf 1008898681950601256) (lf 1826959) (lf 1826959)) (node (lf 1663051) (lf 14497079384) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 13154222148) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885902347) (lf 3252619) (lf 2885902347) (lf 2885902347)) (node (lf 128105521160329) (lf 16107044916) (lf 128105521160329) (lf 128105521160329)) (node (lf 12470512453668770955282) (lf 936859779543466058) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577650871) (lf 945859282015502396) (lf 16577650871) (lf 16577650871))) (node (node (lf 936836693155233932) (lf 1008926176385433690) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339772698647) (lf 12818907144) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126021967331868826) (lf 828737105475076104) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2105567)) (node (node (lf 84628054252200188107194376) (lf 12885426200) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11658900734477227950108) (lf 972858889748545556) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1876165) (lf 101166210285606) (lf 1876165) (lf 1876165)) (lf 3326229))) (node (node (node (lf 1155205) (lf 3490135) (lf 1155205) (lf 1155205)) (node (lf 12953329809) (lf 9298167911833444024360) (lf 12953329809) (lf 12953329809)) (node (lf 14027415749) (lf 1004403883919212594) (lf 14027415749) (lf 14027415749)) (node (lf 132507124957392) (lf 115462680232016) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1206973497100812292) (lf 548888) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1400973) (lf 131953878499386) (lf 1400973) (lf 1400973)) (node (lf 16443285653) (lf 114355585384528) (lf 16443285653) (lf 16443285653)) (lf 15638143161)) (node (node (lf 14161207443) (lf 1008885487811067920) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 74773166784520) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 108861046964236) (lf 1827035) (lf 1827035)) (lf 8658067521)) (node (node (lf 12550627467) (lf 92369446043676) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 1004417077253636134) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 107763548586026) (lf 15503777959) (lf 15503777959)) (lf 3227943))) (node (node (node (lf 11208417415) (lf 3440993) (lf 11208417415) (lf 11208417415)) (node (lf 88859811084653856798556166) (lf 8043645202929371578414) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858300615) (lf 1004411581171810364) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880275) (lf 884828) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154255887) (lf 864786790463569966) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 123159664394326) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 7248535644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16980598971)) (node (node (lf 10537312403) (lf 85765396856856) (lf 10537312403) (lf 10537312403)) (node (lf 12953526441) (lf 1004403881369075724) (lf 12953526441) (lf 12953526441)) (node (lf 876645) (lf 7453331359479384997900) (lf 876645) (lf 876645)) (lf 3195139)) (node (node (lf 85837127663781805736280084) (lf 963856087936040988) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 1004410480452206634) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 118759201898546) (lf 1925227) (lf 1925227)) (lf 3424565)))) (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 1319063) (lf 138548935098396) (lf 1319063) (lf 1319063)) (node (lf 12027736546106338197510) (lf 13289119814) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 115461338054716) (lf 1957999) (lf 1957999))) (node (node (lf 79174032212100) (lf 3342701) (lf 79174032212100) (lf 79174032212100)) (node (lf 57728185999369) (lf 963872580610506804) (lf 57728185999369) (lf 57728185999369)) (node (lf 16174948559) (lf 122608700719172) (lf 16174948559) (lf 16174948559)) (node (lf 7986896983) (lf 945857082992246840) (lf 7986896983) (lf 7986896983))) (node (node (lf 10035389073414974177288) (lf 13087801408) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 33538661834773) (lf 1564767) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398278219) (lf 111059801817096) (lf 51133398278219) (lf 51133398278219)) (lf 140754468946108)) (node (node (lf 18143619751945) (lf 102258474123288) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227823600260169882) (lf 14966489108) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 6789203541226405904404) (lf 1876069) (lf 1876069)) (lf 3326221))) (node (node (node (lf 1089541) (lf 3293515) (lf 1089541) (lf 1089541)) (node (lf 2214830097) (lf 105564391079976) (lf 2214830097) (lf 2214830097)) (node (lf 12175256455500754599946) (lf 15570108479) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8855513644349823500462) (lf 118760544075846) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 10994736881380117200906) (lf 1008926169741606964) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16309248211) (lf 972888576562495562) (lf 16309248211) (lf 16309248211)) (node (lf 16577798361) (lf 1044942872669552708) (lf 16577798361) (lf 16577798361))) (node (node (lf 1543675923) (lf 9663873040) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 1004403881100640264) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 972852293551194120) (lf 53332555816989) (lf 53332555816989)) (lf 2056415)) (node (node (lf 6107144219) (lf 1135012667535654936) (lf 6107144219) (lf 6107144219)) (node (lf 16980091067) (lf 81371108990996) (lf 16980091067) (lf 16980091067)) (node (lf 7047274567) (lf 114360350015526) (lf 7047274567) (lf 7047274567)) (lf 3391773))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 319523) (lf 11677368366) (lf 319523) (lf 319523)) (node (lf 13960298692) (lf 909824987639660594) (lf 13960298692) (lf 13960298692)) (node (lf 1990771) (lf 13959528528) (lf 1990771) (lf 1990771))) (node (node (lf 9731940491) (lf 13087506460) (lf 9731940491) (lf 9731940491)) (node (lf 1433647) (lf 119859653066816) (lf 1433647) (lf 1433647)) (node (lf 1098997070428668052) (lf 122609506025552) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 1108019664322756792)) (node (node (lf 7748434236364146507923) (lf 8265006115321614434320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 122604674187272) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555800657) (lf 118756651761676) (lf 53332555800657) (lf 53332555800657)) (lf 2105597)) (node (node (lf 1286173) (lf 783712100559470620) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568160) (lf 122606687322150) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1621357445551800420) (lf 115460130095146) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3539297) (lf 1122313) (lf 1122313)) (node (lf 96218610196615) (lf 119858445107246) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912858267791) (lf 1044940129527726140) (lf 114912858267791) (lf 114912858267791)) (node (lf 16309182643) (lf 16375513196) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 1080959575597105187) (lf 5301985295) (lf 5301985295)) (node (lf 32439284424723) (lf 131956025983066) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798002144061571270) (lf 134153237332076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16846250171)) (node (node (lf 1677910035) (lf 981870486713761816) (lf 1677910035) (lf 1677910035)) (node (lf 67624059232307) (lf 909804096918732812) (lf 67624059232307) (lf 67624059232307)) (node (lf 843843) (lf 936825694481678348) (lf 843843) (lf 843843)) (lf 3285391)) (node (node (lf 103914386186389) (lf 1134992876326256668) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 945860936517435434) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 134152364916786) (lf 7315742763) (lf 7315742763)) (lf 3522871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 9298167905236374257692) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 14966931530) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 12617351228) (lf 7584210991) (lf 7584210991))) (node (node (lf 92368641532036) (lf 3482023) (lf 92368641532036) (lf 92368641532036)) (node (lf 11342766217) (lf 12885426228) (lf 11342766217) (lf 11342766217)) (node (lf 16174948497) (lf 1004418178912763974) (lf 16174948497) (lf 16174948497)) (node (lf 2023667) (lf 1098979471933538360) (lf 2023667) (lf 2023667))) (node (node (lf 114908697059469) (lf 15033983072) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325524332597) (lf 860264503768612872) (lf 64325524332597) (lf 64325524332597)) (node (lf 104575551798932480008470554) (lf 9127559176) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 1056887)) (node (node (lf 48932092846101) (lf 131948911951896) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723839311931) (lf 1004410478975811604) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 9002839851673342902292) (lf 7852630117) (lf 7852630117)) (lf 3457297))) (node (node (node (lf 1409392645) (lf 3490127) (lf 1409392645) (lf 1409392645)) (node (lf 4362346521) (lf 113260972589096) (lf 4362346521) (lf 4362346521)) (node (lf 14698537163) (lf 884799) (lf 14698537163) (lf 14698537163)) (node (lf 62129722695761) (lf 134153707094086) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 15772016811) (lf 105565330604086) (lf 15772016811) (lf 15772016811)) (node (lf 16443449555) (lf 1044946171204460618) (lf 16443449555) (lf 16443449555)) (node (lf 17248985305) (lf 1044953868054364248) (lf 17248985305) (lf 17248985305))) (node (node (lf 3422773267) (lf 7084252365015470014480) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669491) (lf 1004410478170505224) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567305453124927516) (lf 7969660049559096819724) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 2023615)) (node (node (lf 6107127819) (lf 15033171992) (lf 6107127819) (lf 6107127819)) (node (lf 16980091037) (lf 12819152934) (lf 16980091037) (lf 16980091037)) (node (lf 16040927463) (lf 127554489745446) (lf 16040927463) (lf 16040927463)) (lf 3359007))) (node (node (node (lf 4764803079) (lf 3195229) (lf 4764803079) (lf 4764803079)) (node (lf 1876137) (lf 1135002771930906670) (lf 1876137) (lf 1876137)) (node (lf 13557596300) (lf 1004410481391730744) (lf 13557596300) (lf 13557596300)) (node (lf 7986896947) (lf 127557442535506) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537279629) (lf 92363473453096) (lf 10537279629) (lf 10537279629)) (node (lf 11142328850567594819598) (lf 9298140903429819285568) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 122609640112210) (lf 48934106587207) (lf 48934106587207)) (lf 8389615731)) (node (node (lf 29139004465171) (lf 123154966773776) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953542169) (lf 747674510333100044) (lf 35737953542169) (lf 35737953542169)) (node (lf 106390194929471084095471648) (lf 134149814779916) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 2105585)) (node (node (lf 51129237069837) (lf 8264925057125391384604) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806492703664705568800) (lf 1099000915765919782) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1621357445551800360) (lf 11409391658) (lf 1621357445551800360) (lf 1621357445551800360)) (lf 3309867))) (node (node (node (lf 13745036271621) (lf 3260771) (lf 13745036271621) (lf 13745036271621)) (node (lf 127004935774343) (lf 8265069182209072152622) (lf 127004935774343) (lf 127004935774343)) (node (lf 8781650092566125297862) (lf 1004413780731969604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1675407238955417700) (lf 846774592655032370) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 13892722831) (lf 426019) (lf 13892722831) (lf 13892722831)) (node (lf 92487031319405306755432466) (lf 138554572243056) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 6789032397843495747592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727732084845)) (node (node (lf 3691175955) (lf 864783491727163416) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665770) (lf 972854491702034444) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106994141370981130044981282) (lf 101165002326036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935)) (node (node (lf 720662262378037388) (lf 102265050841116) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 178127595151426) (lf 93465736896554) (lf 178127595151426) (lf 178127595151426)) (node (lf 16040943787) (lf 111063023042616) (lf 16040943787) (lf 16040943787)) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 1597573) (lf 1597573)) (node (lf 1237135) (lf 819747494782468136) (lf 1237135) (lf 1237135)) (node (lf 963883583311200390) (lf 14966980688) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194343) (lf 115461874925636) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 3195253) (lf 2885787659) (lf 2885787659)) (node (lf 128104447402121) (lf 13825065012) (lf 128104447402121) (lf 128104447402121)) (node (lf 50033618214931) (lf 108864469827654) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 7748569363040101335100) (lf 16577880279) (lf 16577880279))) (node (node (lf 114909770817673) (lf 16912449571) (lf 114909770817673) (lf 114909770817673)) (node (lf 11363716799950764785684) (lf 1004384089891045384) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 120410684874907) (lf 6789203534629336137736) (lf 120410684874907) (lf 120410684874907)) (lf 115457138689183988937637950)) (node (node (lf 84628054144109948558278664) (lf 864793387331960856) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35738221977629) (lf 1004413777510744084) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638241477) (lf 936830092528189460) (lf 15638241477) (lf 15638241477)) (lf 3195157))) (node (node (node (lf 10000343173) (lf 3227987) (lf 10000343173) (lf 10000343173)) (node (lf 6510092321) (lf 131952670539816) (lf 6510092321) (lf 6510092321)) (node (lf 14698504331) (lf 16375513151) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132188991568) (lf 13556744266) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 15944059559947) (lf 3539327) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816082649227) (lf 131953610063926) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443400341) (lf 1099000918181838922) (lf 16443400341) (lf 16443400341)) (lf 16443449529)) (node (node (lf 10403094675) (lf 95667175669776) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 1004417075240370184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 97865930522636) (lf 778331) (lf 778331)) (lf 9445859000902036996286)) (node (node (lf 12550643867) (lf 1008926169741606936) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 1004406082137194534) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 846767995585265702) (lf 16040911047) (lf 16040911047)) (lf 3490079))) (node (node (node (lf 11208302727) (lf 3342685) (lf 11208302727) (lf 11208302727)) (node (lf 30239724216359) (lf 102266258800686) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197556295) (lf 1004418177973239864) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 127557845188696) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155205) (lf 95661001654307) (lf 1155205) (lf 1155205)) (node (lf 1071961176664260774) (lf 123159127523406) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426781003847) (lf 118753631895640) (lf 65426781003847) (lf 65426781003847)) (lf 8255135803)) (node (node (lf 10182836931263069331474) (lf 9298167898639304491024) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11511025036863824265240) (lf 12818939916) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1013431976446263456) (lf 7748461250260765179916) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 17248952513)) (node (node (lf 51129237020685) (lf 837755296490618908) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231151776) (lf 860290894329774122) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175145189) (lf 103366038880306) (lf 16175145189) (lf 16175145189)) (lf 3522863))) (node (node (node (lf 9739988966106397196292) (lf 3211625) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035927981531660455) (lf 864791188308672564) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8781650092016033906830) (lf 945863680263340100) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101522781798452) (lf 7674692312553558081592) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892706439) (lf 138546787147828) (lf 13892706439) (lf 13892706439)) (node (lf 102266796662930) (lf 8265123242996786741326) (lf 102266796662930) (lf 102266796662930)) (node (lf 1549291054346977304) (lf 6936642379230459625480) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 68727329366077)) (node (node (lf 12282159239) (lf 95661001654296) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648923) (lf 1044912086343999500) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 111060607123476) (lf 1876163) (lf 1876163)) (lf 3260681)) (node (node (lf 846764701413179532) (lf 8265006121918684200988) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1459221259480481796) (lf 14966734898) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1126030764498567338) (lf 12348784696) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3326269))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 155653) (lf 155653)) (node (lf 188431) (lf 119857237147676) (lf 188431) (lf 188431)) (node (lf 47834057990151) (lf 13154902084) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639378441600868458) (lf 108864268189756) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 92918464454791) (lf 3244397) (lf 92918464454791) (lf 92918464454791)) (node (lf 31338833174537) (lf 1135007169977434164) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192721) (lf 1044942878508122180) (lf 62128917192721) (lf 62128917192721)) (node (lf 2072821) (lf 9002857885863061717048) (lf 2072821) (lf 2072821))) (node (node (lf 44531361898509) (lf 1008913531397734458) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538930286643) (lf 9298239996915272777818) (lf 33538930286643) (lf 33538930286643)) (node (lf 15101272279) (lf 101164197019656) (lf 15101272279) (lf 15101272279)) (lf 140754468946164)) (node (node (lf 48929945346069) (lf 1080959575597105176) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150620029098) (lf 1004396185324437524) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925315) (lf 127553281785876) (lf 1925315) (lf 1925315)) (lf 3244301))) (node (node (node (lf 1597579) (lf 3195211) (lf 1597579) (lf 1597579)) (node (lf 8191210140627507527822) (lf 1134999473396023336) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081278475) (lf 1564764) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911055) (lf 134153572876356) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033385995) (lf 3449251) (lf 5033385995) (lf 5033385995)) (node (lf 1044936279962468488) (lf 16912449588) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14698602707) (lf 1004417079669555274) (lf 14698602707) (lf 14698602707)) (node (lf 16577896681) (lf 972880879779774524) (lf 16577896681) (lf 16577896681))) (node (node (lf 936836693155233928) (lf 702640708586242064) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 65424767508519) (lf 9127583752) (lf 65424767508519) (lf 65424767508519)) (node (lf 1126021967331803290) (lf 7969840191345168711688) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2105535)) (node (node (lf 1269787) (lf 981890277923356696) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 81370236551188) (lf 12953559227) (lf 12953559227)) (node (lf 1892455) (lf 103365233573926) (lf 1892455) (lf 1892455)) (lf 3424537))) (node (node (node (lf 1220741) (lf 3539287) (lf 1220741) (lf 1220741)) (node (lf 15100813457) (lf 819750793317351470) (lf 15100813457) (lf 15100813457)) (node (lf 14027415693) (lf 882810542271004722) (lf 14027415693) (lf 14027415693)) (node (lf 140753663541456) (lf 118761215164496) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1206980094371930122) (lf 1597464) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12684976269) (lf 138550948364346) (lf 12684976269) (lf 12684976269)) (node (lf 134154915823812) (lf 122609505894480) (lf 134154915823812) (lf 134154915823812)) (lf 1153056760913527000)) (node (node (lf 12013756563) (lf 1134986279256490000) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558581) (lf 122604674056200) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827031) (lf 111060070252556) (lf 1827031) (lf 1827031)) (lf 8657969249)) (node (node (lf 14698111115) (lf 8043537106642709839900) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 1004418176765280294) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 108863060230186) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309863))) (node (node (node (lf 13355901063) (lf 3473761) (lf 13355901063) (lf 13355901063)) (node (lf 88859811120682653817520134) (lf 9298023799943902789678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967755) (lf 909830485197799484) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577880243) (lf 16375513180) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 11677319203) (lf 5301739535) (lf 5301739535)) (node (lf 32439284441139) (lf 131955757547606) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748167) (lf 14966161500) (lf 119311441748167) (lf 119311441748167)) (lf 16846315739)) (node (node (lf 10537312389) (lf 819740897712504856) (lf 10537312389) (lf 10537312389)) (node (lf 105565532897448) (lf 882782499154460684) (lf 105565532897448) (lf 105565532897448)) (node (lf 942181) (lf 7674692288364302270476) (lf 942181) (lf 942181)) (lf 3219847)) (node (node (lf 85837127663781805736280076) (lf 981870486713958428) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 1004411579963850794) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 11946131506) (lf 7449976939) (lf 7449976939)) (lf 3506485)))) (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 1319055) (lf 8043708243428550230044) (lf 1319055) (lf 1319055)) (node (lf 12027736550504384708614) (lf 14966898758) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211051) (lf 118759872987196) (lf 7584211051) (lf 7584211051))) (node (node (lf 756683911430455428) (lf 3285391) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1333096278779019272) (lf 981886979388424244) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 14027448465) (lf 1098986074036666436) (lf 14027448465) (lf 14027448465)) (node (lf 7986896951) (lf 945857084065988664) (lf 7986896951) (lf 7986896951))) (node (node (lf 10035389081661512728588) (lf 13826023502) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325524299827) (lf 122608834625599) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398212635) (lf 114358336749576) (lf 51133398212635) (lf 51133398212635)) (lf 139105000128700)) (node (node (lf 31338296188949) (lf 105557411659800) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548349) (lf 1004400583371014164) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 6936777493816350752788) (lf 7315726437) (lf 7315726437)) (lf 3375377))) (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 4362346525) (lf 7600923341861002149928) (lf 4362346525) (lf 4362346525)) (node (lf 12175328513094792527882) (lf 15570821224) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 13288308806) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 3391869) (lf 11476787339) (lf 11476787339)) (node (lf 90068884532267569981440010) (lf 1135026961187029044) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569875) (lf 1004421477716131914) (lf 14698569875) (lf 14698569875)) (node (lf 16577798329) (lf 1044942872938086468) (lf 16577798329) (lf 16577798329))) (node (node (lf 1812111379) (lf 1008885487810838544) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 860290892048072712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 81373255860236) (lf 68725718605853) (lf 68725718605853)) (lf 2056383)) (node (node (lf 3959644179) (lf 13825064984) (lf 3959644179) (lf 3959644179)) (node (lf 139100906021021) (lf 122605479493652) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 115459861659686) (lf 7047274535) (lf 7047274535)) (lf 3473693))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 352291) (lf 963865983540690990) (lf 352291) (lf 352291)) (node (lf 114362766885004) (lf 1004418177570586674) (lf 114362766885004) (lf 114362766885004)) (node (lf 7852679251) (lf 134154378182736) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246859) (lf 981891931620196380) (lf 10537246859) (lf 10537246859)) (node (lf 61026049810471) (lf 123158187999296) (lf 61026049810471) (lf 61026049810471)) (node (lf 134154513055892) (lf 1099000918584492112) (lf 134154513055892) (lf 134154513055892)) (lf 1153056760108089528)) (node (node (lf 1220629) (lf 113259361976336) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 1099000913752653832) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555800609) (lf 9395994636) (lf 53332555800609) (lf 53332555800609)) (lf 17249050865)) (node (node (lf 15944730714125) (lf 7084333436405832597532) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705601592) (lf 1044957720237375526) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282160193960349040680) (lf 118758665027626) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3195179))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 13745036271623) (lf 13745036271623)) (node (lf 127005338443943) (lf 123156980039726) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405666967695) (lf 103361341546556) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224480056519836713138) (lf 6936804531906789441586) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 1080959575597277230) (lf 9731956875) (lf 9731956875)) (node (lf 63225878470707) (lf 138553095848026) (lf 63225878470707) (lf 63225878470707)) (node (lf 8191327264458147414166) (lf 134155384815724) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16846119099)) (node (node (lf 1677910023) (lf 1008892084880637976) (lf 1677910023) (lf 1677910023)) (node (lf 33539064422427) (lf 936825694683004940) (lf 33539064422427) (lf 33539064422427)) (node (lf 843811) (lf 91269397528596) (lf 843811) (lf 843811)) (lf 3293443)) (node (node (lf 88521223348365) (lf 7084369465202851627036) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 1004418177033715754) (lf 1663171) (lf 1663171)) (node (lf 8255266859) (lf 103366441533496) (lf 8255266859) (lf 8255266859)) (lf 3178809)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 1269903) (lf 9298239962830412316700) (lf 1269903) (lf 1269903)) (node (lf 127007486173319) (lf 13959299135) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449927727) (lf 134153036005436) (lf 7449927727) (lf 7449927727))) (node (node (lf 1138699) (lf 3506545) (lf 1138699) (lf 1138699)) (node (lf 15637749927) (lf 981890277923356724) (lf 15637749927) (lf 15637749927)) (node (lf 132506252353681) (lf 1004421477447696454) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023655) (lf 1044936275868319800) (lf 2023655) (lf 2023655))) (node (node (lf 114908697059465) (lf 16107044899) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864341) (lf 630578720997998600) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961242) (lf 127552476479496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056879)) (node (node (lf 31338296188937) (lf 138546787024920) (lf 31338296188937) (lf 31338296188937)) (node (lf 33539064504349) (lf 891794096455729172) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693637) (lf 7674692292762348781588) (lf 7315693637) (lf 7315693637)) (lf 3490065))) (node (node (node (lf 4630618117) (lf 3539279) (lf 4630618117) (lf 4630618117)) (node (lf 6509830169) (lf 117659019165736) (lf 6509830169) (lf 6509830169)) (node (lf 15772278987) (lf 1564780) (lf 15772278987) (lf 15772278987)) (node (lf 13577312605488510992464) (lf 114362765934666) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13624500363) (lf 3441023) (lf 13624500363) (lf 13624500363)) (node (lf 12550758539) (lf 113261912113206) (lf 12550758539) (lf 12550758539)) (node (lf 14564352149) (lf 111063493083210) (lf 14564352149) (lf 14564352149)) (node (lf 17248985273) (lf 1099005860212736104) (lf 17248985273) (lf 17248985273))) (node (node (lf 5570256915) (lf 85771570872336) (lf 5570256915) (lf 5570256915)) (node (lf 101717107859607) (lf 1004411577682149384) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567320846489067548) (lf 666609716838957068) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 1958111)) (node (node (lf 6107389979) (lf 16107044888) (lf 6107389979) (lf 6107389979)) (node (lf 1135012671898730652) (lf 14966636582) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577798375) (lf 11140956198) (lf 16577798375) (lf 16577798375)) (lf 3408159))) (node (node (node (lf 4765048839) (lf 3244381) (lf 4765048839) (lf 4765048839)) (node (lf 1876101) (lf 7084369475098456277038) (lf 1876101) (lf 1876101)) (node (lf 13960249484) (lf 1004411580903374904) (lf 13960249484) (lf 13960249484)) (node (lf 8255332435) (lf 14093746258) (lf 8255332435) (lf 8255332435))) (node (node (lf 1187981) (lf 11274616867) (lf 1187981) (lf 1187981)) (node (lf 96218744414351) (lf 9298239982621621616704) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587159) (lf 115455969452114) (lf 48934106587159) (lf 48934106587159)) (lf 8389615707)) (node (node (lf 15944596496389) (lf 131951059927056) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339638497305) (lf 1004393985764278284) (lf 31339638497305) (lf 31339638497305)) (node (lf 106390194929471083827036192) (lf 6936777489418304241676) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 2105569)) (node (node (lf 18143888187405) (lf 8855220867485170778140) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171361) (lf 12819185706) (lf 106115557171361) (lf 106115557171361)) (node (lf 1621357445551783976) (lf 134151828045866) (lf 1621357445551783976) (lf 1621357445551783976)) (lf 3326251))) (node (node (node (lf 22541129293829) (lf 3309923) (lf 22541129293829) (lf 22541129293829)) (node (lf 100617059360903) (lf 8855446057362144362542) (lf 100617059360903) (lf 100617059360903)) (node (lf 8191291231262545068174) (lf 936856487451033668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936101522781798452) (lf 9002857882564526833714) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 11745222795) (lf 548916) (lf 11745222795) (lf 11745222795)) (node (lf 102816619585683) (lf 8265105228598277226574) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777753) (lf 7969624018563054534664) (lf 1777753) (lf 1777753)) (lf 68727732019293)) (node (node (lf 5838921751) (lf 11274616856) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 1004421473555382284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 103364025614356) (lf 1892581) (lf 1892581)) (lf 3178761)) (node (node (lf 846764701413228692) (lf 9297996768450533867548) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 178125514752004) (lf 1099000916034355242) (lf 178125514752004) (lf 178125514752004)) (node (lf 16846250187) (lf 114361557975096) (lf 16846250187) (lf 16846250187)) (lf 3440955)))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 1138823) (lf 1138823)) (node (lf 1564823) (lf 837761893560385576) (lf 1564823) (lf 1564823)) (node (lf 1035941177349128326) (lf 14094426194) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194319) (lf 118760409858116) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 3228021) (lf 5033271307) (lf 5033271307)) (node (lf 12416524425) (lf 14362001460) (lf 12416524425) (lf 12416524425)) (node (lf 12470512453668972421186) (lf 108858899685446) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880247) (lf 936852082760745020) (lf 16577880247) (lf 16577880247))) (node (node (lf 720655664502898824) (lf 16912449603) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11363716799950966136852) (lf 1004393985495842824) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 138003407855771) (lf 7969795155348894924808) (lf 138003407855771) (lf 138003407855771)) (lf 2105595)) (node (node (lf 84628054252200188107210772) (lf 12482723864) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723839311925) (lf 936830092729516052) (lf 68723839311925) (lf 68723839311925)) (node (lf 1908965) (lf 972858890620960788) (lf 1908965) (lf 1908965)) (lf 3227925))) (node (node (node (lf 1122437) (lf 3277139) (lf 1122437) (lf 1122437)) (node (lf 10805813393) (lf 138549740404776) (lf 10805813393) (lf 10805813393)) (node (lf 15772246155) (lf 16376127604) (lf 15772246155) (lf 15772246155)) (node (lf 132507192074449) (lf 127556905664586) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15944059559941) (lf 1597475) (lf 15944059559941) (lf 15944059559941)) (node (lf 129204361715851) (lf 138550679928886) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443449541) (lf 945870277333106768) (lf 16443449541) (lf 16443449541)) (lf 17248887001)) (node (node (lf 12013707411) (lf 8855220860888101011472) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1004418174752014344) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 101164465455116) (lf 778327) (lf 778327)) (lf 2105473)) (node (node (lf 14698127515) (lf 1135026961187029016) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 1004410480183771174) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 97867943788586) (lf 16040911015) (lf 16040911015)) (lf 3522847))) (node (node (node (lf 13355786375) (lf 3318163) (lf 13355786375) (lf 13355786375)) (node (lf 56628003282983) (lf 8264979110216524578862) (lf 56628003282983) (lf 56628003282983)) (node (lf 43435743043599) (lf 1004421476508172344) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846332147) (lf 14496399448) (lf 16846332147) (lf 16846332147))) (node (node (lf 1286285) (lf 95662008336430) (lf 1286285) (lf 1286285)) (node (lf 1071961176664260750) (lf 131955220676686) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 47834326425623) (lf 122610042765400) (lf 47834326425623) (lf 47834326425623)) (lf 16980599027)) (node (node (lf 10182836929063844724740) (lf 9298239956233342550032) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115288719529) (lf 9396019212) (lf 106115288719529) (lf 106115288719529)) (node (lf 1153045214564909216) (lf 7969822179145682452492) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 17248821441)) (node (node (lf 51131384569877) (lf 864776894657495068) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231119008) (lf 1004406082405629994) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241449) (lf 107764085456946) (lf 15638241449) (lf 15638241449)) (lf 3162419))) (node (node (node (lf 9740061023700435124228) (lf 3260777) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1035923583082487942) (lf 12214255668) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1712209) (lf 1004418178778546244) (lf 1712209) (lf 1712209)) (node (lf 1675407238955302964) (lf 7969840217733447778360) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 13892968591) (lf 12214362166) (lf 13892968591) (lf 13892968591)) (node (lf 133053390700723) (lf 9298167932724164952142) (lf 133053390700723) (lf 133053390700723)) (node (lf 189121973370904) (lf 666607518889443336) (lf 189121973370904) (lf 189121973370904)) (lf 68727329235005)) (node (node (lf 14429642887) (lf 837765192095219736) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393267) (lf 105012756578316) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925351) (lf 114359142055956) (lf 1925351) (lf 1925351)) (lf 3293449)) (node (node (lf 270359) (lf 8855301932278463594524) (lf 270359) (lf 270359)) (node (lf 1876165) (lf 12819300408) (lf 1876165) (lf 1876165)) (node (lf 68727060930667) (lf 127555697705016) (lf 68727060930667) (lf 68727060930667)) (lf 3350935))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 286725) (lf 286725)) (node (lf 86441664369572614215221262) (lf 123155772080156) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504854511682) (lf 13154115652) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441399517284) (lf 111063291478076) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 92918464454789) (lf 3260781) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999399) (lf 12482723892) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513271053890756686) (lf 107764958199876) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007269) (lf 7748542339243313807416) (lf 2007269) (lf 2007269))) (node (node (lf 18143082815497) (lf 12885426211) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339638579221) (lf 9298240000213807661152) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843417) (lf 103363220307976) (lf 1843417) (lf 1843417)) (lf 1153060609606975676)) (node (node (lf 31337759301641) (lf 1135002771930857496) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150620029082) (lf 12819005460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 9932996628) (lf 1990851) (lf 1990851)) (lf 3260685))) (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (node (lf 1318945) (lf 100066832859176) (lf 1318945) (lf 1318945)) (node (lf 58829174300683) (lf 778332) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040911023) (lf 111063962566726) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033517067) (lf 3187075) (lf 5033517067) (lf 5033517067)) (node (lf 1400875) (lf 1135020364117164084) (lf 1400875) (lf 1400875)) (node (lf 16309215443) (lf 945866978798223434) (lf 16309215443) (lf 16309215443)) (node (lf 16577896665) (lf 1044938474623041596) (lf 16577896665) (lf 16577896665))) (node (node (lf 936836693155217544) (lf 79168327057424) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 65424767508503) (lf 14966390792) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956382669815962) (lf 891787499184635912) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056439)) (node (node (lf 1946378259) (lf 1008911876090232856) (lf 1946378259) (lf 1946378259)) (node (lf 139101174472891) (lf 122605479362580) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449944167) (lf 107763280150566) (lf 7449944167) (lf 7449944167)) (lf 3490073))) (node (node (node (lf 13221666949) (lf 3211609) (lf 13221666949) (lf 13221666949)) (node (lf 15101075617) (lf 837765192095268910) (lf 15101075617) (lf 15101075617)) (node (lf 13624713357) (lf 1004410480989077554) (lf 13624713357) (lf 13624713357)) (node (lf 1153054011731804368) (lf 13959397456) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1206980094170578948) (lf 85765396914204) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1548429) (lf 113262583201856) (lf 1548429) (lf 1548429)) (node (lf 118761350267028) (lf 114362027966544) (lf 118761350267028) (lf 118761350267028)) (lf 1153056760913526968)) (node (node (lf 14161240211) (lf 100065222246416) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813353) (lf 105012488142856) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827023) (lf 114358605185036) (lf 1827023) (lf 1827023)) (lf 8657969217)) (node (node (lf 14698373275) (lf 8264898035527627112476) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 1004421475300212774) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 111062083518506) (lf 1908841) (lf 1908841)) (lf 3326247))) (node (node (node (lf 13356032135) (lf 3490145) (lf 13356032135) (lf 13356032135)) (node (lf 88859811120685952352403462) (lf 113261375242286) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912858300559) (lf 936852082962071612) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315731) (lf 15570141288) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723147) (lf 11677491246) (lf 5301723147) (lf 5301723147)) (node (lf 32439150206995) (lf 138552827412566) (lf 32439150206995) (lf 32439150206995)) (node (lf 119311441649815) (lf 127556167499880) (lf 119311441649815) (lf 119311441649815)) (lf 16846315707)) (node (node (lf 85771907383428) (lf 864776894657298456) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 891789698409218060) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 7748479264659274694668) (lf 876647) (lf 876647)) (lf 3227907)) (node (node (lf 85837127663781805736230924) (lf 1008892084880834588) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 909820589593149482) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 127555295051826) (lf 8255283307) (lf 8255283307)) (lf 3424567)))) (node (node (node (node (lf 155659) (lf 3195205) (lf 155659) (lf 155659)) (node (lf 1564833) (lf 8855419025868775440412) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 13557555274) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211047) (lf 12617220156) (lf 7584211047) (lf 7584211047))) (node (node (lf 92368171745412) (lf 3375473) (lf 92368171745412) (lf 92368171745412)) (node (lf 1333122668064743462) (lf 1008908577555300404) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 16175079633) (lf 1099000917779185732) (lf 16175079633) (lf 16175079633)) (node (lf 7986798647) (lf 972878680756518968) (lf 7986798647) (lf 7986798647))) (node (node (lf 10035389081661512728584) (lf 14362894422) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64324987412501) (lf 122609640030271) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626072694811) (lf 115457848393736) (lf 67626072694811) (lf 67626072694811)) (lf 140754468896956)) (node (node (lf 31337759285257) (lf 426008) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026805) (lf 1004403881905946644) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852597349) (lf 6936804515414115024916) (lf 7852597349) (lf 7852597349)) (lf 3408145))) (node (node (node (lf 1409359877) (lf 3359055) (lf 1409359877) (lf 1409359877)) (node (lf 6509830173) (lf 8265006128515753967656) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519691862294538) (lf 15570108511) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129856946281) (lf 127556637229126) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624270987) (lf 3416479) (lf 13624270987) (lf 13624270987)) (node (lf 12550791339) (lf 1080987063388209204) (lf 12550791339) (lf 12550791339)) (node (lf 8929206034056095482002) (lf 111057050501194) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577667257) (lf 9003056050843736145988) (lf 16577667257) (lf 16577667257))) (node (node (lf 3422724115) (lf 6420169578360718196752) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730988573316399126) (lf 1004406080123928584) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057693) (lf 6789068428839538032652) (lf 68725987057693) (lf 68725987057693)) (lf 2023663)) (node (node (lf 6107127827) (lf 14362001432) (lf 6107127827) (lf 6107127827)) (node (lf 12953559197) (lf 1099000914557960212) (lf 12953559197) (lf 12953559197)) (node (lf 7986798631) (lf 118758396592166) (lf 7986798631) (lf 7986798631)) (lf 3490077))) (node (node (node (lf 1543577607) (lf 3490139) (lf 1543577607) (lf 1543577607)) (node (lf 417827) (lf 981880382318608430) (lf 417827) (lf 417827)) (node (lf 114362766885004) (lf 1099000916571226162) (lf 114362766885004) (lf 114362766885004)) (node (lf 7852679219) (lf 118761349382226) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940485) (lf 1008913529384468508) (lf 9731940485) (lf 9731940485)) (node (lf 11142328850567594852390) (lf 131954281152576) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134154915709076) (lf 1004421478253002834) (lf 134154915709076) (lf 134154915709076)) (lf 1153055660596461752)) (node (node (lf 15944596496403) (lf 117657408552976) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772715033) (lf 666609717040283660) (lf 31339772715033) (lf 31339772715033)) (node (lf 106389051217826615441096736) (lf 127552744914956) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 17249050849)) (node (node (lf 33537051025429) (lf 95667980976156) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788228421268288241696) (lf 91266713640998) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040680) (lf 11409260586) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3244331))) (node (node (node (lf 22541129293831) (lf 3195235) (lf 22541129293831) (lf 22541129293831)) (node (lf 100616656707719) (lf 131953073193006) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532717255) (lf 1004411581708681284) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 828760195219259442) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 100059182432291) (lf 9731956871) (lf 9731956871)) (node (lf 63225878437907) (lf 131956428636256) (lf 63225878437907) (lf 63225878437907)) (node (lf 9076798002144061571222) (lf 5460866824533992112136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9298289549712696230074)) (node (node (lf 3691192343) (lf 1134992876326060056) (lf 3691192343) (lf 3691192343)) (node (lf 67624059232299) (lf 945832893937762316) (lf 67624059232299) (lf 67624059232299)) (node (lf 942187) (lf 93468420816916) (lf 942187) (lf 942187)) (lf 3318163)) (node (node (lf 103914654638229) (lf 100066027552796) (lf 103914654638229) (lf 103914654638229)) (node (lf 1728707) (lf 122606955757610) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 107764488110136) (lf 7181262891) (lf 7181262891)) (lf 3326265)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 1564827) (lf 783718697629237288) (lf 1564827) (lf 1564827)) (node (lf 127008023044231) (lf 13960208464) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449731119) (lf 108864805060676) (lf 7449731119) (lf 7449731119))) (node (node (lf 1006739467) (lf 3539313) (lf 1006739467) (lf 1006739467)) (node (lf 101716168335497) (lf 1008911876090232884) (lf 101716168335497) (lf 101716168335497)) (node (lf 1080987069898670224) (lf 108858027245638) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023639) (lf 1098979471933669432) (lf 2023639) (lf 2023639))) (node (node (lf 114908697043081) (lf 16107044931) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325524299797) (lf 1004379691844468744) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357895706) (lf 9127690248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007735)) (node (node (lf 48932092846089) (lf 12214255640) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570860085) (lf 1004411578487455764) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 7969840197942238478356) (lf 7852564549) (lf 7852564549)) (lf 3522833))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 4362346513) (lf 119858042454056) (lf 4362346513) (lf 4362346513)) (node (lf 13893197963) (lf 884831) (lf 13893197963) (lf 13893197963)) (node (lf 13577380161132323242064) (lf 115462277578826) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15772115115) (lf 117659958689846) (lf 15772115115) (lf 15772115115)) (node (lf 16443400389) (lf 111057922941002) (lf 16443400389) (lf 16443400389)) (lf 16443580633)) (node (node (lf 5570453523) (lf 92368640737296) (lf 5570453523) (lf 5570453523)) (node (lf 100617327796375) (lf 909801897895477256) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 91268860657676) (lf 1826911) (lf 1826911)) (lf 1958079)) (node (node (lf 10537361555) (lf 16912449560) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 1004400584578973734) (lf 1564735) (lf 1564735)) (node (lf 15638257863) (lf 134151559610406) (lf 15638257863) (lf 15638257863)) (lf 3440927))) (node (node (node (lf 9597689991) (lf 3277149) (lf 9597689991) (lf 9597689991)) (node (lf 15302197380) (lf 8264961095818015064110) (lf 15302197380) (lf 15302197380)) (node (lf 1695823) (lf 1004413779926663224) (lf 1695823) (lf 1695823)) (node (lf 8255332403) (lf 134154512400466) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537246853) (lf 11274838056) (lf 10537246853) (lf 10537246853)) (node (lf 131403384971431) (lf 117661569302606) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254343) (lf 122609640243282) (lf 65426915254343) (lf 65426915254343)) (lf 8389615675)) (node (node (lf 29139004497941) (lf 138548129792016) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953443865) (lf 860280996711710732) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709622460577) (lf 6936804511016068513804) (lf 123709622460577) (lf 123709622460577)) (lf 2105537)) (node (node (lf 51129505521685) (lf 9297942725255005323292) (lf 51129505521685) (lf 51129505521685)) (node (lf 869299194305118368) (lf 14966669354) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16175145191) (lf 7453313361573549899818) (lf 16175145191) (lf 16175145191)) (lf 3359023))) (node (node (node (lf 22541666230281) (lf 3342691) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005875364007) (lf 9298167915131978907694) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125297806) (lf 936856481008582724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1675407238955417652) (lf 7231970454783723536440) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 13892706443) (lf 1597492) (lf 13892706443) (lf 13892706443)) (node (lf 133603213631667) (lf 8855401038958056620110) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332287348761) (lf 630578720796672008) (lf 53332287348761) (lf 53332287348761)) (lf 70926889492573)) (node (node (lf 12282159251) (lf 963862685005709336) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 76972190040076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925349) (lf 107762072190996) (lf 1925349) (lf 1925349)) (lf 3211529)) (node (node (lf 846764701413228684) (lf 105563585773596) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1459221259480481796) (lf 11945893938) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846250155) (lf 115461069619256) (lf 16846250155) (lf 16846250155)) (lf 3506491)))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 1204359) (lf 1204359)) (node (lf 1826967) (lf 864783491727261736) (lf 1826967) (lf 1826967)) (node (lf 1035945575395639430) (lf 14966997074) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194287) (lf 13154091076) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885804043) (lf 3277173) (lf 2885804043) (lf 2885804043)) (node (lf 15637881001) (lf 14630469684) (lf 15637881001) (lf 15637881001)) (node (lf 12470404365078690807826) (lf 122608834936902) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781975) (lf 936852083834486844) (lf 16577781975) (lf 16577781975))) (node (node (lf 7674566190327676371080) (lf 16913031292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1499191) (lf 1004396184519131144) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868874) (lf 6936804508817045258248) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2105591)) (node (node (lf 84628054252196339615170568) (lf 1008908577555300376) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311901) (lf 1004417076045676564) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 93469628776486) (lf 16443547845) (lf 16443547845)) (lf 3277077))) (node (node (node (lf 13221568645) (lf 3293523) (lf 13221568645) (lf 13221568645)) (node (lf 12953329821) (lf 8265123222106065813544) (lf 12953329821) (lf 12953329821)) (node (lf 129207314800843) (lf 16375513183) (lf 129207314800843) (lf 129207314800843)) (node (lf 1153054011731804368) (lf 13556875338) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9887580933094851559428) (lf 13087408144) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1053944579064422538) (lf 105565599039546) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14564237461) (lf 1004418179583852624) (lf 14564237461) (lf 14564237461)) (lf 17248886969)) (node (node (lf 14161191059) (lf 819734300642934800) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 1004421473286946824) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 103363488743436) (lf 778319) (lf 778319)) (lf 8658067569)) (node (node (lf 12550627475) (lf 1135030259721961496) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 1004411579695415334) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 101166478721066) (lf 16577781959) (lf 16577781959)) (lf 3162407))) (node (node (node (lf 11208351879) (lf 3375457) (lf 11208351879) (lf 11208351879)) (node (lf 56628540203047) (lf 105564793733166) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644900102929465358) (lf 122607895412792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 134154915053656) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 878304193596047406) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 138552290541646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103366625961301253300994070) (lf 118754504335448) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16980599019)) (node (node (lf 10182836931262867980292) (lf 756690501989793816) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 14966423564) (lf 12953526455) (lf 12953526455)) (node (lf 1153045214564843680) (lf 828739303424589836) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3162371)) (node (node (lf 51131384569869) (lf 10469408796) (lf 51131384569869) (lf 51131384569869)) (node (lf 1597507) (lf 882810541734133802) (lf 1597507) (lf 1597507)) (node (lf 16175145129) (lf 114361155321906) (lf 16175145129) (lf 16175145129)) (lf 3277107))) (node (node (node (lf 9740061028098481635332) (lf 3309929) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1035927981128999046) (lf 927841584031383604) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 62128917192783) (lf 1004421477313478724) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549875) (lf 846777891189915704) (lf 16980549875) (lf 16980549875))) (node (node (lf 7600842263877932630150) (lf 13087719478) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 133053122240658) (lf 9298239990318203011150) (lf 133053122240658) (lf 133053122240658)) (node (lf 189122443157528) (lf 91268592222216) (lf 189122443157528) (lf 189122443157528)) (lf 68726792364093)) (node (node (lf 14429905047) (lf 864786790262095896) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 76973062479884) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 115458653700116) (lf 1990887) (lf 1990887)) (lf 3326217)) (node (node (lf 270351) (lf 9298023790048298139676) (lf 270351) (lf 270351)) (node (lf 1613957) (lf 14966784056) (lf 1613957) (lf 1613957)) (node (lf 68727060930661) (lf 12348915768) (lf 68727060930661) (lf 68727060930661)) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p30585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf5e1e083d69d9b187476645278a86149a291c5430a4514862a185208a4b150c292455b8a82156a2acc5410ab1157e2a0855e88430fac2104ffb8b423dfa78cc5451e313c961e28f249ff3226433c4ff7833a3fd643187a5914a1e923dac7b5040d3fce01b8f2e9fe3057c7f7c7cf1e5d1f2645287c8908721a442147e7914a1f9a7f6c61f0c813fae03b8d049fd309e413d80150aea095a7f3c6791e5e3f9640a88a09fc704bc1fc4fe18f4222827efc5c10b721b1a210c0670b8610827eec0f901ea00a27edc581004209f27ecc5390e9215427ebcd831c1e07646a6434b9fae0d2c4ba834d144d0d2e1ab834a9faf268c559834f14553f560d481e28f6308bc43581e310161ec27e6c23b1f99155629c85549fa7186c30c85889fa31c7c393870487f30f8401b815d0f9e0fe27e7c74d0e0d3f3629c87490aa23d641e84fcb87da17e42c4438787860e1a044c03d00b6022243bc5eb013615cc15488770fab1ff43ea4fc9803600840444fc780b609fa7e2c5c10b7a1cea7e1c2af07090bc612782f09f831b8c1c34f518e9a3d421a5c9970696268a7dfc5ab00a6174403f8fbd90fe1df642e877c9f770fac2db841c9e0316e413d47d79e021f5a2d7c0e305a50ca62d78653065215cc132877310ed0e261e183889f7306ec0fb42df878e0b7a7dbc3c1047e0f5a7dacfa51f553ece2c885d09f630b6c7d7c6270c4616227d6c4d309f93eae126809b055534ce6998197032234ba699cd5d031e34ca1eec75d07b93ea62c883f89f4f0a4419e82809f4b20943c04fa39ae634147d0c1911bf13e7e02281669f3b1c9c38e86cc9f371cfc3804f999b4e0a247104f9787861974330838a9dd70f942f78eeb0f950fde01a83f68f97093405382aa87f716542f583e1049a026c01a82ab0f960fea40ac85d10293e562d1804904ad1e8642e87a09d9f0f840ed8f1f1e8a1f3e40b87a38ffa1e8a3e1c5c31d9d1e4e3a8870a82e7121411c87450a72184c1df80e306ce217c43288b311261ecc3eb88b10f2622447c882d3021a043c31b8639054e16b4028809b005a17ac2c682ab0fa61f3c42e88a30eda21c43e180130ae609940b9868d040e1c6c0d286d107113e4e3ae824707b53e4630983bf01c60b427c7c75107b53e363a183ce9f1714e43a284850aa53e261f083f78b2a0fda79dc09b1e753be62c98ef89f0f3d9c3a5873a9f0b0fac2a3854508411afe35686bf0e753e0e0c8815c8fbb029c1544127914e1f72090c127041a04827c0cd77032238727bfc04504ad3df60a484ae86570ef41954f7b80620fdc03d8f798eee203a7abc3b91ead3dde01883f69eeb0fac03080fd08413dce1988ece9ee31ffc7b7c8b30fad3db61078221023d3dae4308f69915e1eaa7b3c6df0dba16227b2c3c10eae0d7c1ee4f6387820f727b0c243024d3d7e309863888ef151c07e84769ebb1b9425585229eb714e411d8f570aa63d66403886790d2219a7abc23b07a53d560208f0700513d4e36d81b506e93d4630c873a8abb15042ae4f4f8a860f0c376873a9e9b095c0248045099d3d2e34287089e9319ac0a482fe9e8f03c40fdc243023907e60fc820903f53cd62b98f350c0d3d16187812f02bd3d0e2d8805508193d0605885810afa0afc0df80288eef22a43bb4f3f8c3e1912367c6e30e751b2e367871f0d953cf637c86069e7700b408480c29e731d8440643f387c20fca79bc5731e6b2204453886c9e671be433d4f318bd2180a797c3e107f53cb62f586029e5700f40454f2987ee181c793c811110b228c4424f238df619ea3e5cf230f951dae3b5889f0cf53c96351817f0679208e4118f23914e2032790c01d002e022a78fc597006e0fea78ec6690dda0c0278dc13102bd3c66351817f09dd3c5e11782070aa21ecc459885e9e2b0f9c326813109453c4e08788ad115e1e3a3cfc88d0f3d3c46103884d115e1ed2787c6a50d621cea786c1db01913c2e2458f098c3a1912304c20d04160b7c397833e81271b8429140918126005404846058d561af439d406380c609fa2b1c6090ac61812324cf0702cd190e32187210c913c162f48606800f001c0028f049e0f04ec09c82249df71f7445388988f7f174477d87be88ef18a423b42dd878e0b72387c5470c5211ea386c70d0e3a1c3a778c8790ba1002600480031de13c1632782f08f8f151c23b47738ee61f1a781c71b0c7222c4780c8b3111d3bfe44c8819914e208a3b0c76110313bf640c8efb914e21e2412c8a70f95206e40d88249ddb17ac7764ef98df6181a3f7c7730fdd20f63b5883c9def00240008ef58b56102a43dc5d10ecb1d9443d4ef38ba215a433947df8ed61f7a40dc76510353bc62f4842c9ddf209c451883a9ddb22043034eeb885a3ba63b787d29dcf181c415c823114e22023e6c73f0c710b661e382d88edf1dbc41547c18f8222a43e64ee5914e1efa3f6c7bf114e1fb2771c8a30f9d3b863a087450c013b7e2d685d09dbb044476dc8651db3224c3c94ed782f205f40144ed582f605dc01443db87820f6a769c6e1037a148a768c0e3021d3b3e033827e9d9b150c245843308ed3b2e3f888b311550f461dc83d09d9304f417f4ec7810a021c0144ec5827a3b0e33082fe9d83082c10981f69d7f163c3394ebd841a08540fb4ebb8afe0bdc1404eb99c2618cc70843f587c20fd275bc23b079d) (ReplayFast.packedGroup 6 0xa7c7bf507fa0fe0abc1ed8209041a41e2856c72920a942ae17a80288fbf06dc0dc8ec68ed305b40b582f10fbe1da283bc1a920ed42a60db81b90051429e12c82a4a0ef0e6483b50a584863e3a3dcced90f71428e12c833e911f223c31b50a18e3e1c9c385509f8c0e42763c5888aa1370a547fd50998d361cea84bc61708bd1996332873aa12b1d6c1ed50938c2e0b42800d00108a5424639082dea11f201c4338554a0f706ec83d508d80ba022a845c6e10e1542261cf874307a1421e11590830c2b0e6430a508581c60432841c52f21031d042a9507f855e1c743908389042a415283ec86511223b6442f8f6f01c6184c7afcf5f0b5e0a24087507b855e41e682a8729071141de36b8376a0eb0f443819073913e2002838cecd086603ec07b8521095a00a2837c0c70ba21d943c1506d8dc2410e0de9042a043408431b4ff58aaa3fd40d0506b81b205940f950699db61552833cf9120cb3dbc3c65063879e418680f81a0a0bf3b5419f468f81d61182067c1a703c5032e06780cb0051185636b81a9077614bc3a0822f0a72217c43087f11ed2227c1bb837503c6079438187011e52026c2f5864f025e180c4408825024e1ef415482f10d1e1854438505d890a40c2816c6112059416e1e890390219416637381bf05f20e2a82bc0f120ab0abc16e5053836a1b6c1bb4517836a145a828c05b04f9413e2198520a01b40342a9504d8b7209f2825c2410abd41260de8524a08f085408f5045835614b436a8516a08710cc2925041886e02da81fc4330e2b071c37685248c771cbc27846358c761c5431a503d845a40ee3a383d0a0731e54403503781e20b7281ac74907a140ce01e8256a0631d241e8902f9eb2154a816c0e508bd40ae4488638a0533f9433e50279012225a812c2450922157a811c03d1f61408680d8554a03f1e9c403501d8aa6406e4338894a03320bc3c650178c3e0b7280ac62905b9404e30b82d2a02320f4409500f90723fe2806c7032017227c43050099f16401e76d810e87bb0f041ee500581a607ca801c8150f753f0e0228fb18b3a095a7d4cdff1b7e37bc1fd8d3c9f4f08fc7b14f8d80ae01641124f838eda1eea76ec4851dba3e2a43ac20710e91e5e3cb88969ef7165c7f34f7781ca043a7adc7410a5e15427a8c61f05b53d2e3fc886a9e8b0a9c1bb4f3d829219ac1804f339a2e16546844f298e02164c3814173878605ca43bc24d10ed3c5e7d3827c9e1b14e478b4ef587c23ca2779c58f1de50ca612583289dd70f1c7d84ed187c23dea767c02f1f053ade0198f0c9177164c79948b98b263cf245bc3b91eb522d60188fa891671b7c7a848af814e3baa2d7c3bf0b5d22b61e38fc291530ee47c648a787c23dda452c0371d9d1f762f787dc8c13083c30448a387c63bd2449c0371e8921a63a58f4a87a70ee41e942d1877e0b42155c24d05550ab612682ac85530934154443187ca10c242ec2371da1154e29c8552880f0f8c203440d87c61032196c3bd06590996125826484c7092c131426184960982133c24b04cd0b4e1df82d2885b0f94216432f877a0cba1b9c3bb06e50b3e1df82ce85e7093c179484f87723ada1e7c3b9079d0f361dc83cc87970ee41e5480b806e0fd2250c3e7094110261f1840888170f8c205440f87c6103a24ec3e70939127e1f3849e8a2714ec28945178a76145a22fc53f08bd144629d85108f6f202c3db4809901620223fcc80b0ff11fae40587ea8fb7202c3ed479790161e5a103c869040d1ebe43487ae906721a441947fd90d2213a3cac8690f291e9e43487a680271ff400947fb8ffa1fea3c5c7fd0f151dfe3fe877e8edb21743b6485990ba21623c4c85d0f1120fe42e883e9123224c4484831912620c23f1c8a50fc521064528840913f22bc456484d915e21323f9c8af0fe521c645988708ee322cc3b8484b9166212a417c8b3105d1fc645987f0911b223444f4857911a215a424c88d109121564518854904f228c413478591461e12423c8a9108d1ef645387bc8ebf229c3af4839914e20e238dc8b70e3522c645d871a90eb22e438d4873916a1c6a438c8b10e3515ce439857290df21c42b9486d90de15ca3dec86d0ae51eee43a8572840f1eec10347b98f72081a3dbc7bd040d1ece3db82068ee31ecc10340138ee2004a3b6c76d00251da63b480128ecf1d9c00947638ec6004a3afc75f00251eae11785390aa6218445787ab0352078c45686d70e02217c45987f1061e0dd2800c4411fff118c22a437587760dd21bbc3bb06ed145629d851489c314f427044df8a7a137a271c53d09c5118629f846088570f94215442f87ca10ba214c3e50851128e1f384a28aa314e42a8454f8a72153a7ecc23b1fb1024e2a1809281130a4c04443dd848e0f727e0c3c31f813dce2e18f729f1708e47c54f578e923d5a3e5c5ef0f953df63358f7c9e3f0f8478f4ffd848215727a9c3bb1ea53d0e1f18f429ebb150c7ae42db878e0b6a170c3c705c111ee2a3847a8a3f150c28f444187da110223ac54708e911ce2a3847288f3151c23c433b878a0cea19fc3c5067d0d061e2834087170f0c1c5438587860e121c1c3c3070512be1f784ae883f0fac20f44f38a8a13ca278c54509e113be2a284ee867b0f1419e441d87d6107220cc3eb0831106e1f5841a89d7151427544ed8a8a13b21ecc3c107b1)) (q (ReplayFast.packedGroup 6 0x22d61f0800904962d845ab829d053e17ac58988b516f12cb61f0800904961cb43928707196a31445ed829d053e17ac5968c6b116b22d42d69002996b00dc1e183c1062e1bec6228a91153222841c891d0990f063c1fc4c0b9816165c2c98c8698170f0c1e28c0b0b2a46ac6754c9b9e5e3c9c3014c85902a3c7a63ac3c3078a46aa622c64d1e45302e1718c4497e30f0c1e29102976717ac45c4b7d813a142c2174b478c66173a40ec07d1f7a173a40dc19302b900265d9917f190a0024591802d16b500266428b47001200c45914009968e47945d991c30e6e0884392820f23d2002422384450abe31d423c863f024a2532004cbb32386303c605881d190a002460b84491809002622c800910363bda5a3d17f176520766428bb322fe20745be802d168d207600191e51766470c8ef8449088e331c65a8ce71936116477b881d104e10b42f782c317e1477e5d9917f190e00c45a34c85a3be32148f28c2d23ce30d28f5c09d0185479e5d9829122fe0a0c8f3887f0efa47ac6028b2317fa014c03f818f032e2e1c25f8c22a3d72ecc8e18c0aa3cf2ecc14191c3181616ac2c685d08fa71f4c3c491a2a3bf2ecc1e383c51fd132165d9917f16462ecc1e283c723ce47a45d983f123ca321445391c323be302a8f4d1e51859479e1418fe8a3cb2ecc1e283c7052a3c028f1c0311e5e3de403e51e1851647728efc5ab23bb203c8edc7651f6532168ed8c850b2a339a8edc58d0b22321a8bfc29322fd1f5e8be87d70b5d47664468678991b014c03f4c4587860f1464691ab1889475e04d80c2a3ab17e405a82bea1af435c2e851d38bd61ef28e8c7a102bd473e2f7842ca39b0a447bf4ecf825e0c3c8e58fe11d9d472e2c7830f2319472641e881ea38f163c7df51c58a7e03ac10351c3878a0f1c8e0c5c300ce0a028dfd0b303c546f60cb807e880f16ac20351bb814e17bc21751b9813a031a8dbc3c3078a0c0e0a4866b060546d64428606a3671f6c45851b18c9e04bc8d882f1024e3fe28d8c34f235f05747f08678a35b083c10b81f2a357198417e51a987222a428d3c8b9234b427406351a38136031a8d0c5eb1f55467e4ee89db072627aa8cec5ab2337014c20651998b563eca8cbc5b7083d465632c81370941464e53e898f069a2a4a8c8c6f1231f072c1da518d8c9e19e28c5c3c507820d928c4c725078a1ccc1e083650d8d461e01e91858b42095a8c1c3c3078a0bf417d85792303006412b517f878a0f1c02d8278a2fb184c31b517b873a22a28bcc3bb0dae21c28bbd17715260e4c5435177872e0e7455f51758e8e416e11b905a929b45d44a68adb0906254a4a6c48508fe25328bac95515ba1204577517393be2a941cc8a86a2e31d4c2ef86408ccb19a433247038dae1c0a86dc0291fba436a136c2dd05be0acc1368588a2df1d7c3cc815ca12f03ac84b516d8e3e1cbc320500b8a521b543a0822f21060e8480541f7847a07da8b5c051006201fc7bc83f4a2d3071c3768522a2cf1d2c34286c8a1ff1d0487f51658eaa1b228b1c0ed01de00a28b0c7551ff9457e3a7855ea2bb40e41e9515b8a06433a8acc1a922af1b5c1ba50e3848e438a8aac6a10681454e3a085290aa545463aa855ca29f0ebc1ed514d84721204858514b848645261b19144a28f14bc0f251458eae3d8a8a1c6d30f793d5644887ac815302a47aa514188fe282289fc17f09e53fd611a8ff492df14a44b7513d846a06820dbc1b703e1050e0a38143044944ee25284eaa273005c00e808ea26f08cc1ce874306a60f3a89ac3c303760892899c1bb071144c60de84390a4944be06c83ff08a944b68359109005144ae31480fd08f144a62cb8f2f1fca19ca820c0f7208143d60ba90f4a24f07bc7835125a2420f42891c37722431fcc400511fa17e3cba88ecf7105a140d611d90348a2f1b6c28b4fc183763f0288dc2371f221d1c88ccf6f0ffe0f4a447c871111d3d7e30980e30f521eb47b78ed911223d7a88bc0e50456120484191159db60432889c1750d22081c3f4832a84eb03e413a82de8f731ee40865111894a13ba887c05104c943de31490f6a21b055c11481e2a1cb43940f1483190622192885c0dd07523ee2884c1b702c607ca883c2e51ea5441617283748fd705d43f55103827a0bea880c17f09e143fe2a8900ba0161c023f5c53d07761a44172832b0fd622c287ec4af099940363a0900ca1f73f7416f50f3a1e612943938522a1f30fbc1f68520a1ef03f416f50f58d220caa879c4a50a4213bc21d8ed6a1e3022c877c01f02cd43ae21990eaa1db1edc41a5019a032043a875c71d0e421494874c2150f8d43561ae8f630e3e1c8486a50e7874a3e4a872c7af0fed438e3ae855ea1c31e943d950df8b223cba86ec0510b5a3e0a3d5c52f0f55436e15882dca1b30eec3f8877106ea05a4171833ca1af1d9443650d384d20b6c16c872f21a5435613482df21a7086c19f50d185fa0bec0a28f5ca19f129478c50cd8b86019c20f50cb835a0dd283fc3a520fd4326157901581fa4052863c0c3218b1e2c40b50c3855601440a9c76d0fa5033e0a980cea183209c3b350bf8ba242f63b2880ea0c341841e950bb8dd60adc1c45031847640c2855c2b52155137e27b81710aaa137c4208862a173213443050b7a0723d5a85ac3d103ca42ce3d78806a163039408650af8b3a) (ReplayFast.packedGroup 6 0x173633c887d0b99304e2a38cd7197e32a4649863308b22b72601c2391db92fd6126858d23a52c162b8872b0e462c1438582c716bd2c162b88b0516be0b1c61c8c290dfe300a5f7c2ff07152c162b88c310e6a1c8c3208b0497c70d4c5ebc19d203e0f3a582c5410a862d7c61c8c29058e0b0c2c68c0317ae2f8c609844501ba2c1460d4be38bd63c140538881104a20643e5842f06d2142c5fd8fe1183d2e9e65c850b19ad2c163198a15960a28525c5c1df018d15c65c58c390ae22e9a39cc5fd0b9515c69288c31244e15c45f1803517de16342a285471e5e204c407888d0eca1ce45f68bf51ff60a0c88f91990b5a2f942108bb097db1be4339473997c600d42c685690c96447c903828317da3fec3268c408ae34944618858d049a1ce42b885690c96481c79a8c411ff60a0c78b8c7d249a3bc278bc5690b1a00d488f486d86ce0fea39cd26524a230c439187310d8a17ac126858d1ff60a0c39c920724ce17ac04d858d0a6e00d443685a70b5216b464c8f2f1dea0fec40688170dee1bd41dd88250f1622c415491d70fb616ba39cc2830bd609342c692270e721cd4111821f0e62150c2a3857f0b06197c3308441003a3e14933886d0b5a16ac78b486d87c217ac126858d23b621b2933cc7d24b60f9c86b5265a4a230246189251096a3cd4932858d24c6192c2608cd90cb20fec6278367248d499661885ad0b56130492a4f17977e0b7478b526387c217ac12692609e6b17ac126858d1e6a0f8492f8c9919a61934930d00307ed3cd62f5824d0b1a31f492d8c8307ce1be43268f34a4bf0f845d98f2707ed494639884c30e46494292ec2831f29495e2a285470b5a16ac92b5253902e1e2c8eb524d8bd620943de91a10cb219341b38c472492323a582cb050a562c1a925c13d02cd43b6926880e84c716b4028828904c52e9e618924b21da2e9c5cd925d175e2e9c5c9858f006a3cbc4068819013a497c929842ea4bf163c01a8f2f1026223440b878b013a15142a1850b17420fbc7be925f17192e0e2a285470b5a16ac5c18421172d497e32786730a5a031a92ecbaf18621c8c39886c50b1e12c45d0864d24be2e5c2d5925ca4bf15142a384190b4a497600892538bd22eb2922c5430a8e116456c50eda496494c9224c918a8a151c2d685ab17821084648482390463cba834d0ed08bd126e24d84050ebd1eee834810e8edf01dc06040118a160f945be88290ede20f43dd80110945496e2a285470b5a16ac5de842118dd49662a28547178e108464a525797a2108464f52558a8a151c5e984211941481e2a28543240d494e391873124a312fc3624c998a8a151c2d685ab1796108464c524ba4962e2a927c50b17d549363b285caa497130c92252498cc2491e09e8300a48b02e42295243853a40ca920c8170f16031a91fd1a3218a3e22770c811110a204c42b8ee10a6614c411486f708b53b8611a8ee108b548f62a0854524772b8c23f8ae4a473204c1fa523780aa16c420549bd8c9a26f478d52358a161be457652338a162812506c5430a8e11642858a0c8ecf1d9c4138f22a36b17ac8da889c8f6721043d9523190463e22917c05d1f0948b62f4850b085148ae2a2854723f51dae3b58812a453160c2574cc7998e205a913c5430a8e489605a85f90881488e330830089b718fc8a0445d806604c41f3921b07ed116e26e84db08ba116c43a52218f3e03a6409880a81cf039c074875e9fc315142a19202937f1cac391870a937b3f8433d496f92de26fc4dd852f137926fe295852d137d487e0f982c703e9424e0759092a43b48442a9521b8f9e056290cc847101d447607586172239485e3c28778a42b1d1c3088237090640ac1e952138e8a12147c59211a03618e2907c7850ecd48363a383cca05740ac402520ba0e61c02904c05b011d481e09f84ae90fb223443e5205827a3e7a635c64f025e3cbc40688171026049c3d18c6aa4070fbc7be5201863e0bc28ffc5450a8e32348b591fd96d210845aa51fb80ba106a8fcc6ed038e0e22003c597113222840938815000e3cba83ac7430daa41d28fbc5e923eb165464d5141a28228024b7c96b12de25b28f9c7530d991b3e3a686ce8b9f42f42e751f18b2247be14385d0a08f082482350258eaa40928f6c5b91ded47a62b784a2a3cf195432c8374a3cb04c40ed850b2346128c41c8780a3bf1d4c36291d18e5e18fa8e1c6e10a3d02fe03680bea2ff0424064513f87ce04d404c875e9e47027479150b58b56014c2054f238bd210b2622c317188a076445087a11e353bde198827e9dcf16b48874ceb8b561742673c33105fd331e3d1815c996b1a8c89f4c85813a17a4773842c98d722341798893073219ea628d0890ee21ffa605c22d21692fae09b865909452f7e0c8807e97b7003c1794b798bd6181a5b0cfb310fe20541f94b57911a221a596c3c3078a0f0453c8a7b07222762589c50b09451dce3b9881691f715a417848b5990a2224303425f98ea30f412f8675858e2d6a12fcbf118ea30d41e283c305fa160c1e382fb00460afc45a8b870c9604a460591b70e5a1c94383825f17be2fac65a8bda84bf0c542f5825f0df6300212fc00904960f141e38a53150a23ec12f87bd113219d245acbf1170e0f0c1e282fb05fa160c1e38023057e192c0949183186a31d460591b7180a22d41638b2d1839))) (q (q (ReplayFast.packedGroup 6 0x4bc626866119ce1b32073c40507c614dc0ac80e70ebe08bc0d584250a262c4459f8ccf00f6137424080bb0f71144e29b84d909a62c3c7888512961315044d98547135a150c4d88545006e3cbc40b877f0f4619bc32f84af168a04a403d83f902b21a14240900b136d21f60a685450a8614ac26381590cbe04a425748458ada15042a18c7f1dba1ecc5998191136226cc34289b70a52320a14bc297011d1ece0a8856a8adb12f4604856d0b2201c42e38b05006e447a2b6c7b30ada15aa3d9c6bb17fd172e2d085ca8c03168402185cb8522095a2b6c28b02a22c9a2b5c5c7160a2f2c04f856b177a171c2b685911e5e204444288170f46203441c88190f662f144228b090a6e172c5e0850b093e128c2b78655085e10a40528bd11dc205640eb845b0c621bdc30045cb8f662f142b585c7177a15b42c88f2f101a206441c88170f1621f4407876500e211145e18bd10c66172a43ec84516aa076c4af887d1781257e28591e916f921f691391a3176115ae3d98bc50ad62f1c03884bd17a62f2c2c7864d10fa11245aa844317822f442f4801090fb1ecc5e28bcb029a027c10882190b8e2f0c43e8bc1088e2d540f981db09b71cd439185410a8e136c50347b38ad62f1c2e384b1177a16442b684b1177a15142a183ef1efa2edc2598bd3061e193c7f3456b8b8e1ecc5de856b16091ece2e38b050f662f2a422c5450a8604c40978bc524062eda3d9c5c70ada027c2c88f2f101a1d840a680710a82151410882190a861ecc5708ae3081a14ac025805314062c740f980d901a6022a3d9c5c70ada027c2c88f2f102e1e8c0a683f109ea15142a184d3178a0fbc7be8bb7099e04bc32f84af0032007c3d9884503ba0b1c5dd487382ae2a82422c12f02b2064c0c88bb9163a206e14e808e8f6705342a0821104322d540f981db140e13dc0ac456d806e2c122b5c09f029a15141088219179630e45e9856b096e2d540f98bc503b6134c501456b888e2f042a28543179612dc5e284d30a162b82287c57904ad138e18b9250813f151c2a28c0d08422ed2046c131103501c62e385a50b5a16ac0388f17245e2c142d685ab00e23c5c04685a5177e0a4c81981510af2495418a8317061e325404f8bdc82a30a4c8c340718b5616942e3807109ea054414184e31f0a3032271cb05029a3e542a28543002a007c12b85790b4212bc26541518b4a16b42d592450b5a16ac0a88bdd09c6325403885c7160a0a440c8897489c702342e383071609054603884f50e461cc42e381510d99062e00f82fe82a301c427a87230e62171c36280711dba16b42d581910b4a19840a885a10316010c12b82911769062e1c6814d0422086463e81f103b249344af41518b5a16ac2d28ca9013f1cd41118bbf18c60cc417f82fd003e0de416e828080e3171c58285ab0b5a326492a92591706496c018808d161a16a42b085690ace14dc1878f2f101a205c40888390f461dfc4428bdd1fc23f1c03881310942056425181ab0f661724301925680e316b42d58c9924aa02341878bdd1fc23f1c92c8b8324b600c42b08f2f101a20e42b481510946062c2d585ad24b22e0c92d8c9924aa023418b8151013e2c340c185370b5215a401885611e5e203441c830f17ba3f847e384a109c621143db8841101e1d942d3856b0ada06cc287875f10e601c492b86310ba92f762a285471e69027e01885611e5e20342d585ad0ad615b4026875f013e028404b8c9118fa489c1638bdc993316b42d592590d7632623d9c08300fe08ac027804d0f66138a64cc5c7160a16ac2d68c9524ca495414592591706496c018808d0ac21694188818f09663cbc64c8fc7102e04c43d1877f02b232a40ed8c63058e47fa5c1c5ab0b5a2e0c64a9265097a4952932c08d0b8e0c545824b838b4a32a42d585ad24c902362d685ab011a2e0c92d85a51952499665c8bbea4a3077437e89bc99730a447ca4b83811a16ac2d68b8324b232e435d9254a3fb0a7401e920899733b7401b85610ad23f9a586c5450a8e2c342108b08970716ac2d68b8324aa30e627a8cb8970702342d585ad0ac215a42d285450a8647f47e383ef1efa12ec25b865f1706496c25780370252007c79783f91f0a20340c88bbf166a31240938c38a3fb47f42cf808d0b5616b42d2804904ae4936148924599522efa900c7770f3530e69008c38a3fb126427a85c7098e474e0a68b049e6b31242108bb6811b023439885c70e461b32046c5ad0b56325479a8fe1011a3c5c76e802f1f8e04c48e94fc78a8a151c5e2842119253b762e38b04811b1c8c39885c70d8e3cd476e8b83097a496c7f085ab2456324c04681310b5a16ac9158c991f8e057c0ee81db18c60b1c63e4fc78ac23fba046c02b0b5a16ac9158bbf00b6171c5828293006631f406a808c9e6b16b42d585a5043e1cc419e8edd17063cd45df91fd005e3f1c59a51fd8b5a16ac79a8bbf043e1cc419e85a523fa3f1e1498fc6a3fb3b745c185ab0b5a325479a8c49025e3c5c8e9c18f0b5616b42b08569190e057492d87a1097a228433c92549e6b16946544f178a8a151c59a842116393b7626085c70e461cc43634cb98cde1c8c39885c70d8932a62a28547083132562a2854718aa10845dc4c7d8a8a151c8fe4c39852e3f1a60fccc1248a3252410c77f104121f628592448157150c2a380ab0881) (ReplayFast.packedGroup 6 0x5ec03452ab8aea4aaa738c30b1ce139b67428d8f061e39b2957c9ff0a562b4a55bc17102de2ada938d27324e127d61c7839b073a27d2944c20b25114a564d3822913f542ce06a812083cf0e6c94a90b303cd4ab61648387057d4a1606a9284a55715dc31552a98736282a4ebc39b073a275a950c7370e521cd439092a0a54f0e2c1da52a5802a005c07f52a380c2107287ac2e521e94a867e28280a50f082c943529f8b22478a94ec1ab040d3dae0e38f5c9e1b14ac0d58f0c9dbb14bc7b58edca53711fc4d652998e521c8438352979066201a94ac22d07360f3a949c23909021552948c57f0b0618aa947c20b09dd4a3619e833b02f609f2945c33107093dd63a081570a5e3dd2944c21b024944260698121024631fc88481f30076458a943c21b02454a162498120a507129c27752818426024a93fc4ab0866147a93ec04102cd3dd6114855110c621843d28f691eea0672455d1790dae0e644558700a1cb32641cc81a921c92c9e3128b2697af0d4c5eb527b848e452293cc4ab17852f5e1198bd6a4ef140c93b4bd782ae0e6c5eb5277894e49d627784eb02fa1072939c3ef07d613aa86ac3ef0cd61622304c35d21aa09a430452719dae13c2937c35122f515c62b8854e8fe7124c32147b58fe61ed21b9c6d706e549b63f3832aa41f483c063526b891e190a934c023003e03fa933c17f068149960ab83a1192214bc43188610f4a3da40cd82010f65498e0ba84e08f631ec42a9525b86be1b1a49cc235046224e27b5cf6b0aa115c67b58570a4b3017423a52578e421cbc1b186c6a05f08242914fd98a5e0e7c7ec47638eee1d8a427c749205e213a92ac7450aa9438678381808fd343840ce47a78fd205bc3d35251828a0892749c6ff0df63a4a379c6f310e1103e2d8840e8f4f1e9c0d0524d82fe0cfa454c5050d990dee0a2837a909b08b41cf88a883fb213440041a382ae06620cfc1a303fa067a7bac20103c51eae3a087aa884310847ba82d881f3107407c82d895772b3c55d834d136949160df8ec6a0c708cc831523d9e7a0d02919c6f10cf548be4da84f715c947fe0e3838aa3f3019c13e437b86f60c028f8c05b00b20d028f4c449024947163b98ed2a3630d041b2517f80623c5a8acc23b211d3fde7fb8554a29f067410081e0a28f086c08e4fd99fb23d64427508f8e92423c427511f8a0e125a889c2431ec503262d68fc6818b01448f140038192000c062510180ba3eea852cf79114d422611e80d30239421607882d8a107082410a811ca0f708f40f8505d8c9e3dea811c05d0839173e2e78f2ea017003c0634fe7847a047226dc12f09b5062e198818b1ded3f1e2c8911e990f16446434f858a0e45427bec315236109b67d7826c9e6b14f48894f178b2a3bd2788c58f0cf12e0e11b8b8297db164c5f64ee78b2a498a622c59318893b86016917e8faf184c3eb4edd845e451a3d5c3970f552c3611c8b0c9da716447f946cf87861b3a672c5ad23e1337601a8f2e99a70efc8e24ccf875241ea662c237210932c611c905c995b1d6c7b14bb582f62ed2654c2891dcd32661cc9158992b08b48444c91845e420a1fbc3e107ed1f7612687dc909f1d244274b1389122c4a641c50722c12f362a18ed28ad715ac5e64c7f841208540914c7d8b22229a62ec09b0bd60aa2626c5971e5d02fe1f2809d017e1d7a61cc43701ee11d260fc6a32201304e2d985b50e752f7611f914e97970abc8fc4bc795d225442408ad8978706f42914bc18482156a5dfc06508352ef6109820b03e52eee2f88440977316ec20e4bb780c208925dac26f067d2ec668881091a952e0e1e58f710b5d2dd611e80ef04492dc614e809096ab0a848114b458cca0c02492c22d046e08cc4924b3f90aa20ea595c3b121492c9e3108588962710cc588d0eb0abe08241068525161f1ca43e34b0d81c6121488a8f8a916f1d2445b4b0981ca120c30884608ebb091c3ae855c95ef1c84394870490fb1d2c36247b3845e078a2b8c22f03c915b643588091ead136e32782f0852f15042a18ae9140a14bc57640e7842208642e3856d01ce12dc3d9829716ea333c2b8814d03e6171c2b88cdd03b6150c26d8443246632b226dc5c709b6330214bc0e7096e0a5c669809f09a6171c58282970ad605442a28b45032226ba14bc09f0f66039c14b84d30a8a084410c887d1406130c0f9487d89a615042a2854315c214ac57142978f66039c25b856b042208642e38b710ae2076c0a681f310fa016c01f8af703260a5c62d4af78f66084410c85c701ce12dc5b88571029a07cc0ed896890fb2cf4422c19112d11ece07384b7013e1ecc22387350e4615142a385c7089218fc4228cc519a632c4672863308b2134c57b4845908a1cd439185c70c7e10042a285471826134c2858ad7247a3292422c5450a8621142698ae0908b1cd439185c70c7e15042a18cd7197e18cc2a58b028f6715b40738cdd088e32b425b8ccf0a16027c2008447195a112460f453782622c4a073c5c701ce2c12289c65f095d039e3d9856d029a15ac07384c70a8a150c32f84af0032144c59f818f0b963172289c5430cbe15142578019032606442e58b2a880b198467340e78ada027c2e388450b2200dc79788170efe1e8c406856b0e4615042a287310a86151c4d789b1135a26cc460840510fa2c2407381290262)) (q (ReplayFast.packedGroup 6 0x3c429ddc24d01361d7a9dcc15d240201fa9dbc4d31e853e0e1258f82a76b15142a390eaa18f431c45353b389a646729d8c7350e46190243ec68510f94ebe32684a29eb34d347ac92eaa75b141c2ae53a781c61ee29cdc69709d543a634386810b112c4658890e8a1d716dc20c50e9a1d214fc29d8ad908fa43ac9d68209274e12949cd53ad88fa156c875539b88fa43a49cd53a78a461c742ac5393838a4e9a84ac3af212943ae9be90e988fa43a48759392a757090c1eb5393a7264e7a9d2c2450ab54e4e3aa90e890e7281c43989b2a0e741cc1e850e9a7264e7c9d2847d0866129487453a5a7264e9221fc6e90b1210fc292539388fa4e4c2808558a7272c4c9c953a98cba197c5e141c7838e1bb41c341e786a6079a777ceef16dd08769af865f0cb6087427753a7838200a29d2c53d0a722b8a587c21304362c3c29353a388661f1a9c8c6e10a4d43a628f85210e5243a2588c5030a7a14e4571850127264e8c23e8b110a024e42374c6e50dd216229d1c53d0a7e4e8c2198ad70a0214fc29c93a308662b6a9d1d3930a024e7a9d0c59719b940462cb9010a73f14ec29c8ae8a73b00fc846539b8a7e14f429c8af527331d542ac4823806a208c5b744318a7e14ec05385ef0861206e01e881aa72f0c54788537f88524dfc9c653958d2e1b129c9c53b0a7a2b829c8c53f0a7a2b5a9c3c81307e52dce90c84f896df14fc29d9386969f2dbc5a784b516e540467979011271f14ec29e864d09392cfe29d853d0c9a4e3459f849ca71b14ec29c938aa71314ec29e864d27123e229c5c6f90a614e26808849c885314fc29d85e9085113ee0c884fa880f14fc29e8406a70f027421553859dde4e029c1c1db0a654e0629d853d0262127a9bfc81910a14df629f937b8a722b6a204c0530811028e41280a3055606b43af42f18cb20bc23a8c75107b110be2f4842ea6f300b403e51e18b5a47829bbc52f073e32c29bac7450aa54146819857520a1213e11d884ea6e70f1434c873aa6d7019c9b553718bb6175c2c4536f83b626f29b6c98f00ee25029b5c5c308394da64ab8077136d4d9e34f84f0a6cb199417e5363938601dc4b446678cce198c39d469b8d361cec33384f2a6c33b2c380535f8cba196c39d527f8dca49fa9aec16302ca3f7279fc7531e7d404e0759012a6b70e7c3d953598d2a1a4c2c453578c3e45c231bc611090618da8aec23722b94d5634b85030d894d4e11b807722bb457408753518eae444a9a6c74526994d3e3a58704a69b08e424285548fd71a5c2784083868a1faa040c08300020202958c41925624d2e2df873aa69304246a95347853a3e5299bd177266d00463268010a68b18443098a66a68737ec9a0cdff0df2380299fcaa312824cf62418a9aa6770fb41f484528a27133c28984c6a67308dc1e8533795a20e3c56251b38a7e0efc30b91b305a54cd68ae810ca54715fc9515175890645d2999c3b30e194cc6394871d0c8148f60bf8c1f1e3244c491e532f81ba07e2996ceb91c114cae394871d0c894ca62ed85d71ecd039e0738c3082c31d4c323415b82c200140ad53278b6e1782992c1db03be35d2581c7450e822b52508cb03160e14b450849c7948614b44e3532395e22b341cf8a06a64300bc7974c4580663112499c23112654a0e34d92828d1f185c347527980623132926c6e524f147e6351924ca263170c8fc4fc18dd244c21d6c3ad1f8102fe01680be88b714fc22d50698a7e41a224dc3e3093543ce87c90f28ed305bc3b45071a1f241c297ad2f524a94c7e5778aeb0a56282298ec58d213d4c6e122855ea4a700d49298f2ea633006400f808ea62f16cc2cd85e0a62b16cc31553138342407e80f83caa623084c291530f8a624c3642a8810a053165c01b9028a0bb00d482e530b81e20472984c5bd04f540763a2901d0c6d4c1e6828dfd0512368a982c5b3260716742f052e998ba3752813d02720754a6e94d89b4a04f409c97451cf814e473a814d0291e5d3e0e02a8f82a60304c41fc52ff8c66345a97ec00d07f14bee0c88d82a5f3193433d52f79a22396c1448dae8ae308bc2b852f387224bca90ec74524394a5601b8f7aa13f17ac04d909f018525b64b69294a5eb1d14908502b8e8e40ac81e48319062425a979c1a918154a5695b9294a5e31cbc2dd927525614bbe11d823313654bb6119822d12d11ece0d5852b0f654b9e56692e7159d4bae3a383d2a5d31d1c31b501ba03618d2973c47f158d40863a29020a5cb08ec3a485551eb240d2971c1911b1d4b86813903aa5bf082c10d811e92db4adc119822d12d9113e06a844ea5bb1b540d5852d0a293d2e09f866c816332447a59076815b1cdc39a85f3057e02c40568224a5b7120456352d980aa09927dcc2411f714b5e105855ca5ab0e541cb89fe94e703940718a7283cf055c0f352d3891e254a968c2c71f2524ce11982291265299629489f894932994524839714b14b3e11d8554a59b06ec1d48386a59712144da440f80aa103a964c3b10f25453e1148157229d4b1e09f84c4a58b0e5c4f952c39ec6082c19f529ba53626ca960c395157d4afe15a80b6a48b070c92252bd8e8e0f3a959c29d05260cfa058c0b125654aee90283a9248d4ae625484eea56f08ec117823512cd4ad65528aa10a522a7a959c5f3057d4ac62dd8418a28f082c8a3417b81de) (ReplayFast.packedGroup 6 0x243ca0c823101c614f40b887710f1a0f7c489943b021d0f7e759850707bd0656474944904b2061c0ca83eb07de510465a943f11be240445f890f01c614f4a2589192832081c3ec901328362432a25c0e30c260b4c3ec8207283306d40d489112832232aa24d441287e0d0c2c38027288f0c0419d5441a88223fa628c3b903563142944c493251150fea1f944586a623daa21c699067d51061a488f6a87f0d0c4858757074a0f62852c031214950f61a183dc8ec71d8c03f4efd84664baa675d0b51dfa33aa3d9c1570f6515b62b692ce9fef08d47fb50038b223b4c2d59002a87722fc2408485121a50cea0d891891bf0eec1df88dea4e713040fc526d847a034498550078472401a8b0c3b9077e50ca227c3e907da113a7eac3991fa942c62168eb389ea49cc75947f5a4da1fd2813c611204d3ace75984f5216213d48b08912a87348641fa54378e864572a1ac7470c71419603b9064a37f46fc99c4eb3921e13dc4624e2b845a06ac0f14d5d8daa1d0c3804c2182ae232a45ed121193115ee3e783f488b7086439d433b8d320cea216c3e91c3a0fb471c83df085a16542c88b551d6510b672e85e9117a027401a857b00363cbc78b880d102e20443b088190f162214216842f0186031c79886d5035608ac39f825707be0fac1f782931c56393c6108daf08b63d0a4fac1bb070522f62bd801b04ae27d41ef829d11ee50d49d580d5121622f46ae5435858e352aa0fc78110322df24fad41f07bd27c64f889f49e3b3c7428f4f0d8e823c320b9c173090a41f276ec7411db950ce3d688e8a8631d5c1ec542f852a09fa6f1c5ab23b922f61a988c487bf161c01383df07d20fac1f683ef1a2238747278e2b1c72014c01888bd28560a0ca1788ff11ee0bfc6f1813705ca50c43ba880d191a0d246fc829f18fa396aa18c8250ebe1f2c04e8dcd0586352aa17c8f7285650bc1b08df9118a009c1a98f9f27a2242aa17c3e907de131a301c5950c063c9c45350a5a14a01faa10c7270e3a1b2296cc5b125b14e461f683ef2721506e24583eb07da506a3d6c7ad2842242a24ac61f09295086a1094298486508e3ab83daa843006c12180210b0245247b2827f210a0b140478f4697bb1d5c5ee540b846201dc087533b847e4522968c17121f313dc7fa492187623e4a3d6c8bf12161eb484a9421075e3e4c1f483ed01ba502a481c50324e51eb6485933b0172232c96889030f5a2482858c02707d2006c1f794229243247c482c3b1119b1a1438647ada842505c83f88cd0f59240ea1482c521f11eb611587ad03ca241488b89028f5b08ac3d68f691db2218464890b112414b46968933aa85b0d8c3a8541787d20fb4a0b50f987da0fbc87c851f042a1ca416e542b8af6006c12b542987da0fbc87c851f04121c741ed49238c224082467c20d202d185664887ab0c292336466852d0a5e248a466c8cf0a522332a13c2af059149ce34b9272a84b0a9c058542382ce131a381c3990e05508631483eb07da03f423d541f8042006c045541d87d60fb430e847aa83718742395419837a43e2387c0fd0e1d505e23e844aa82b0d7c1ec541386be1a6419e820b1ec950462ba857f0bae4f0a8d4c7c321ed27c61cf89f093eb27c44fa91a89fff3ffc229540f93ee2b440588abea81b4484426540b892e11325dcd0f717720b7a95fc1c3257d50264e187ab1451501e117852b0f615016297822f2019500e3a586850d8d500624691faa7ff1a648b353fd8e961b329fdc17927dd4ae634b92b8a7f31cbc39086cca7ef19fc3418588a7a30ebc7db49ab8eae4f424cdc9ab072e266a9fac4350bf54fce1da82c8a7e30a748c353ef8d2e13ba9efc58327bd173e2c885ad0b9d4fb63a68646a44300dc097819323a348840ae4bdb8e3e47421b4c36917b60aaa9f5d1cf1dd21f727f8c0371fe13c9679e8f24a7d303c416f4515835614529f3c22f0a56154a9f2d0e926a93fbe7f7815aa4cf1a8c93351dda3ba31f23e9c7d323414f8e15b93e18dd60e2a9efc2b31dd547be2d691eea7bb065c64651bd80a20a148de53db88c62efa96ac46326d54a762ed935890432084646521584fe3c0402f82dca1731d8485a5039801a056222fc0e5045a0ee429f92eb242a201c94e88051122201c41987950e8e08dc31b861101ca163422f810d0bd202ec303882b085d042e81c810aa07b0e4481e41e583520e640f24515845e14ac9ba90b90a29467e0ee89f1a33e27d496a89f0a35f16b486b4b8b813a2e2a596c321060a2cb284cc545213112563ac84950c89409e2419026a12b08fc84a44ad8c9a04c48d741ff838212b429041119b7e37641b48dec8217042c0ff8110a7b30ef40b787b698171d0c0d5852d181545d60729174a033039480c8b08a2470e4481e81a922454f5e30e848b0c8d4f5638b83748eb71d6c1ec47938dc61e4a3a8c3b10ea14f4e9b58c1ea037121480d8f8aa0cb096c07186130b5e419408753d186be4f3e34c86cca423184c3a2934d090a48429e6c57d0b060c0494642f1826e0bc29e5c5df0c854f262ec85dd0b1143868708224a78f43140604eb58b2a16442cb8eb4a4a30f140bb9251278b1a6419e53c39fa619028b7c24b00a2063c8b7510188c644029e0c03303b2031a9dfc023002e059a9dec7530c8924b6119823712594c969928d2d03ba34fa7f2c3f31fca)))) (q (q (q (ReplayFast.packedGroup 6 0x1b0c28941fb8ad6474c2a285431f2a07ec26785130b4246020fdd1d31f2a1aec26685450a8607ec81993190af212ba0fdd3b1186201c411185410a8e07ec24b894d18f2124c59d41fb81aa07ea9efc05117bd4f568f08c7ca79315042a38496a78705c47fb5207899e481c26253ad8e5e45c29c9c6851fa1498e7d790faa0e31a4493140d9837a41c41ff80d8a7232b5c27b89ac86d3193c2c986fb0bd619ec44c8825024e0da2256c315031e12b2807c309201e4652250c13109414dc62cb86f90ed63e224f3c9e70a5a2aaa837c80511221cfc309848526ee45f48378638a6bb1e048d153598d2e1b22487c1ab121d4d4e11c810ca013038c804482b96f220ac8dd506f8bfe184c11c80e3100e1ffc3ca8f6f021e04347c882d3005a0a2404d85ad20dd2ede0328bb6a69708f40699329a15207ca992c0fb0051068610281a0a62714a451b52ef81a641ea940c4a525024442804c48504724022967c6331c114ae6000800d02b94a762dc85b700d200a241fc83f11114a4e32092898e5e1c8436352778a0215741059110a4cb16e481352458cc2168491182fd003209a412b45d38baa15842e94bdf805e2f7a2ddc5bb269503660de907108660364226401b80364fda91ec01b282143ee00d90faa437006c94e520b80364f7a8b1c01b27c9458600d93c8a1d3006c874443f803610fa374c01b0dd144de00d93c2a25b006c9c9512580364d72854c01b2151445600d9328a21b006c9ac505f8036417a884c01b26e142ae00d90aaa1f3006c92247df80361f7a593c01b164d436e00d9108a163006c86d50a78036458a136c01b04d9423e00d912c8153006c0544faf80363eba065c01b01953f4e00d8fd29dd7006c7754f8780363e1a7b3c01b1ecd3b5600d8ed49daf006c76b4ec780363b1a014c01b0051162600d8588a1170e5c88350518d32140c91e47ad90061ffc3f387f10f5940d60b8874921f1409e00d8f0f0bee43a275bceb70df21e1c3c5888d111619ec802c56f11713fb63268b5797662d5c5f64fdd8752059a049c09307693f6e119931288b7085c22d4edd845e3b72462c74311893f5e309943493e30f244f84fc9806a0fd2605c39f181508762a2821c9f071b843824f5984763d625f1c69317c523663aa88d885eb06fc17a4f7d8a064ae27bac749259d3dc63ab94149e6b1b842924eb38e9e4eb2496c23b1259365611b92ea973b0a4c8284b038e922c0a588cb11173930665888c1898ef2c4463b4cc39622330a5f4cb1117d12db65888b6c99932c446644ca39622328a65ecb111979319e00d8fdc8f6308bc3d84c21845e49923b4c24f0ed1079e11981e697c715fc93b4bcd87423dd248fc3bd1e69108680a8420923303cc3e349138e9e422a488d0351ee20b4a487c52d221924362fe87bc92172c446334903a22a154a480c363286123fe16c8721041a3d8a47bc0e522b923a6297903091b3141c2ac48cb846e409a462c393267122fe1ab9352833f055c03b819e8fd311f422847b5846201dc0cc47ada7aa0caa39cc5070991161e1b1809085eb0bd41c5458589ca4332003c64f000e19e22c0c0370b2e3df22b6c5030fd5125635386b30e75113e5788a070a5a2ba2216c24b0b5a1ce43de43e9806e0fa21f7c72f0e421b121f6c6950b890fa690d8f2e87bf2a8445b8a92879b1d0c90583cc875b006c37386eb26e106d62d88f82832b4c947eb40ff9aca3a740ed8d94804f08bc116822b129500960c781931a21008600d86810d0e09b200dc8f71206008400d8eb3085a00940ca83e907da11342838913121e23143a2943b01ba05c46108ff68043113c00dceb3085a141c489801b00d600943a2847d1d66009c24a88bf0f5a242c9a6823911d2217c83e86132422038c7b788d90b8e0b4c1b190a68037009ca15847d032a008400d849512160d8c0458d04804f009c485914b2855009e23e8494804b231448c8fc907be00842c082812856177c00d802512160d8c8a5856c804b0094a19890d07be23fc0b788f7216206547598027123e0e743a1913720c62f5c403806b1196219c84488bf0a0e4a4c4894027846650cc486853f07be23fc0b789191f9223a43da88f70b0e009c17f83ef11960eb40da838f12010096a19890d0a7e50ac48c8fc911d21ed41ef88ff02de177c47b8587004e0bfc01080250b0a085410680ff2292242c11987e9123e45c41f786430e52232c08983b325591fa61198eb3073a1d0c5eb8be31196053480247b581be03aca0e890c87df45840ca8eb302ae1fa40d281ab272224420dac8f707be23fc8b08587004e0bfc1f783ad179a240448881b50f6a441a7e4c91926ae50aa6f1c7531fd915b604582a4892b065475983ea87bf0f7c1b0942a87d71d242b643df92320fac1ef8fc9032a341445f88d900ee2312249c28923b90f7e1f583df0042006c047849328863f6c30f849501e20654759891325de422482b88cb12020e44a0b908e8927006c010808f25110fae48c802100360fac045849327950fae0ca83e91bde177c141819507d634146fe8de31be10f7e485875707b20e941ef4195918a06541a19351288a242a65ac69925650f7e2c380270602504a0cad42b287e0d0c2c38027032a1eb41a683df11fd237e8928f5287bf09a4a2341958042006c045943f07d60fbc46f9441196a065448088bf11d2) (ReplayFast.packedGroup 6 0x253c27b892a88b3165c22c44db8c9e0c8426d8efb272d150609893b8853319345fa42238366247a10fd1c525b1086614c91ec84230a947ca40e7802a43ba038c0711851027e26989ae80e3088c398809f0e461b1c10c8b8d00e2088c07383210e5612f404f8731043e096419f8c31050e2c140c785450a8e08445998b291da6198417f880f003e1d948cc8a0c842308645c6807106920d342d085410422150c342903322922a5454b8529153101c639584bd0446039c5c68c31050e0864582818f18d2088c0738c3100e215142a3880d1dca4b64132804b0e6a283620d8b348e6b48ac606472b8446027c39187310d9911661878fe28433088c5828211013e0534111854104321cc42a19403243e25ba213c4bd0d99088e5aa8223084e12fc04f84590e6a1cac5a5473595f6027c1118427097a12fc5aa8459162e193439a8a0d17da22843c48b1f163a2e6c913844708862e145a88f3b173d2c7e57d864d16aa2ce49138b57163d2c7604f818f18ae489c223844317b22d8c79d8c58962f31846318bae8e6b11645aa8223084e12fc25e809f0e6a1cac37c8c61031e2eba395cbad031e317a22cc223084e12f4391872b0e0a2bec10884bf0962150410c85430a8e25bc0f980d30892111c4db84590df22e9c5e38cca95f7088c21384bf013e2d5425884bd0e561c8c5d08c5b167a063c57d8705136d2bee1118427096212f466c86f919ad28361118427097a1c8c39587050a86142c5764459884e111c2248223097a4ed42a085430a8e32846668cbb0a1611645e38afb01a614bc506495f903220e44af44278446109c2608b17191e027c629821f04221cc458e8309188e2e4c902833f165d279e4f3852f0a52279258bcb1705063f0c2134b1796aa2c5a597d10b22052c5e58b8b1d884e088c260872b0e4615042a1870525692c5e5c68223084e12d45b48b4d06262e3c59e8b2f1726193416382c1163a2d2c58b8b1f0b623b9a5c7cb8d0b2e088c21384b516d200c4453880d102e204c772877f111a32341a492d9171e2e4e2ce82951efd2e3e5e2864d17da2f425a6cb8d0446109c2608b69169a16747bf8031052a0fd45e9880d0b6245ac7728349221d2e3604f8bfe963701dc001442796aa302404f8b97099a3f8458d8427171e2ebc5c6864f06123dea213cfe1013e2e4c6308c430b2e109a5c9cfe117260c541838c4e97273f842a085450a862e4c094812f095e2ca4627864b031e165c78f8fef1026072c446923312dd2e4e5c98c5498c7063c5a64c559652313c0c78cc697272e4c624c64f25292e4e5a6818f23a12c6e5c9803700622c6a5c9cb93005e2cca5cbc6b704452da611186b7276a31bc04f8c551942165c5b484cd172e3f8478f831518922f96409864f23b12da611193b5096a324c3268be516d24dc464f4b69a76a00d40188b69166a0a8406a809097cb027c62a831318c60b1c1608b6917ca497c64f40078b2e0c840034c8b8b7250ba63cc03723a131ce0c983f897f7134c9db91c923292cee4d889b30a5226da111c09f04461c8c3988bfb0d92177c2a285431ff63e5412b80190a25088e5aa8b3b0446084406a811c967715042a38b3a988331041aa8351134531064ba835314552fee2cc8bfa983700ec0b34bfb8af2166c9034735969a1be45a5463f8b721782055caf127ca26da04fc0ab04b218fc0558cb9013e133c85791d28c7f1ae40734297a452110204fc0ab23fa02ac3618c1b0e6a1cac39185410a86151c04f84bf09622fec22384490c7e1c1414b80d3129a333465f8ca5246a332a5fdc211043207cc395872318e5027e04f86c30156306c582814d099a3f846208bfa98e71c1414b4c4198621644620842787e6204c44688170f460c3c32788930cf6072c3788296813f1b0c61880ab04b2027c60d8c8f1666163c029829123a62c149fb802f188e093c187812f0c9e3fe41f180710a86151c3b0875f0f7a228c04a85e3084e11046394c1b84b21adc0734b5f80fe27169008158937f14a44e248a5806e3fba2bdc0370af6057a14bc5410a86113c14b852b0a52282a323c109218d15ae217800f275d07ee33d856f1df102ae0fd829f053a26fc60d80ab160a474c2668fe1181231045fd88a516bd02ae0fd829f053a15ac4df8c1b19820144618828301560404323858d23c63022323cced1916163c8f140ab8e4607ec14f8735053a26fc5828c1b198200bc0558641279102ae39a87230c8e088c10881250a82151c22580ab0bc625346668c7919961be478b4cc1a3a613347f08b05169a2ccc5948037061e193c9b88b4a98374ec411185410422151c6608449024a306a660c2230a8208442a3811d1677125c60d49bf83f60a7c58291d318620a7414182230a82084410c85430a8e26fc16381f3023a1a148cf84bd2762125c4a6896f16760644660519fa33e2ccc769880f0eca2ccc0388fb2a33f01c48ee8c0898d33b4c60449bf937e07ec14e8211053e474c35d872307b608640fa8b050e6a1cac2a085450a86151c4b78c69233e0e1c1c4866106c20bfc15b801f21d2460620d83ec98d32cbc0c88c6883f715142a1918123a607ec2d08f9504ae006435d851283f707ec398821f2302474c8d893f78a8a150c9018f950999306e4a68c1aa7cb13dc5734cc79e3e00dc66341fb83f64606857859d0a8a150c7ca82570032)) (q (ReplayFast.packedGroup 6 0x1fcc9424f31a3d6427479847f396aa1fca7c6cf8d04ad513e4e18a3d073e28aa5f7c02303862fbaa26c7530d8d50361b183b4a0ef2bc45038acd281a281c83b8ac0a897177c91e4fc5856e3f141c3445b88b61332a24ced709dd511e88a86b91f9d48f63a6923d0c82186400d83eea123277c549839f154936763a6909122da48f46ce88b30035511608d81150449426684c873aa883445435f543f8ea648f2a1dc74d0e1550d630f930886fb0df417e543386fa2d12830c17120c1404e7b790129e1b03ac786542f8cc23f4aa15c43d0b11507612c827b162f002458b541b977a0594a0a444f889e2f64505852b15d94d569aa8503096e4fbaa0cca3d147214bc4e15417a25a1482a0ac213016e3b529e3c035278e3f22a08c02301663f82a03c389037e31541c25367878a3b540148225028a0d028d9c0eb23653db64e18975147a28845e68a38823f034c11e8f6d25be411c08f80ed966603b27f0cb1d1fc11a6e34d93670b1143b62c890ed07e54fde1e18224a7a7006c3834427884e1b1a40ec28910394f26059912d088112b601784aca5f74bec72c53b98a0610620dac3e303694ed651583eb14714ec65108a2b068a289a7dac0711f6a0892933d3d324cd4ebe7088d07051236929d2c5910b1a388a853d0a71fcd4bee97d8d12a72b26dc4d18969181626c2677c69d06791a8667786a0a6e71a741a04d2b967a34aa9b2c38b0dce33f250acb3d0cce132a076c0ed211d283e50a852f0a52283a9afc72f0e421b22990c49127494b8e37386eb22c14b6e57b8b049927324c747ce8f03223482958c6e707154a4e3939292a52b44343624a658a5e29927efcfdf0d8e1a6414052938bf61a728ffc6ed23fd206e042881aa4cb1d34320525b8d2a0a026dcc5ad0b5636e292cd21f1669495e0df822502820e2a877c01d21dd494621b87c686670ccc62a52358ea64a4a919c20f04420472792cf251e3148ae1b19078971f1d5c5c74339847a07ca199c33906660a92914c1911a45489e08c81130449487e393837d0679481e02f827ea3fb4e4c43e51ed9456456451c51e586ca4fe28e9c74b1669474630f83c70ea6443439d51c9962e09fa84cd0990d3e16228e2caa5136e0d2455e4f2b803e3caa699c235125134ae33384cc9a4b006c9444cfd8dd6162267acd2519fa064c6954cef9a6633bc0c98cf499e71d2c7c146a19a6633ca34ec6a10d3a16228d8d12d0a49469e3138623233f43a41f751358bea1cea893c6a90d6a1cea807c64f201d43be011818096532ca40f781eb1fc115162a28acca1c31abc360873aa04719a43774d9795660d244d14cfb99f6065c6cb44e78836408c2738f410449436e76390a7016d424639287370c8141e688686c687af0f5c1ec820d2121367694491709a4b065c0c78d9c99f733ec0c98d249b2f063c6cb4e7d9a3e4b8c73e50278e961c1a0f3c74903cd3fe628190cc9fdf1c9c38e86c69fc7064499083e9102e00343bf8bde9ef306444058f7901012ee602e936b17713f860c082249f8b0be42c44fb589ce106a7c6c01918a9207602885ad10393e1e09e80289e371be437f8e149e1f015c92c4f079f6a475a77dd2231dcf0bf40bb94429dbf3d9c3824c6f88fa31ba676c0b304493366896852299af0adc2fd4ccd8dd2147a5e8c05917a2022a665c71f0e5e1912660c3671e7932fe0ee86ff13d507260e4822499773a2c0ed8d5a994b37ec0ed8d3c994300cc04e85e9234d327e1508f949927364425c8e8a991f15bc2f184a30a12110224fc819107210bc007849e98df177c634c8d91299318e42484f898c31ccc39286c898bf1a5c93a4c139be2368c6ff824b0b62304a62dd0e91419304e7008c131bf531665638483159d28d651a8a3909ee25d262bd1d727761e0262ac66505fd14762fa844088b7147422d4c53a7262c12627c937090228ca4a3c94709022ad2623d2db1291310e4ab8adf09022bc2618c6e90a4930a601991e4875b0f0c1d6873a982737cc2b58df682bf04c40ed803312be1e640af49bd8c9a14da437c033137915ce79e8715240515ae2c985e907ca142c326886f0ae6209c41e856a981b1cec38283c30769302621d852097ff2a8c54d847f15412f66297852914092f4e0e181bf00512f4606a9286978b1b2434982fe906320c46484bb781ee03b424b4baf8bbe495c8b842bb8576070c83c4bad86f23cf25d3c1490cd6339a5d0c64d0941191e0188646973f00cc0ed8f1a9737163c76f4893a2aa05dc25747cf91261f3c6264b97807619225c7c69924b5068e116835303452e3624788d8970b0894854864896eb0d8c3ad407180e22eda5b4c07124c916ee03885ba96c701c4813449580e212525a8c07126c92d3603890e08c0b01c43024b4b80e2494234dc0710d352d160388b448ccf01c43334b3d80e24d7a59cc07125612cd60389372966701c45ba4b2f80e2304a367c0710d9d19960388664965301c48934b1f80e244d2054c0710151050e0388142963b01c47c648b380e222ca58bc0711f891afe03886be960b01c47c34afb80e23c3a324c0710c912a660388f068e7701c439d422580e2089254ac23d21b5283688686c8923f01c40f48648800b003c00280c28e6b1d5428293948e6318cc796472b873e213a391c57f0af21782179c65905e5151e0d594068a8b2b2427b89a28a87) (ReplayFast.packedGroup 6 0x4da462752158bbe1adc0a050fd9c2a384c37c8e0e9a57140c69590fca3ef0c844c451259a0a180c6df5091a55242427d1c03523e9362e01a8ccb8bd647d2623cc4715992cf610d9414944f083489281f2937f0c3418b8d8a83d3058c0f4807100511d6629789be8beb084c10a80688283050410ed16d23e5035e06b80cd20bd05060a08759091e15620a0d43f0bea08743a9814128424d7c6654141843a176c0a08fd30cc20cec1a341418d4a289c61185db287e1d4c5b183ad1ea2316c59e833b288605049e64b3d868e0872513c21d0ea6289c31e8b3d2842332e59a8346967b087459e8a3523f20d1a59eca270c7a1a941d6821d0bb650fc3a98f5b16c63ec47a88c5b00324f341a34a278bb647da10ed43f043a17d659e863d0bea289a59ec5db287e1d4c79f8ccb0c8a3c04946942f0d91289e3a994210d922cd490d8fa304f517d631e825900121d4c3528b69167a0eb490a910928de405c10d9245278908766fc87530bea28d434b86c923f228842ed91f70c7a08741d682fd144e28a41728dd88beb176ca1f8dff1efe3ec47ca802b1bde17d48fbd43f0ea6527c32245f58c7a133c7ad85db0ea618b457d8c5b0bea47dc6f9549f8c32316aa4ec0431f61521e0b190b09f470acc90a40259f46521c012549b8bee1bbaa4ad36b292952668f882fea92f130c2294c4f989e28e2315c73b165e18aa012cdf9004a3602a4ad1f908322efc2df833ea42b16e490a5439a87213f2a49c59d0c7d521e0cb819319f151e62cd863e8cfb4a347804677806201ea2f9c5f30bee2bea2b2c67d0aca19da900d20102b547762d691dca8df413400f93cca8a31f0c03187ea869f51bc8664347869e0d1ca28546f9e321f0c27584ed0b82018a810c61320414c9e2cd9326a8a325d41a48a26868f0d541a38996869f29f44c7834f1441508e8f88300a83331547a4813d099111ce5938472a5534aa456883a113ed4b2635a8b3d25914aa61ce92a8a66f2b445668529159544665718ae70a522b8257ed29b02ae45024aed2e7073645024add177266e2a924acd119212511fe4ae847f12b6120c57e447f88fe12144ac53f7a57e00a2491c47f12454b263779126a243448482951a7a34e37f27b6ca351ed900ee04880d5007544b637092c88a4f44b429353cf8dd2148a9b3c6331cc54c663198d86a5271ccc39286c4960f3914a3c8e5a95ff1cbc949495d92ba2c1c2408afea55735d470a830f1bb548266be83171c9947c60a09450a34f18cc6ff47cf9aea380c70a87cf1bb5462630d85c4a273469c9f44b1d8eaa4f3a511c3650eaa1a643624581943e4564511450f954a2a1c05889de86f70ebc0fc408f84ee0fb201dd13916aa0dec98c8c1b2906024408d803b011e143c2c084b5098212fc7f7918917862c740f5848d08a62c7e91282c88b03521c287c37b2632306ca418091023600ec047850f07822c740f594228a1f0dec98c8c1b2906024408a811b0076023c02c8b1f06ca1a6428791f086f73e541bd445b943e0fac511437ba30e2d54a4193f72632024401e9033011e48242bc805906f60bfc22d935120ba51bc2c093b0a0bb523c82e445ba90600f40478059241240cc24693190a06046c08a94190d5e1b041b283c107b60ebc7f082c103924214955845a86f7046c08a83c50d324d9c1bd944486ff3614734830f1bcd0dee1bd830106fe0b22a48c7151e794fde8c384ce828b05140a093f705f9523e6b98e01061e37623cbc7970c6d52368dc8d7a83930f041ea83a50391522e8168dbe87af0b041eb54898e961b1aa43c03d1f6240cc2d086caa26b17c489a519f8be218948cf5485862e39a2a41cf9508a952062f885f521c15196a32947f806e00d4696547d8bd63c1aa3dc1571b0551e63198e5ca8ef43a49445475a8b23104a308a92a8e7474c1b251c9966a4722056c47508e644ac106821b01591ed63ab869925851a6e3d287b48c7718ec34d4d9b841a11ea6b5ce9d1ad607646cd54718e964a528d4d1a9225551be7108e691b0a31246f34581850e36846d38d6d0b0236daa34d469059151b6393871d0d8951a6a3491d4a8d71cbc394866d164d51a60e392248bf317e422944ab895633328a0d141140d417669e8e011bde41746ec54679f5e0b7aa32cd41006635da48cc48d12311a7634e905e884344c42e18420a8331fcc04853c39c1a397c18b8d80a5870d7c9614a0f8a92283a1d6c75307591cc62c6873089b70c5426d4c49861e312291fc4f72785036624580d886d30c341b44c51845a31423e7c0370f9d482e2bb920aa05b00d491f450f808a143a7add41917f90df6334837c981308bc7ad41c5838a302215dc0f505753df6241902c82f305e47be4b1784b22c5a216c58d085946fe11591be88bf120c22f516f805e45ba7f2c5971fc9431e01890c698a314ec62846038bd6180a051c24d0145175614585d49f8b06fc7e24dcd9cba38746e683fb1a95518e361833ea6cf47c49b3546186ae263aa2ed04d002a3ec24f8c9f128b9517e76a833ca8bb45dc568545b9346055c4fb450f8a1e491aa2ccc4114414a9e16092a6a8af0ad41c54d9d8bbe36724ccd45713220d144cc5457869a0d4c5405455a3260d141a98996a8a72ae44d9834d1599349630c861b1a493f167e28388a8a30514112541980120a145915285a83228e44278a2a8fe7))) (q (q (ReplayFast.packedGroup 6 0x373a614c64d18513c368a58f0ca00314742294f0d899e420c14892db076a094c16084cd0a060d847a492a727c247fc9b292b10e5212bc80083ec956f12347868175956e26bc0ba899684cb16b413252db8522094c35786c11f064d3c57b92c10dbe34ac800c023200114767c1851d0e094b0657b83ed25b516ee2dd841ea50b4e9c960839b250953ce0288ed0a9e30a4416182d8a9df0a2c6f750278dc6409aa5dcd85297633e2a76c09d085d53ae37d94df8bd622d22d8c5b10ad53ad657892e515a13ac650392e513ed13ce73a84f29d5f537c68b4ead9d6a3ac475785931d593ac62c6858f1d6153a66838da500a253a2960d2c113ed53a67018d07253e384245ac59311693c36a0492e515662b445638a5f159627dc1de8f0ca8132b3456d8a6d140e2ba4a748af0a7274e4c8b350b9a17231f23b5c5970ed5146ea048a20852f1ae42674147828e02cc28d8296812745a404954e981d63142065c0cb228d3ade2c98eb68a6b076c29a51e9a3d20472699ca9f0a56277a379c62f0de5269e4968d32929724b44d382311295539e7128dc31bba0da4711414b8436052c94654e59b4236d46db83691b3d538e0218256a9c30a2473449a7925a34cc4d352af8e821552532ca65255d537e6808d071a320da468144a9804612a4a2454dd84d243daa6dc59107e553666968d53061e34eaa55c22703e625b2699c2391a653156a558c54a9af36dc6b6830f1b4153566c18de5061e3992a69ce411cca142c72b54d183d6059aa67d017240e0b6aa66cd0902123502a65c2891b5950ce67882891a6d2496492896695eb14e429e853f15e93e5e7cb83b49f8b3b5c3f54bfb9b4a2fec7024ea580463f1415f432f82de0cba74cc73b0b8a1ba2739cea51ce63a8c74c8bfb1b754906a598e46a47f1d1491f4cdda482337250fca1d144a0e4c50f541b967a510a48fc217123d0dee06e837a811f189c04753d38e3a4f4a454c7551151139e02e84e682e71d140b943338e3e0cca77dc6611df5460e10d941aa1b7021c86d45cd8b1e17327c6d1831f194ee62db93b8a4571d5c9154c6988fa31a248fc209123d400e1f19002a7a71ca4a19460f8e964f4a306c60d0c1e1ef2a64c88d0ac93b5e109821b1dad34bea6381df03ba34ba7d2c09b23463e941544d6b82ca058c01440ff81fe35aaa63cd8f1cfe076c6ab54c5967a0cf2633cc6729833ebc16e50b9a172203273ac71f1ce9490601a9240a97f2c5c19f4e6da98252fa6c6cd8d1cd94b5e38f92d69bb337b4700830d1bb1530e138833ea98353046c483111c29530618983151ae952fe6f68e01062e35caa5ed1f105f51a6e3a383d3117e200c102869a837306e405b5133a2662a8a457cdcf115e38ea501ca07140613dc4b454b5a96a352aa5dc2891ad952e669f8d751c0e383c0af8e0aa64b1f0c3879324a96f4a3459387c6a96b06446784de18c9a193c6f04d319ade371c69c8dcb02be373a07fcd3101fd52ce68981091a9942c613590b0a6934d2472654b180323bde673857f1ded49c634b9270a95f16b45b0c59116c152b69468478a9570f0c17d54a9894e132aa53c2b1290d4946014928d24a1529614e803aa94749f44f854a1898a4b1c257549f8eaa412a951c4cd0a0215ca07cd01501f141667759059290d3e0668c830d1a0503e6951936b0aea03e20f6cf811a1107a60f681e8a933473c68040ada3aa02b2698c1dd03be34c2963d2c7099d4806900807ea81328f4a048a38a90f319c16c546f9a0e38446d2828926555156848895b285f090488552958a0e4a52862d0c518f94c2e26784c5027e3e7a94ac75525293ee68488fb912b5429e122930a912715fc9018892a0f7420c853907aa82b002c863540782ca521a9e6c729206d49f6020927d249604ec1c153a7950e2a4c1c889dea6d3433478c91c09fb32a945498aa11fb2277a951d01526d63bac95182d89e9701148e68f4a9ee70a447b9532b9c22341c70191dd1b4948269048e088ee71dcc65452c5a40a3e7c09c834083e308340f850a782c605948534f4b85b63bac16c872f0e52319c09e8f4aa2e73694683916b1c0526868b989a1258a282a4d0c3a1072a2b124cdcacf15e60e7c504438f93360e3c1ce89a0a64b44c413c930900be11ea961cec51e92131a948c9371476121451c528d81ee4c92942c38f13e541961189064a26725042428aa09daf02dc76b4669a2063b243349132a437255c579848315bd48564c589950726263231dc2590f860024278871f0c75464e0de8520a1330efc9d342fda1320bf49488b50a1330e24a0382152522526273ac7270e5e1ccc84c4145828a0bfa6ccd44f250936366cc8315061236326cccd99060e39d2892cda725b2385a383cf670e0d22a634b88a89f9f163c25641419f9e49ac0a04fcf8282123c22a8f098bbe527274bd43f1d2d0506a1f81410ea63a5e8b686c71d2719046cbc61921d1266697289989a4b464ca2a8d96989f34943674b0588461c3a1c0ce931d2e1bf474843478702526a0a0c141078a0cec34c944302ee0d1c31e92150ea64b0c2ef9475160a313a1a3c753075a2d120a0c5df02820f041a58bfc8283177c1a38141160b37bc6ff862d058244920a0c5df02821aac3ad834b242a176c2eb87531bda313c31e83ad160a256a627cdff1c0237b437d8d050fe637d49958f091f9e) (ReplayFast.packedGroup 6 0x157c1f38449259e28c2066c125008203340f48e0f1c0a2fb41f18bf511310da6261932a84430b1c11080dd240a3e7c09c83691bda4f146924369858e0b0c93e868513e109fe2ca90a484430374163827f0442376c1638e150c9e37b41848e130b260b0c6e08f9f01ce04fc7058369097e383c7018f1b236a19ea1b4ce151bda383480786cb02f2134c8cb8e0484ff088416182c704fe27d493e427f858e1c3423f41119ff60b0c16394e30af21084764827f19da1c345ee836506960e046ec8111152109fea71857908423b242c585751f2a3f0c7fd82c3058e3e7c073813f04fe0da42afce111c2638546e08e031c1636941f985ad0abd0da601d8eaf29ce53941b48c1785124772210c2c71ee23fec1638c170e1a108260bc69901ba4b12210cf951f8600ec7fd82c3058e03747cf94a3027e05e42108d071c22384c70a8dc11c0638147058c7d0b56157e14c880c86d3379c7338dd106d239a223fc0dd13e10a8e6ec8305062637aa12fc7530d91088609e80dd1f3d049616380b9024a097c161822117f230045ea83691869088673f8c3c824b0a8c23f8221041e1124092447f8abe3a1473f8447187a1cb439b82210e4a1c142248c35182e1f1c61286f908fd0a8e6308e7f0e6e0884392820f0e6612fc36284490546111c8f487c718de305a630ce7f097e31822afc725041e11242af4e858e6e1c943208e8500823ec2742c7370e4a19142248e729cff3fec73f829f1d070f141e08d2517f939fe0048ffb05060b0c1e28ec5049630b45fc8bd5186a16b42c685eb097630741f386598cb2435a698c5eb1a611efe1f6858887030e047428e7f0df23a0a36cc2890f7e32a2177c6d905de432a557c2b105ae1cbc128905e92872abc3f98942a34b07747f84fdd9b6a367c69b902d1b4d37766ee8d77061e389279bc0dd08a93cb604e91a499db06ec3348382978b3b145e2497382765342491c7f3124625ca33dc5970cf528c62f58f371e5928be09e8fdd220528b68f88a2d27ee508a516d1f1066e33b40144923946228bc5168235124542b636b87410a524d8482948ada15a22b29d3cf9d27f24722910cf1f062a53244094b3d967a2bfc19f513f871a0b2231fc2950c7d402e1839220998f402c0ac4843862a331a14dc29b007513864218207227e13828c7c367231d4cce34c9488a42f485c03c438782120e1a990c29f1f6142e60c888a49dc7026c7718785110a4684063839916f1428614e80109ce31b5c1cc94048e17398468990b91c590ece06e870b26660ecc939410b82163652385c70b076642849fe4d939b1a26fe4df8e711b254c361d988cc81af1a6406b8ec12885499694c92648e0f1d2c2ec85dd0e0d1c2e38593329ecf04349a9894a925b24b41e9470b8b324c341d9874b0bb23d9c385531d816a114a986c3b301ba4ccc7fd81f89ce70a7c739467f8cfe44da970d11526614b0638292270dbe1b748b052b18912489293bd30d1e5d48ee6ff8d3d291637ba913cfef0e0942768d1909d16f148067c28496831715e42ba818a993718cc64d50d19e9245a4868429987ce0a628c0c9f120ee213ca074c5998b225228afc3631b3944f61ab83d2a24300ec6884247848e3e1283dc03b0241049601d81249ec300ec7b0491f8226247c913462ba26a18aa817c5eb05553f6e1a98fda9fcf0d5489e48bd917a325274cd2e11fad157625292770aba1c9c8174e73852a0a840a04d318dfe181a55bc41109e11abe01792008a3b147468a414b842a052a1dec3bd07722aca075cadb01d629b228ec1911b090046008851d01aa41ea008c011215e0354090848d0022039c7cf8179083604fc06a9083240a0a4428e93bf22962adc221930b0d821abca4084410a461ca41298e98956f420c3868d311852148455b89f1089e39ca28ec51d01aa03b228ec011215e0044859848d277e03547f3874b0a3a30a48fe4fe7a2960044859848d01aa420c07383b50522094c7cf920505824a9c0bc93650e5246021aec35d132208cc54b4eb7a4762b5a076d147210608f40768fe69a63124422a84bf264130a625f8452848b09148af4011853e004257ed121257927fe3f98afc903b2b3c5048aeb18162bca1c3c63310390d7611a823b1319004606a801120f6420c0908c290e1a065475b89ff099234c4121835d07b63d2438e83869a6334c426449ffa0f61c340ca812108863adc248847d21060d0c27a84b10a42452c4ff509f8dfa3c6c73549ffa6460fac53289ff1e1b398c37d8e649d6f383c7098f1b141534c62d1804913e20b2422182b709622adc7a485732156435420b8c1e868f19941a3873a9853452c6144387870e2682614c0110e1a41ec080828305224244a744ab7a8da0e1a008d0830672452c0084093861e3ada008c2911e1a0b04841812106c24ac42588443213e048484192b1088612343608503096213d416081011b96024c20c8b390b4a0df400886f1076a0d9c55b947d1a6235bc6ea830f1b792ade6148e6281270b0484285a3071a11f425885070d5e024c9608ab6a5631324a368f49269e4a9a84fcd511aa635346a28d391a924b6c37c882b8a1620aa6e5c02d006633e2008d2b1002235446a98d371a8a3524125856a802330a496d909f1b8e372c6ea85e900214b6e2c9858d1cd130a672a8dd31b0e39ac6148e3ea56339846a68e63263a)) (q (ReplayFast.packedGroup 6 0x2c8c39687370e4a1ccc1e08009058e0b0461a8b5b17aa00b46128c0d0df2072c84e4009831a04945fe83290e5a0f0c39283c11802002438489f0801300241078217252612fc0fa418d824a2ff419494a5164600241e187330782063460084bd0986308c5c3819110fa0e3a0c6c18d058e00240928bfd1f2a0ca41e1820f042e1ccc26181f310fa50320c6c1250d762ff2004c0091d0504961e283c11a490026a528009024a16b46028493164504960ea818d185a2f541e383c323aa303c6008c05001209840928b5b006a02741b881cb018e1e043c5812711162fc41948bf917fa30d419083050bd23be41788c3d097630721b8c261215e3004130800917fa2fc45968bf884c32d541948bfd170e2c8c7ad818f00122c8c0288c0504fe30d20eacc35054e06340ea8125059107560ea8329185907560c683c3078a0f046168b8718022ff45aa831103aa2c8c5fc818f069646ac383838e83ab30046028595025e4694612418d84c22e1c616838d001209641e2867501722ac40c681d517f20ca45fe8b55060e0c8459181411506042449f41d5980a0f0c1e091b718ea307461e81310b2e3c7c409888d03aa3fc48c892f883ab0c541948bfc831b19d405c8ab1170e30141e08c3503aa06348db8c1d08ba46b4499418d97f22e1c00483c506522ff4183818d23ed0ca614f918a84c304946168b5b17e22fe4558838d180a00241e283c10b3a42bc7bf8c3516aa2ff41608e730b2a2c8c1908bd50136191c1308a7b0dee24fa130c009024a30b45ad8c350b3a3dfc1418bf117f242bc5fe832105822f545aa8b2300a20984602859507c217ac194809b0c8e39cc01a8b0b071a3bb408383b706e23092130c26118b93bb678382e718ad2ac65aa92328def08dc54143b7878a0f0455d437180120b3412583c3076e0f141e08e9915620dc41738f030ebe1bdc7764a83878a0f1c1e08a4514f63a64541467d8b7219f25afc3092319210e0c78842938b12f42d19243197212dc2618e5d1f2a0a0c6c38d171b6a398c4e28e5500a20b1c0988b5f03b6354293ecd510212392a92dce7528912d7e017819116bd477618b91dc9dd317bc3e58ee916f93ef60288fbd17bd271668b8d871c2636d47318e5d1caa00bc02881dd03222f7c09889c4a4af461400c9222a42b258c4e080771261481ea7182c8a3d301449bc8fbd9f7a465a8eec6fd13d546d68da829f1f2a388a8dacb551a2e1b0c8da86b91cd546d68f491dd236a165c72e8191141d47a614f949d1aa147768578d86a36b42bc6c3829f293a35440ed8e6298d7165c635519785122e6a5f2cbe507ed460601b876a8f870a443e15141817601b4009513d889e460287ec45508a6122c91250cb9a0e064470641fb8df6164c0fd50c7a75e53a23b5c76b1899428e9b18934a0db014414491e2968f184c169437d86c20df487047c1807633e22b5cf95097a362464f8d85096235fc6c18283052635b412585ad1b0e163c326856b17da35ec44d84430eca2d1c6be41cd8136165432383e10bd607540e6802d1e2e47d445390c70e7e2034081882518ba184c31c8895040e04ac02793ba84c31f041305043806246f2768c23322792ade1e192568953006425444ab8afe12aa054c12501511e4e3a78f82874f0e9c3c9469f8d3e2ada2aec5010ab9269e0e194569297252c2a489a69a571cb49e949199a56133a0b9c23902e507261d781c886671cbc199419f86aa067a255c5790955137e2ca92fd1da103660de906d208610cc58980d915e61ca48c981ff15de432c3a0891909321294851895515ca11ec11c840109be26d2865c1bd08fa3a144a6904308661ca40ff93a321470834835928c923310cc48c509f86c24ffa826c01b269d407e42f8f6f10d60efc3db82d302d2428a807c42320893ede342934e9e1b525460f4ebb8fbe420a75bc7550d9a2c7492d4d999b3a45c4a2586bb15ed362e14494331b3e362c6d34d919f7a2f7a494c229045608b44944d8f80220d926afcaa11f9a2a4a697cebb0b1209c417f4bff9a5e531c6af81d91b2127fe8b491d5282d2576a3a8d988d4703c4a3341a383461a5c3f9847d00762d54a528eb7152a2ffc4ff8f0d0d46035463f81a32296109c0bc8be312ba1c743a58f9f05fe4a9c6c74f1b81e209b275bc0d508fa115273fc4ef09da16fc20e46a38076035423e928703461a8c95941a3834600ec3f98f0d17fd068e3f981a31d0a45020d1c7f31cfe4b9c035929b1d6e05c40d18bfe9e1b1fcc94d835322964b9a742c47d152939fe8a5803a834708cc1cd901f0345381668a81091c9137664d992cb125531be5668485159d318637c909c94633e749fc85fa941f00cc79788170f46283c66e4a1180664f040ec8a0f801e056231fc59d0c7d19ee2c8867a93eb002c8f146d98516065c7df467ba82a478a334c2930075162e208939a871f0e3c90a455f842a08340f9433d84360cf4903447f8e522f0c5dd4421a09a05021f1ca0f14210e062278dfa86d343f484f8f0c84430a747db41e99bb638541848dec819b0b1c0888901019a0b0c16380dd119a528a066c11104420a7414890af05860b1c7098e111b4a341c2c680cd240a07a418f866883d338442d686d8819b08841638ddb215e0b1c7088111052236942d68e130b1a0b0c6e0824d053a0a0c1b48e150c9e03347cf813f1c16) (q (ReplayFast.packedGroup 6 0x30fc2cb8b97193a2ec466a8071104632da038c4e508c6106c57a81470aae01c25d8cc3f271e20f440993a0972f2e5c6748c3f274220343b0840916aa2d225cbc03516c630fa5c3c53d0a7213e490c94da96b714f429c8b5a970b14ec29c938296e714ec29c930f27412da625c8b1090f7165c6268f7b101e15a443d4b63989a101e79c840696b72dcc6264b5183964812204c53f0a7a10225a6cfe91e8e0d923d4c7f315764bd4a2946f38c6243947ea864f0f521ef42d486f2968b365494b8b08967308dc99a4b3380ba52b2490c5c70009224e0df92848e471a1439144198836106400f922322a91d3e13b91548e73123c57b93ec8e471d3c38287231242168c76f86df0e720d942ec92948e731b7c3a790790bb23e52391c5a30e9e2e342838eb323fa427c1058f830e0a3b7c2dc85b70e4615b43719155248e224c39c40098012363a1bec00906f92cbe0049410945b00245164b2d8012428248fc009123d2ca600493a68023002400845bb801216ea076c00901d90d1e0048346964b0024a5e491980122462591c00925912c86004942296370024a0c4b1780122d8a2f9c0090be52c2e00491f095f7002489a4ab180124722557c00928812a660049444950700247f04a7b80123ed250ac00914290cce0048332941f0024594493f8012449a499c00921c124a60048c5289cf0024273492580122e12486c009172d01c60048070892b002424a48b380122d42456c009169918160048604914b00245a246678012199a43ec009167121b60048b328ccb002433241438012050a3b7c00911651afe00486be8ecf002457d46498012192239dc00915311cde004873a844b00241124733890a4b92398c3b51ae91cb688884a526211cae03b89a288433ec47ca801508411c9600482d716d11c3e02990a48e1310cc387462b80121af431547079a2e063c6c346f786160c346c444df8322137a249c017092506fe07881be8cef434c1348aaf27d1177636685dd18b519d617287ac8af74a9c16444938046529a22ed0b121f50f1e297872a878b140c34b9110859b4eec9ae426b82e21d2427b8bd684bb00245978b17054907ee7db86850dc21b74a50411186ce3eaa04bc26b13e1003e18f8f48800b0a0c01d8283012e3e547cc8005001e353c16382c30086399c9d78dd1230a17ac1e286fb022222d4a5d400f800a399c00793af012e0a0c7ca8f990b2a0fdc40b881310221e8c3c5888d110a07eca5d8ffb08ba0f120fdca1103b22c6a007c0051b66025c1418f951f32399c1fb8811110a205c3c5880d104a1654028824b185630bc01883e10582374479d83fb0bd631746658b7927760d9c36b82cd04ba1cfc0948f030f7a194c32583011bcd001604b82831f2a3e64144859118fa203440b8813102220943c5888d110a003ca5d8ffb1b6a0f140fd943308ba4ebc16083c71b3e3f746c5800524be3cec1fd8c5d16f218c40838f5f1fa9117637d8ef9050f15bc33941fb8506003c08894ba801f025c1418f951f320a2414383c5001e34dc1638db5275e1bec18b9028801f0a1c1e2809705063e547cc8c7d102e1e2c3bf880d051211749d78db5001e01dc22c8da1078e04c40fd8bad1e7a21b46cf400f878e00c4007800d0182053c33b445d98fa205c3c5859100620c5c0ec857b114a003c3b74287812e0a0c7ca8f9918fa205c3c5880d0b220a242d094e328660a1c6d68131078e4ebc0ec8b1b07d10f1e01883e10582367c9dd806f23ad0a1e04b82830b42538ca198f951f32164414484b325ee06446d8826783b6283a0fdd4cb1ca5025e68b8d15050633fc143930703f634648c28043286600ac7fd94bb1f2a34242c883f7101a205c40888250f16221404b93af0582340481683fb199631748eb8b790e6208ac0ed86d71f36038c789409785063e5468483f7102e1e2c3d1880d1dca20448c28043005600642c885ad164a2c840ec8ee314224f0400182310016003c04b80991fe20c2c6818ec3063e099c1e385e505a21f643ca8207021e061435d8bb0878f16447d18c9b20ce502a0fdc66f078e52ec1418f951a12345c0fd8cf105860b1c68094eb275d07ee1418cff1a2a345c7ca8d0907c216b41fb880d10262044446888508ba2fd468082c1275e0c5c0fd445d8506345c7ca8d0907ee2034409888d1022221422e8d0f0ade193c77c8d03275e3cf4160836707f634021e3c2831a2a3e5468483c51a2e0444a1983f7102222141e3856f1172344a22ecd150b1e33fc2d6864d0532340416093af0df619ca1e3c28319fe34547ca8d09006a0f842c785ad04963f248769129121a20321e2cd1929c236da1e1c2b500510f06148818b04ad0a8e855826f05450ede2c482bf0dce3a921c1c04724950bf61e49090837f0abc16e8729037d0aee157905885470adc15a869c84d70abc1c18215115906fe15782bb071206fc128826b0051070e0e189f1071a0a8c16441c393e20e34a4e80db00121ca41518389038606fc10483850e421cbc014826b05fa0a7c5da426b84d6521a151c2af056e4c520f4c2a303d10dc672485ab1c510ca668b8e671cd639547e78d8685e334146fe8da320da37ba130c00921420a9210bc0e326a5083e04e85e921b907d60c781db02b507561f2809d0ecd0636221847a824b24a44998924801304945fe8329185a063461e858f294a) (ReplayFast.packedGroup 6 0x1a5c2dd44178b7e105c2548028908f015c23d4823a4161a723dccc31089d1ede0c992288f27257c3c091b88ee310e466645578aae092238dc4890ab111ce21a84728dfb076c6be46f39db64d3201cc0390de51a0e01c901e839b00e40e644e18072138233fc0392131192601c88748abb00e4447453f80723c0a29ec03927b114ee01c88aa8a7300e48bc453580721ee2298c03921b1081e01c820689f700e43b844f380721eda276c0390e3513ae01c88b0886300e443844119f0e517a207c74b258110262d690be82473cb478240f38242048c07981a2880f16ac6d4429b9d9a280208cce7f083502263a986830cfd01c62db8c5f21d500e601c8071183230dc04484451712304401b84fa81d34ae45ef4039980e03a4038844900e2330c29f8447007233246519385245903a65c48089819a01c201cc03900e2112408c407189d601c414d8411081e13aa038cb5d011214ec29c84ed080e10240ed853310a2215c41c881327020fdc0748411193a01c466a440989d61044074843101122e5423192d509e62e0458c8c17175214048754407886200e420384090d6e2ea2204cb5d011200d429d8539081113ce20884eb01d2118c28091fa89db10c45d2808916ba00e42598cd1270220f440983f719c5101e044859116ba00d42038f2e81d32d740748b6f103220347e4808881d310c40448b5d0a7614e46578b9903b614cc42b80e889d714ec29c8ae909d614fc208848b26f513ae27584110a7e14e42468ada89d702241f88411092e10cc229429b82260a6a218c039292e104401c853b0a7212ec260843109e614c423184eb09da1c9c109852315d114c6208803909761304218937d09e714fc29d84e508c62b64089c55d0e3e044a272c4eb25ae13b2218c4310537104429f853d053510c629d853d0a722bd42198b00882302241f884548813076c29988572471044e38e872c8113044c29f853d0a720224571829b89122b5a0a3c1bd048207ca044c089028e2e445ae840905363202204c147022614fc29c840908222b6c214c46308a5104608980890851102608980890a7e14ec208824103e606f4204441181122ef401c853f0a7614e45748adb275206f42d0843f0afa1a7c25984f2828f044c04480390a7e14ec29e85390b3e051c221843115d22b6c57193a9037a10fc59381f30822366a218c147085309040f981bd081f14fc29d840989122b620a3cb5d088600e429e8539028e2e6425e8b6f1746318c4144147888600e425b814703b633446578eef2701044e0448b5d18ee2c440898cc30537076c0a3c53f0a7614e45008a0716262812089ccc303962c440a388510225051e01c88392702046625b8cbc822714ec29c85328113301c2618039828e02245bb814701122dfc01c84e5187e4dfc2218b6a811300e422484e48073022401c8031108e1394222811319c613ec6574113987e165c797881310ae203440c853b0a72208c2988cb70dfa10c463682c517e502262728147011230fa01cc4e5028e30fc01c808996ca3224640937f088a31c201cc0890072044c0668ba48227338c272803709f6214a01cc089187e046401b8823169230fc01b882302261024674829b179e00e42148c9d10b2103a214c1132119102601c8c3f006e208c5b1908d193904660448119019a2eaa08ccc3f0b2e4e3442b9386811330fc08984e5028e2dfc5bb8b15167e4e344238851006e1d8440c842916d602245a9840f169e2d9c5c3910116f5044e20481130a6a046406a814716fe30fc59f8b4f028e2c545aa8b8716f50466272814716ee045c5a14113881213940a3806b0f262d945c881190226010484486488f271e4c01884e5187e211c27d882310a7111465748238b2e208a3c9c031187e2eac3c98b5b19bd1e4e3c984b519a91e4e61f80312021102642987930812301a42ccf391e3d10260178c3f0b2e14ec797880d0ec220e42048f15186e30fc2cb8f2f1026215c27284fb271a33446578c9700e2336a429c4e50a6a00dc4238117169213ec2228b36908f30fc2cb814716fe2ddc411d27727191e4e0a684f5099d14d6272814716ca045c59844fba46210a2272cc3f1992051c5b68cc309ca31dc9c6885710263c7c0668b1089cb051c5b68cc3199230fc223937f1945051e0a38c3f1992139465e8cc30df22dcc63b8b690df214e429a8857110e2ecc5f484fb062e0b0448544fb8df214e429a8857110e216445090051175139659f8cc2828f30fc0a3859309ca00d49c48f2f1026215c9c68cd109ca30fc0a380350b263cbc4098857271a21244068761104632bc29e853909f613e466d44fb80e2325c5b18409081e33845a1829b179113960a38c3f0a7a14e4272879315f2110c65786f9271a214c42b8859108e221c4508bb317ce2e142588cab172e32cc64f84fb166d2e5e8e5856518960c5c5d68c64970b13943c9844315f212e45cc4af989ca051c61f8af9194e4e3c41d8855271a32ba57cc4430f2730fc0a38b8509ca31c40a38c3f0a7e14f464086f9271a215c4438bb317c22e5c95887930866129457c4b97a73e10cc2528af4970b31ec59f8c8089cb30fc0a3853f1e4620a442b938d184d103e29f853d081d051e0a38c89088632dc04e8147191230fc29f853b085620a441e8857271e335425c8bab170a338a0a3c035028e337c5ad8c3e828f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87c6ef8773025e37d41838c86843f053470c8d0d18fa205c3bf87a30b22171c018821f1bea16cc0c7807f001a4ae41f483111c120b1c580421f9c3231f44088885102e1dfc2c885c704462b5c722821f1c523dcc6d5800527bd087e63e880d0ec2087c9d98e428447053463e880d10721d842e380311c9a088c714837100a6466c451821f1c863c543268425049a23cc6e482c12411109609884571072126c8018095084a323c71a421f8b8e3d245d3831f1b56001410f47739afa38646868c7d102222145a1877303222c447224773968635f46ef812f049e38646868c7d10222214406859107c20fe41f4830b1c120b1c6a382cd1c960b046e4860307f60ba45bc863117ea183429dc5a90a75098e8b58daa844731f440b877f101a20e477283430062171c1f082e31ee62cfc6d580051c86092c3b9805104c604c478a8ba1253e1d7c03f80e30462088a5a1ce471afa38646ef864f061e2bd48c04b3f9e923dcc18f8ca91b552c4670c85911c9a2b5e56b8e09058e2c4458a4ad79c8e2b5c1618e4b1a62372259bc2c71c112cc67798b1995ea391a58bc03b0cd236ac2d6828316c23862180c3010075199e3338daa8ee71dcc63e4b1595ae39340a68e47162a38240fc870d23b92c567238e4d1a8e00cc22a8f95053e2bd41608e491c96163484e8dc896230534580c2cd1c8d2be65aa8e4d0d86386472181311a1a210c6fa4a8189a24332333cddf060e04bc141832115023434017818f00a2199c3ba807e95030a841a18259054a17de14e8df5054239241498dab1bbe17dc7238321060e0534342833b150a2364540852f13b203740258ad7897a11522fbc4db1c990c0614e83011be902360468df486030a4c14e85f7011b391c0a68661011a0c4470482c70582351c1668e4b1b9200cc3e983671dce0c02046ce47029a1a1456b82c70582351c1668e4b1b9200cc81691a31c321e1c25e84b70f3e39140468e4295af391c0a6932f1c1232fc72545f7854239242fb8ad71c323934723922115eb1be47254ad7896212f47218e471c9a193418a8f111132228441c87a10a6e2e7c71a84471a8d17de7228193052636ac1508e490b5a0a0c4c783111c120b1c7258d470b1a00cc2e8887f0bee391a557d1ef217a437a4fdd2b7004e27ea0fbc7df022e07da513c313062236221c3c02d0b1a0e1a384c709092d28560e6902c8e4b1664392868129811bf60f581ef04490b3637e8d468097037450a81f91c8a35f454a8d470066072c8978455096e0b047218dc907ce04c48d182cd0f0e012c3cf808b02b206446864a159afa351c01981f91c8e072c72682c11c9637242c98c60895b12b47284a058bbe3e52500cd1b032634724afc50722c9046623581189217411c29148fba6ce39820bdcd7d1bea39246868e4d1f9e390a0bbc23d2651032e0bd8177019502b689580ac91d34b8c30246679dca049c47d910e8bef1e243d081db198d09d603793ba84bf1b0c07ac61f0ea6378c2ef85d70bb603d462d88e90d322cd41d6825f0bee405c7a89245067903d66f185d70bbe187c35f80f506be533c2fb90af0ccd03d66f1861f0d7e1ab41d68aaf1e7e0e142ef875301ea4fcc2fb91091f2a3f0c50a40f59bc6187c35f8f3f070a242c13a94070cce17dc80b8215041a03d484746679bc6187c35c87532212199c264490b9bc6177c1b248e99bc6176c2eb85df0c3e533c58b9421056647423c9cc1f28a11e0610a8a268cd70e7c4744573824607e45ff8df5193e190c6ff8dfd0c662822091c1231c0211242218d3d1be635cc25b8dfb05ff00cc0ed8df702621e4a091c66f088611247008d730246358474480330f023a440ed91b90f0e223464f8e95239639bc0a4866b1f2a15cc17f829323f1048e7008593089235cc69e8dfb1be600cc0ed81228f0335cc3c08d5b1d1a3a2c65d8ca11d0d048e37c81228f0335cc09887811d223584744883f8066076c3c947819ae637ec2c9864d0df21e046ac8f05107e14da3c0c6f90b2604c401981db213a31143c0895f1cf20b046eb47818f0246e46f94039845600e2286c50d19a522c6859895484f709ec00248aba1c62532447c35f28520b1c5a64887a2260f7424b48759c16376c5fd8e0c90e31d4c42b83431d2d21663a98e9690af0d0c3a98fa70bbe51d23d4d1150c0918ae1448fbc8b6739241458d0c813f03545aa91470e421fcc3d486c32226027c31f81c3a886349204fc491091a1c843d486c3222613d42d9809f08fa1ca43978b550fe6114c3158af71bf603c49a0908903863ad23d4c7f316aa16cc9af80112609034e06980ec8b67027c2d985f101aa114a2d9c5b321d1027e24887a90d721adc5aa848d0b661124841859b088630c426183390e5e00948b384b712de4bc493a8e591c5a027c72847a996aa112439787f3262e004422191470f5218fc19f47a9891a1cbc39087f316aa4c5c00886c90892452c8418491097e52ac27a847d0c16171c9dc863f09621ea460943859e120374247844908fa21643a9864107de48d4066885709ea50fc9988619209a378c26682c3058e21c45c793091e9200141c2851a90e30d94438944f13e24a2c002487186d23ad242bc7530c820fbc27a943f26621864826885721223ad4163836890b350fc3a98e9290af0b1c5ba485381b64612428c6c71fde1a64a0e45bb8e4e) (ReplayFast.packedGroup 6 0xa74090412d8fe62bba07fc1a92209016e898930908f100fe01f8a39262628f201fc077167500069a38c9f000212f491a80ff007e000425884bf097a056c10f844300b503fe000803f02b6327c224864300b731a4096403f81aa00fc248805b02b6000401f84b126361c7463f8523163d016e2288491007f000425884bf097a056c0d1803f0886087a01fcd751d42359407f8e9f1cf63a6c74e86f90b260c544374001993e1b2c7ce84c3096e1a146ba8001024611240fc84430a3e00fc8128e0d032625bc707403f993e1b2c1078b1d1e563b0c01f808b00b64e7425b8874841f056c64f8001043a125a000c15b193e4e6400081a3129a2f6c8f94001993e1b2c2cf8001206505ee23a919f08f1056e107815b007e110c246817b0115083e3978721193e4d1c213415b82b6111c01f8f0f01aa022a0add3470b4600fc0ad8451086e19a421a869d098615cc64f8643265a50c455d415ba68e056c25f845103f215cc2198507097e35d4258870d007e327c2d186430cd2095c64f8283265a0f8c7538ea91b763a8c18a820e843f39b4a5c421983462532107c64d0b5a17320e7caff298906369fc83ec82f70174423412b892e10dc23d408da51a0632025c1ff1e3900e60958f95000304b472280391a1a00046be81911c8e012c4b481dd166e0b3201cc12b007239342cf80011afa0a4c921808d0bed04ae0bd8b55025505ee09580011afa386401b80391c9a39242c885a1248637d455781511b5504ae111812d1c8a00046be8d0d032238640bd80391c9a04ac6ef86b91bea3ec400c8ec3244651d41d28f7082573864096812b1a8e171c72280011afa34340c88c15025e392c2ca8c7907d20c2c0e68e0905823722095cd0d000235f40968e4500860b1c9908e091bea0c440958ddf025e31cc2ca8e4a8257010c9908df5000235f401c8e4d058e382418880b90b3204b472281910cc20b0ca4e8e4b05060a5426f85951fc63bac1158c73039e25ec095867e807319bc0008d7d025a391401c80491f2a083c686821926420a44724862b1b5508660968e45000235f43378039041e34340c88df5062a263a107c12d02b72d549a386ca807300046be8e19007231241808dde807338642cb80011afa04b4722866f182a343401c819124f21164724880d102e377c412877f02b636ac82194f31bea4c840218d47041e48241608dc9142a392a107c12d1c8a00046be819121724c040ec80bb1c86382479e8bad06ce37248178e4a82b704b47228d0d24f2204c424888d102e1fbc2ce80011afa064422c8ddf0b2e0a54a718fb128ba048400a8219191637d407a831f062a249c4c983590aca13fc9bb90b88003083c2d18f7f0506087c6d58e4b02b639340008d0d025a305425c8e431c8e193457a8bed1132226c44e8ee50eca22145cd8e49215e37d445c85630ace178c2f385e5221e2834192873d0a7d087e10785a302b604b48e68b930d95083e0ad8e4d000234340968e451c3249e401c88171c921dfc8578df520860b9a0adc0011a1a392c0968e451ff60a0c0ad8e49215e426c6fa8dab032e0144261827f1c31056e0ad82a282bb00b42c6820e82b700041f8803880032d5472494a51bea056c7fd8283052636ac0ae8e1919ca21e4772821f0002099418f83211d8a377a10fd4a51bea056c7fd82931b562d54724815d1c32339443f88151f12392a0aec4c302b752946fa812d16aa0d0c365412d8822056c6be812d0506087c6868e190072392414a829f1b5637d40c7916a825b04b46be815b896a0572096c21f1a1a04b40c78df502b60534199415b843e39247ca8038825b0574259821f029a104401c8e490b3a39341b8879f111a343401784f51c8e098c09683331bea0c54355895f02b607d42b289b303ba3b72199d49d06650dc6409821f1a1a00bc0ae83711c9a12c46268e18882312c40ae43718966057610f815d1c9a12f401c86b71c91098e6be815929c60b320bdc283052a098a0aec66f043e057401c8e4915f235f4066845482bb390c326821f1a1a12fc0248d7d1c8e00bc098817b264237d418a818f02ba1e8445088bb1c9505ee10f8d0d097e35f40178e470cde390c724817b0b1e0ccc2718b368667391c6be82cd16290b9e5c98daa8547130c70c42238072392210fd4a51bea087c6be8b551c92088c6ef82a31c9a136c3348daa854737d410f8d7d0446168401e825702a2199a111c21f060235f210fcb551c9212fc58b40399a1a38642e38c7d101a209410f8d7d008a00e46ef813d044637d42d991e11b560b9c7268ffb0b421984762924905460ccc633826f08220d9c6978dc9012a178c15542e798fa203c3b28813111a2cc2111c0451c3231f42c885c7078236ac00284088073087c6be8e191a1a088c1b8803905ce393201cc24f1c3231f4409888d102e1e2c406859100620f8460a864f061a38247258ebf17da0b1c1608d471b9240b430183fb0bd600e48eb437180620b9c726864f16321daa173cdf5008a31f42c88ffb0b960a0c2048daa8447087c6be8e191a1a31f440688390b22171c01885b323c236ac111887b1c9a130425d8e451c861b648ca8a811c51088e70c8c7d23c2093c406882500620f8460a83051c120b041638e4b1b92351c33d902d0c060fec62e80bb020e040c5a382e703521d7c3ec804f040d087e6868e19029a)) (q (ReplayFast.packedGroup 6 0x4f2454c81690a0e25b427a866f08fa01ac02f844f28123ad47588c21043902a624880b30076051487480a905723b1a054c03b294a02a48a5811502362d2c692414581520514246803b22962d548fd82711a4905160598685076e00ec08b8179263a3b1a054cb55294a3e7405982a70076452c3428085010e045c23e8669058244e40548f41031a2a64a008179082e13a41e180b50a4e525c977913c815319a405982c10d0200ec8a58685010a021c08b8115023643a415c82b7005202a45908179028606dc20f89f110e902ce01d914b0d0a0edc08b814502f23b1c2e280b3153205fc40d81cb053a223e692923a903700ec8a58685022e2d541648681076a2fbc14e8f9c8b8b1a141db811708a5051601d8085022e045408d81450fbe171405b908e8b8b00ec3ef8a99010a021c08a811b16aa4f6c2e290e904e222b49a5427186c209c40c645c5887a00ec3ef8085022e046c84741458d021a1c01d914b0d0a02140438117022a046c5aa881b06c22d2c34c93f91f3a3b1c43783b521f2269c95f8a99028a4f6c2e2942a90df045c164481b80760a7401d914b0d0a045408d8b551f3a1b8c388c3b50e211f3ea29899914c913be69e8dfb03b648ea20ec48d0076021408a811b083a13bc53d43b78b3e490c01d81150042167c3e7803b010e045c042811b09864ca440d803b010e110c0428117022a4eac00089f105920f0c87c90bb257e0eda3e7c7cf007612f45aa8293268e063240dc03b2296021c08b808502364ca42218115076a43e495f8a991daa490c01d914b1a4a048a3e7c03b010e12348fd84bd010a107420b81170236130c9948443022a4afc8a585bf876a206a277c48d23f616fc10987cf097a12dc27747cf891a00ec08b805d010e15f49e484528e2327c43e742fb86064fec17d43498e961c4214bd43110de0d2414b486fa15e50c2423c44b089d0d264808f9485b723fc16d4345868a27744b1834d13b10d161a48967068a25921a4c353069227b237ecafb292d17ce10387d9168d019637e80651ad517762ec86a50d621ae435b85f30bb920fe57d8452843b26dc4d8821d13451fd624684408f5b04c441f47678d921d3634c8f008e0b18f43a692e10ece1c123cbd0c906b11dae03b8fe683c3040c0f047138f2e1fba388cfd10d910f3e11c8902845b1b543a1823303560e7c29681fd1816208c3b581e281ff06a41a9822d073605bc17287ad079e1c4438987f501fd20d62249146904707f496e850b20e903de07d855f01ee35aa410c0510ec5206e4f88000902b297c1f58a6c8ff31d8440c87f9216a526468547f99c4e473c6e247f7928e2ae20f3c35303ce152c8a747ef89063dda13cc2591241016e8d4805a80bf4ad46af405b84f2017c02d47cf9a4a37b23e3c821276d1dce1d8926484cb099445946278c464d7c31390e88edf081c3fb476b82aa3ca47984721a5fe3452336c6930cd917b623e93ca8557403473885ed0555099617d826516491c2e01d890100760a741ee825316aa0b049448fef26a248ac2fd86f7886a0d62371d0f9156e2a0a367d0d30562208a34dccfb1cf918ee1a58df889531bf407344a79cea496c25484a724c515e627a866f0d950f061e08015296115ce2b98d8c80c715e42c1857f00c618ea0fecc9503fa411233fc5af21860b42307c76f0dc61b3c30d860e8cef26444b1852f1329199e12991368b63092c2d846618d021a1c7e9461d870a190a170c0df04063d1417045f7862e35c22f3c6f725551796946835883eb22843d081f48b9b1be49b745bb8dde1cda26dc35709b503fe1ca80fe8b671bac66b45878742243a079c47d01e5085e24282168ae7289c4df45638d0a33ca29fc7471da1137e0ad858684cb1fcc13241138a02044a0a2ca2d02890a5e361829689b708cc34d449b815e2cba23ac74b244d0106020891e889711f44a6843301b60ff422540db886607fc93f94b707fe036c2264459894a242a212c7c70e524122208d32521ed088e11187f687e34db451043e38b761b121baca011f42063c5004359892e0d621b8c70b1c3d0d664a6803884bf097c6f143358ff220d2199c48d24490c46281935886031a542eb918885b310d423d42c587de188431290e8837f06fc00f8b32837f49440bb8f2a811b023424b409f82b6027c18881be813f056c4e1809f0d7200142e582c5002a006402183651dee0c02162c38d0b42538ca139284813f056c04f838d21224a1494c9056813f027c01d8969058a1b0c7e190cb1ae90b163f98f9502b600ec004809f1412270c002932d06620cd43e78045123e0c0204fc15b06ca270c0788333000a0b649f482c5013e41ea199c15b06620354180c03b20f6429c23e8eb1140613d42469266837f27dc0df82c1052242120dfc3010fe6282497692bd10061f8c07881bf13e62cb4129829129e2068c337946713be482c8a383190cc20b949b989ee86230e34449430192d20d0c1a6867713dd0b9e11b821c8197032ca2142cd8d32417a151c681164e1d9a132c61f0c3a49a2131c15b26a1088e4339152843f1a1420740a98e7602a4763811c843b1d0c8398d5c841f1b5c172839706e9056e06a815b092250a41b183af074a068c0ad847d1656223c10e86c3041d087623e81a3111e0ebc1d28f951656146c0028fc3052d083e002851a8347206c01d415b9ec2) (ReplayFast.packedGroup 6 0x44fc95e419b84660ee4041818d08861234248805f0fe62bbc56d8ab90e8e18449c9819b15e22b8c34880930ffe4af40699322812714e42188ac10daa1c545744083892211240c68df9025a020c03c844300be11f40809393033602ac0dc823d221645dc049919302bd020e9c9819b031a37e4096874900f21234248805f08fa02ac0dc823d221649b41c7884f0dea1fcc4da8997135e263c4ce93450105066e0cd8449088612343f983ff17c63b5c7e293ef096e1b2ca10935f264e17ec8b0412d833606346fc84490886124402f854513461a5c1ff93931dae4fbc88884b9266e04b20cdc18d1bf21124248805f023a066c2a289a307fe4e4c841914701a643cc9f78a650932324a0cdc11d054e0634246823b0e92066c0df89ad12b226020dfc49101e2017c8448449228e0634246847d07fe0ff415982b1037239d4253936b09e106e66fc8a0327260f1c055419b854e063403c84490886124402f847d0202066c84180d3055e024c29093932279024e6fc84b9096e0c0c7008d730d4206441ba80931a41066e0c68df9023a13dc3a4823b054e123423e87f307a6201c3ff880510ce3dbc448819b14de29a49a2863927261a5c2e38a711f3a454c3968a6a8337123402f847d0fe6424c56e8ab5268a18e416785c704b2096c1528a32823b0a9c0c6848d092204740cd412d9d1e35ca08ec491025a2b3402f844901e20474113908309224224153818d0886281c157907715823cd41c88afd15d1066e3f989b3159a29b45778adb223a3bf20c6c18d033506de2278e5883374d44692418d831a112402f87f30c7e451ca21418d8d321234786949528063e545da82710d96130c33793f91f3a017c9a88443092201249a590e9236216cc51889f1076a0a9c706869b015626cc4d890ad1339030602f80d280f3017c0c680790686030436584c319ea3e7422484430922420c29283391cc647f44b7418d818201e402f84bf02f712c425e83288183030403c84490886124402f908301a60d0c731859b0bb2087c3dc40c18b8e01e41a187f304c651e406091f90695030692e87f3147611f431a889510ce12342488a3512463dd451c40799f2a1124221805f02f6271426182830202348c7448d611d2235cc04e802d03b603043c387830f3e1ddc25e8df90f6e40e403c417b80be00446ff40d1847a4224068821503e505de09b82f282d31f347aa8fd482bf02ac8188529136213dc88c4153896a1b2a0a8c09b02a631720a2c0f50bc1050e0228f86822f0c3c5f240a98b46050c25f80a9193e490c94481610076103c0a282c708a2141c08b922b22961bda08bc1170286168c05492430cd201245e89443096234946fb8dff1bf638047f68dbe828b168c9218001265e50c48484143993e168c92180a90d95046e73483151b09045e64f85a3248602a436582c1058602a42d19243097e07e438680b39cda0512054c0b302a202a425b84c3097a1a1464f85a324864fe40b0804917a2510c08b8a9501ba06fc6348038822f168c92185bf22d2045669283808167168c92180b326a24e72059cc9f0b4640cc32184bd22964524106817b115600e2054c4bd273102164bc839d12e1017e04284f500be2d5401d8b2d0d95021ea478315061235c2042c03b00be2cb402f8b550d96045408d80a9097e3ab401d80870a060214492890d1ad643bc08b80b30372108c0fb838d1fde4a2404a84b517864c340e5816902be124416e914b08fa01ac1d4866906760b8c24681770286353466e8e1e82ef05dc7ed8acc82ef260c4dd89b9133e3d4c19a909682874b9499b40a982be017c01d8085010e045c08d80a92652103c2218142815300ec04280872696057c01d821f00be2d5436585031fde00ec8a58115023602a45858ec70286126c26681771e79050e08d81150076452c02f8b551fde02a458580b3022e050c86d8b25042632d2054c03b00be02a42b9415f8922057c01d914b131a02cc08b847d132244fc972415f8922017c5aa92890076057ca44869504a624a20afc03b2296057c3f9810116062a5c3a3894282bf00ec8a5815f031a02cc08b819b15323aec9f9419b82be0634059803b2296045c035816927e607dc1c6819b152e514c831419b807605a48a5815f08fa01ac6928ff4831b0454059805f16aa3fbc365803b0236140c371415f82be05de01d8b55023604545a58ec700be3fbc94480b321f20e2c0a18a9905ee0cdc21e817f27b6094c3df415f82be0e3401d914b00be2d547f79289166a1d541ae873d023604548e98085010e11f403583b50fbe2a640b4866906760b8c590924d02ee2a5c54788df155505de1ae855510c61e940cd814d2695057e059886e828702cc01d8117022a046c87c8ab721b502ce02f803b165a017c5aa86cb016619a4221848d00be00ec0428087022e045408d84b1028630a4a0b8c1302ee15ac0c6805f022e1fcc7328d531c82395c38594d303b6057c4b5835313f1063618a82c10e1a05161b4819513d5050e5dc84e68167046c08a81170076021c042848d08a602cc91286e50a3227fc1298f1a8167123422980b5244a00a40a18cd881530ed487c92a680bf045c34283b70152114c5aa86b30d4e2bec874841d0cd20fb4342803b229602a42608117010a021c0bb848d076e114c259872919b24894164838d022a008435986a715f6))) (q (q (ReplayFast.packedGroup 6 0x98c02f809f0d3200240a98f49069601e482e40ed813e1fcc2da9303013e1a647a486ad00be420c331819b04c645849f180c10e21034604f86a500be098c0cd809f0cc612ec06881f70966420c03c86a901da045434c834a822b1c9c38f825d0b421a647e592c30af503b602f84bb00f204046b98def1a7a34146fe8dfb03b6000a065c3b513e235d204fc0d500f2114c06a805f01da027a05bd1611f85027e06a819b04c601e405b8253013e0b241da8367047a017c06a80cb016e15d408a82530b3a027c164826303360ed4004848d029200740ad833104fa4f344d3415b8336098c248847d04e10526131819b05920ed4248847d088247fc0c58270813f0ccc15380b70b3a04540cd8263092211f40a486ed1fde51b48ea89f1068613d40df9077013e3f648ac8bcd02b505261608333016e167408a825300be035484191470336098c03c852302922f2c4f88f3d042a51d46f6893326150856131805f05ae4a241a0800882930ccc02f80d52106148c16080b5016e167408a82530196066c131849108fa4ab47a48271240a066c19880b2822b168405bc0cb042a045405a8333016e052410e822684b70ed44f88dec844f066c13182c1212251d46f6421d83360ccc05a805f04c601e408086b90d6a0d9410e80050582513c863421d8b7a09dc7a782be829315fc0cd80cb00be0354841914704c63c6c1138148816f045419980b5042a15fc065805f01aa420c8a3819b04c602dc78d821d02930afc868825a816f045419980b5042a032c06a805f2106066c13180b7001205241988277056105261318215022a02d419980b70336124423e8f4d0d8609c205bc57f0196017c06a90830336098c0a490d1016e1a8c158c2bf04b71bb495381c6816f01e4131834b0336017c08085b90b7a3fa482b83b513e23dfc5ff80b68293032c02f80d5228e066c677833f240a09dc15f83790165045610a857f00be03548a3819b04c601e416483b506ce04548b491ff21a2096c10e823d02920e3402f80d5228e098c248847d0686339c7a684f528c600148f6425b842a0354164826303360ed408a91ff22d20524868836700be451c248847d044e096c35c840504e300144ae425b81aa098c03c823da8ea3ea2113c3612985087600894c2822b085406587f5022a4efc011857f00f208742668503095d087603c930a822b035406587f5002e095c14193bf04c6066c16483b506ce085403c849100be040408a84b3089e387c6898d831ef2373208ac2630336035416483b500be451c03c84c70d661aec08a921f297d0456131819b0922045210ac0cb01aa017c841819b04c6162410a865f279e0ccc7cb82c8842b032c06a858900be420c0cd826300f23d7419982c9076a4d9486a92050999032e02f80d50aee032c0fb8afb0d6a1b040088f4c83ef01e422940cb81aa01e4065845283e7344c6c1818f1bf5032e06a858303e61bac02f908327c642ec95d85f100f2123421c80cb092a131c9618f0d2405032e26780cb099907ce06a805f0336098c0f982c901da0ed20f9c0d500f217e20cdc685033506e6a2d8a9283374c342b1874b00f2123406a900115ee008c9df8918831b0eac813415b84c62b4208ed4952381034e1858c6a8197140c90140b79d02347c6ab8e77000743140014083976e02da03cc4490106110c614815b26a211240ad8083096201e42218101023a349404184b10886112402f90830a42034c0c6815b097a01e424687f3292a032c31f933303364b6c0dc8a651a26360c2568e648373020c25e815b00be1234a4a87f3019618fc99980d3031a13d423e82fd25c9066e04184b1088611240ad8079020204720c6c15b010612c403c8449088612443f98101037218fc0cd9443031a514c08ecd731bee34f46f98dfb006604720dcc15b26a2017c22480ed010612f424881f30e1a06e41b48a1283e7066c02f844901da056c04184bd0962168c221849105823e541528475076a0d9c0f99453278a09a4137921f05ea4a242fd8d2e83e737dc6fd8d3d1be63ba46df41b9889206520cdc05f106906369a8815b9f2a020c02f84bd002104b628489c70eb214ac4e4408387fe020c990819b00be11240dc8cf7018204b4041815b0686124423e91fd037e064469a84c3031906fe4db896913460f1c4d941b98182066c1fe808302b601e42248443031a1ae425b868524ba06e438a8ccd009627c41da85a51ac635a46aa8d6707ca17a42c6824f0cb106e6248844e8337017c069819a836f0a248f4419b825a020c0ad84490886124402f818d09861ae435a8685036e066c501844f03be076c38a8730836f063404186b502b604b435c866f06861124221849100be11f40db819b0a8a280c1dc8743073e21341e387ff1002227c38087170e32024a0dbc18d0d0a020c35a812d0d721124248805f0156066e8a39354831b020c02f80111f2904b61ff80832642017c2218449010632e47ca8261096e420c29080d323fa12440db411d8bd2507c8f54083a6a206346fc848d0922017c23e80831e1a15149c980ab025a12440c68df9091a020c7868545033608cc1fe83ff0892110c3f98aef15b604740dc8b3d037e1ffc12c901314d9066e24889b3092206346fc848d01063c342a293930156017c23e812d878e034c5014083825a020c248819b136506fe31390368373) (ReplayFast.packedGroup 6 0x632008c0d5002104162838c8300122bac3ae89b5159e0364579818304aa2b7206cc5070eba236434284890e460d24963870d1f6e47f40fd86df0dba34ac933916106c9002608f80d915e6051c4cd800881b3041448980d8820b04142b18af2820b0e34004c009023e051c56787432672201c3ca83b9141208ac06c8b1315ba03940898ae5122a245c4da8171020a08b446c8f85040e22fc7bb80bb017a08240d481a703a628ec036875f1eba2b0c40688790e2a3f242e98443087245847554147848e036208fcc8301b300240808359023e2bcc0048aef0452245448b80d9207e282430a8ac2823f047c8968ace823f047c0a38af303cf0e745514147823e0e343708868823f0024577822925ca047c0a38af30866470c252922e828f047c0048aef04721d241e8880710ce08a464880d91411047e0048aef04721d241e888070f2a219c11492e502022b7424b914d0172158c5798c91028e2822004c9550012098c567811f15e609140f3411f92aa26d402080d50012047c08241e780822cac56781e71d0a2a8c1cd8a0883cf2cac567804115de3a145518a09136a08d43a483d1100e1ebc40187a50dc2010406a800903ce09ac05c845915c908a6080844a83072824114852d03561d0c082839f192a010440389550f2a03948df8f770306314212ac1050082255411987430de20f244cd83d1100e1e5450487fd10ce32445778255021e01b411680bd0f5e245422b8b1315d64114411852d1c56053c0ea425581ca038c56e8a6f09122c4c23b900f15d508b608287430de20f244cd804112aa416c11680e515b9041611987430de20f244cd83d1100e1ebc40187a5141204140c28aef03ce2a8a10cc42308a10416082818588fa2362082c0b904661d0c37883c913360f44400889f100e219c5048aef181213dc572810515d60f140c2847d04324b7c4a64185830a08b611987430de20f244cd83d1100e1ebc504881d16262bbc29781e5207e2b0a0c2c45704661d0c37883c913360f4440387fd141206145778487162620dc5758819208a3c8c411418588fa08cc3a186f10792266c1e88801113e201c4338a09181213d427b8ae50d2e0414575843322221294587410590ce30243fe87af04660ee40d5935b045a06140828206848736d46db86f91b61070e7338e690df239820d1c16f0d1a10c432b832a81e7194432a843081ab03540208b550346095401d82830486002494381a3008203cc33481c2848737bc6fe8d3d006a19a46d182431bfd095600480a8848718cc2e740f384860f74079423d813a04c48608b7c844f485c79d421d847242dc7bb4123824602a210ac7f300be02420fbc043264107c62ef842083771ae435b80f50bbe461c210414985220f02074c191062a159445087a10efa03a20a3ca9509ea051c0dd924d1f820d648848148828f412c5e081470e3a12d45e141bb8866464c212844d0972157a0cec4f515b6062c9c8419b846a08e4495418b837a0f14879820b20d505b687b835882d7177c935415b81c613ac32487db064616ba00fc01f02f2107a0a9c873033905260b0866123bd04860908761101a21e47c48e312332399a090c1211f12203c3b281491b6646646d44149a46e032471741219c6248dc6da40559c4200e40a98e17024200ec1498da700aa0a0c0a486431c4216ac01c85d310f21d84772840b224a115c18f821924f62aea090c1490c86388401c8d0902a626d40c78d77019a0484a66895482a718cc71141499c4237bc01c8e230c66190ca528d09029226d40a98a3b00ee22c20a9ce230522369c1c380cd1a8105266bb8e210072388c3198643136a2a8c0ab8f37141104560b5816d0ed903be12f875b195a0b0446740ed929224dc1ab892a81a30abc1d481bb199e33b40f840c186c2094412982690d9d027e0d4820680f30d8c02fc5df275a5134a1f8d9722e101060048038802303540908009813e002435586a501a201e4262400981de0304008809f0e5e1c9c38f819b04c6017c34c800906960104002941d20ae096a020c0ef04c6017c04f869900121b2c27a8011069603b4060872f0336124423e944f0b02010482b80f1876a07a2020c0f104aa15dc04f869901da0304393819b04c604549df8167027604e495380412559045600882630696017c077800901da523a078c0ef04c6017c04f869900121b2c27a8011069603b4060872f0e4e1c7c0cd849108fa095ca718f7f002a420c55892a7000a364c22d40ef8022027c39787270e3e098c24885a10d521a6434b849504ae18ec00a8ab1000a28d2076c011013e1cbc38f80ed0b421a647c640ed8022027c397871f04c601e402f81011d5a1a64004834b1166415c42882f08023027c38f805f01da004413080f1211249b40778fde81e3098c04f86991a4a027c38f872f0d32017c076826104a61a4c78d872700220974140801f18aa039c36584f50336098c248948f1fb103b6129809f0e5e1c9c0cd82630922017c23e865b0d523c6c34c8695092a0a9414080ef211234940df80e70049034606a809f0cc61cbc0cd826300be0344078926d20ae0b749f483b513e20acc2e085890b42094c34c8009069637b2068c0ed01a2017c8419147013e198c393871f0336098c34c86970d2a00247a48115054a094c7ef801f10da12bc953843f28d2149208ac0d101da)) (q (ReplayFast.packedGroup 6 0x277c55088f311ea421a03cca8706aa2672004c0930686017c34c8009008228ac4a48acd00f2268c4a58857076601dc6f191f315a2297c27a874101c61eea049c093212a00244d1800901264254020894901122b3402f8a2b00ee4c34568874125a22b24067810f1db221942aa855309ea433c99b40cf8082252402f8a2b00ee08140718ff501d6297a049c07906be017c31680410122024c3a8875b282634141f89205074a428c6b981571182230c4db86151339024e02f80911472254c7f589b2811f4cc4a1d4079808200244fd894900be28ac01c89a300ee023c7bb8078811f00244d189f7159a01044a4805f14561e443c78ed90f4a3da44328c9115a21a645498105033e1ecc27a854525022b2a004c05f00820f24004808f0686040409280931472254c4d98a0700ee033c76c880507960e6c5504105871a183c9424101811e0d0c004805f007201040498a3912a626cc03b848b15b60394a1b930d15e103ae27a80f4819f3ddc01c848b15b5023e004803900824b4c004805f042a024c51c89b306ae3faa004c08f07d613d400480eb0071023e00483c900720d0c98687050d3247cc62784f5250a4b92004c3c900be51d40208749019e017c01c88b70a5200244d88a3712a201dc24588f715b100261f584f500821d2406788b70a52047c2a4805f007218b42458009011e06740808a34811f010401c83eb09ea1a643a480cf116e14a41c28753023e152402f862d091600247e0819d01ca040445f924d22121b1408290e91302186c13b808f1e9e2efc20c411f80821d24067866b0a920f2402f895d126a428c4b48357117e22dc47b80df05362f62067c0cf12ad040608088f7116e0f1c01f818b214503ae382923c819f033c01c87530fe62e347858c42819f11f402f8a3d09162b7c07288bf136d024e2478038811308c44d1407989162b1a02fc16b011201e49ab87530bbe4f5c6cc80cf00be0d0c1b0811f0bda1fcc4a583bf00720f7c45b838512a603ac56d8af1157226cca1b86170e8645ec1ce816f00e62ce440188070ffe20045c187e71066081c7b7889f04b2068c84b868f034a026416884230bde1004229830107fa024c618871715d23ca40d781b4823f033c6cc85df0ea601e43f9834306c2252c08f909107964f2c401847d0f4a06fc8b893ad287e18648b190e902ea1b1427a83eb02a5047e3f9807912960d841a180cf1b32177c3a993d701120efc08f92b5028600e40b08bc718861fdc305861b0c321b543a1917b0ffe458c21886912231050e08f87f300f2252c1b08343019e36642ef875327ae022423e838522e250fc30c814312b60f2c403818307d6458c0af41438bbe4cc41d492cd05923af40fc8ec105223d2415a90fd053a12fc97880690285060e4198adb15d22ae44d9909702de143208fd3cb070a11f428481cb0fe601e44a583610686033c6cc85df0ea64f5c0449357020a2bc44a98a7315b62a8455c89b30a661d0ca1b8b3922f605bc42d802d100e334c3c58099018d04167ab83eb100e13d40ce8833212e108c8248453232612dca3640cf9b32177c3a993d700f21fcc6238ac7159a033c4fb8105266e493433341058fe601e44a482390bbe1d4c9eb8ac715a242044328ed91eee01ac044885f105e425c2118f6f21260a9c071861705a609643f880cf13ee00e41c28a9300f2177c99882a5059241241b0838d07522b2c5599107157d033e3f9862d00f2252411c80890c2e038c5688909120e072c4188c91222e14bc30a809d10be218443280bd1ede3da476c90931eee17bc33f8a932122033a044c62d26ae1d4c2ef87f31276041453893d714ce02245368481023e051e2b18a6a8113022439c41058c5a00049ab807914be1d0c3f9893b046e177c321847d14960e741e8880710ce051c1a18981091e29b440a8c91023e13d427b8105139d051e00085df0c8611f49ab87f3127601e452f82370e86292c1ce83d1100e219c8b687530d9a13d4957848f14d9047e00087f326ae24ec11c87530bbe047c4e7852b028e297c5ba915f175e0d8c1c68a710cde45b436686d509ea43fa0a3c00126ae22dc818834307360e7c6ce8a52823f00049ab930d14e214a499d8a5f10e222da082ca69031629aa004c4f500021fcc2a1818b12a10006551811f141200040c1800907420e9c5794009828e0024082811f263e383a0c1c1470012041408f931f14122b0c1ca8e0e828f0b1c4da80110012041408f931f1412051c7958aa3183651ea0a3c14708fa047c5048001020a2bbc1d883a515e62b0c3d58aa2828f00444aa8009023e041498f9240823f000411f810515de002457583af22162b0c551930d15e614a41cb8e0e8003060c986810515de2b3c3a4801112aa00245758a09263e060c08f8147154602e41cd93392062201c23e87fd08aa11440e98000823f047c0c141d38756108c28b8ac2830700444aa810515de2b3c3a4800915d62bcc36a852903a6060c0f3933920623f34403847d129a13d43fe912f08aa11441fe8423086a10dc4da851109ee126492d8ae483a7002405c80dd1039060e0828aef00122bac5798529159e28244cd81fd2062108c3f4411f802225540828aef159e002408f930d14124c7c551839b296640c20a3c11f020a002498f8d4c823f04145778acf0e92002405c930d14124c7c9798ac30d0a) (ReplayFast.packedGroup 6 0x395490190d5099e10e4429845281d3497407a8e67007a345c029840109ea361c6ff818f17be1dd43b080e923363d0c2d28db5052a1e4c4bb40e9807a345c0298d8717be1dec4248dff031e134c72a84b71cd60c5407484ff0d5e14bc73140f59b0e00f468b8dff031e00bc36c828b191a471c9d287751cd61d849d984b71ca903be7118d87006e3c7c73586b71cce4e9479740eb9016388a02fc0091cce014c7118031186601ac02f8e6b0b2e42948f18f2f046220343b08ee500f246d46ff8707030e03346a881090206000431f86351b6a22541258f4325b21a4427040799c4600c402f8e6b0b2e3cbc40b877f00a642940c893dd1b0e42bc6ff405f80a600c435c86b71bfe39740cb93dd214a1dd43bf85610ec2205c8cd880b09a6361c25d8e548083027471f84431c62388c04c93a5233a42d4731804102e2136426e82671cba395425a8d86808300240818107021230cc83486110001005e93e8db51aa2248400b84431c7e398c2e3806b1f2a0a944e28e6b008221e48cb40418b1e012404e83e50b5a00b4028824b0ebe04a42e8887f0f1246e40e581db02ce361a00bc5ad005a3f1c71140098012005c3a9804106be0d0c03c805f171a42541388641287e18648b18f6c802f017c19a94830ea601042ed85d70d5a18f439b86e90012010414b83d50ea60d7c1d282651e16017c2ed85d70d86051435c84df066a18b47ca8f7f1f6246d4a328015002e00640cf81c9030252a488485e323ea07b46ee898e8083002442c80ef03e100263a980410c820104321847d00be2e340758009145628e49d883eb09ea4792075c0410c8611f402f83330009010602f8335008218f4a41404181d60cc40208b5501ea0502020c05f06ca01049de40eb96aa1b0c0758a05028103ae50283350bae176c30286e900be1aac36187a9075a06ec811833d01d643f480b41bb8d561d4c19a883e81eb1d4c02f80f503761d9a070c0e1021d0cd619a81f70c390cd61c287530c8a187430f81f086670024a1a433180be3e520afc99502be01dc512432b8b5a101a194c4491a9d0c9e01e8d048067076c01991a2864b00ec6894323a4f2486427f431f8d0a1b2a181c02d00da483a051c61301c60efc11c9255053a408490882b910be21ac03680731ede3e442d785eb0136045405181a726b9045629e84fb195204543e241a781c606a40d3867e85df17ac04d802d00fe1d8c3ba8779104a1ef477182ef205d071e1d481c682a314bc7c58861113e3da442f87f110d612143a083bb0e0632640d481e50dae02c405d87010c9e1da413484fb01c20542180c68508e90bf668c831719f10bde03987d285eb0d4c45b42f3885208b2178c5030315086e1a1857880e34ee4038406184360182069c03701a5022611b808885b31ae468242d18aee0b42167c577059d0a26144840882bb092c0ae42d780e6450208bc593022d001e184800685ab04f45e24097871a025a08cc6b91df50186030811885a707748ee42d18b0611ca151c59905450b3e2be877082572edc09542bf877e0c9419385f2857312143799352856f320c07342b585ba08347c242b18866505a14ec485200e4d3214dcc6f02590a4e31492a0850300f4152426184c2361213ec00503da09f472d94af1b5d09f6002851d16c216b467f81911ad9015e02b804ba922012a13dca7713a6341c1d08a5083e32d540f842778cba33f2138d43f1bc609ea135c589164e0b62134c3bf01c613ca131c9b7147a01dc0914261a63200e212fc2d504d900460088c5884bb00446ec419b8022066a12dc011267d05b6008816c81db004407642558022211a124c01107e109160088796846b00442f2422d80220d62115c01124010236008808c82570044095422980221c22110c0110aad04960088124842b004490a41fb80223d9a0f3c0111259074e008894a836b004489941a58022486a0d1c0112521009e0088026833f0044952419d802224e20c1c011223d05d6008894c82d7004424b4161802209220afc0111289054e008894082870044497412d80222522091c01112ad047e008893681ab004449540a98022254204fc011127502460088952811700444a7405d802224c202cc0111279015e0968a410eb228fa02ac3bb013d00f606a8b71042a00f4045805700ba02441508f2b1e4219a416680a906b2047c692875700b2015409083ed08f610d421990e912310486310862528ed015602a80d516e2085401e808b00ba02441508f2b011a1cbc213411f81aa2dc410a80a906b2115c01e808b00ba024415082830cd237f46d18df11b7248dc3b088791f662e6c6f78e010986048a054cc830cd203545b8803d1e420b341ee8d250116017404882a11bfa36e41418f2b183602a4091880f23b637ba02cc03d01aa022c02b8059012243c42548220815303545b88091054237f47958c1b024635cc7698dee80ab035404882a1007a022c02e80a9020200e45b8821505063cac7908669059a01548d38d2507ba4ceca18835918360b1c22b947f0241041622480a88203017c00040eb8e9a19f2067c6330001024e1f09260811f194c21840798ea201e435c83b1011d01e63b983b1288e1d42020c47d001300e424780930686017c3168009212a1d6c3a883a50a3601e40208aa506aa26da020c04106aa230446189b30c2a25a2020c0411282)))) (q (q (q (ReplayFast.packedGroup 6 0x35d46e08e031c1e17ac01b8f8923ea3c5c406880f0e7e0da437a882510321d94062932d1c22111470391cf0fba3ecc06485a92365031614193210d6e0a8414a802522e5025606e8041058e0312033c04105860b1c0018067097a12c406e844706d20254062c901212102566e08e071c2a382c7078593105501fe3158da480cf0024224803900ce01fc06e825480ff019c224803900f2041406692fa80f3002412e406788920b1c1618bc1088e3e4c08280cd017215642ad871d04120e2429280cb13e2432c9ca4057801208b2020c00910a601e403f8095019a0b1ca4e8e6d0292001451d804100723e5400182c3017203742228369099e4a8c02580671486272427a805714820c5c0d58570812b0b1c0668f95007a000c1618e151baa38942f582fd06d245fa03fcf9510a601fc00182c3019a02546c486fb00cd0256429807900fe0b0c1638094817f00145124095800602542b785eb1b8637546e7803726e1025606684cd06d2000c04a8e250b2a00dc77a40958006164c45a8e1f03ba181c44587fb19820e8a03fc2c700fe5274708407f80060b1c1618dc10bd603346ba803d1a0e00bc03f8e0300060da478b407f8012171c224932d000101e642982c7019a01e403ed2ab0bce17dc6f5407990a60b1c161803d04923aba033cd771ade16541f98f2716f10106001847d0c663ae4a428260802f033425f84548007000c01e8d168007000c0668d51005a01140208e671866005c71193a518fa2034409880f104a22343b280791bfe0a2c9ea8fc72332174c6da85670ad216a42d38e3100ce01f473580bf1bd23e1c03f80951ba619cc39f80c502121f5c2ae86d7055903165a893c6817f01f473580170082399c7118c7d00f237fc409888d274a2d7a03fc07d1cd6000c0668d51005a005c71180411cce01e46ff828b1f8e15a41608e1306263f9203ec0411cce005c71180791bfe4f546da8c7d101e1d9414591991c62019c00180cd1aa200b47e385a70b52159c2e9880d024e20940228c330976395433d927d021201f41608e1300fe37a409e83c3249101fe182817728620dac54987470ab901f600185a1019a35440228dd301360aa47d582cb06ce470408e924908c6073a03cc0171c46000c0668d51005a01140208e6700f239ac7fd85cb050602fa03cc0170082399c7118c7d101e1d94409888d102e1e2c4068839274a000c0668d51005a465c6da81491bd2193c03c8e5d096a39545f586790ce60c3470982c11ba6398c29691a280f3193c0208e67002e388c63e880f0eca465c409888d102e1e2c4068825274a000c0668d51005a19e4339830d1c260b046e992530136468c084810700f201dc191852f055501e67e385d30ace1cfc3eb82a8802f000c0668d510082399c03c8dff197227146da8e6b002e06da03cc003008212fc2618e5d043639aa02fc343008201ac00182a51efd010600485c7000601047118031236a37fc06680450c7e36d4028828500be38c403c83f5102e1dfc925807d19060bcc93e4079801246d46ff863f1b6a37a419d832114fa0c2473586b71cba065c4cb40418012000c25f8e5d0b36011c2e3806b1866000426184b91cd63954731864d0082354403c847d088618d471f8895013a142c03f816b08ae10ac061882915d202a441e82390206127425184d5026a081a061c2b103fe14840e28ccd01f6084c94e407f800612e472a8e63097e39740208079088638fc285848900e2454471884e50412134c2908ae080f300e493e854b11b20242020c0cd0007003400191b51ccd000e03c803d0b8e388c0068d871a2e00bc0018de9029236d400280c8800701e47118d8700063124735400380f24e9401e8e231b0e000c68b8041050601dc429807f1aa1010603c803d1c46361c68b802f008202fe0648db48083003403c93a5007a388c6c38ff30006345c0a486011bd2354493e824f025e010403fc2671cc5010640b878b101a1d8400180791c460f846c3803d1a2e00bc03682d70ebe02fc71f92d50081000e03c8e23001a361c03f8149052237a40018d5110a60b1c73580d31c25000e01e8d1700f24e947118d871fe6205c3c580c30136374c160800303b2384a061cd87007a345c01780c280ff01e49d2803d0b8e388c68b8db5000a031203cc00d138a39ac8da8e67007a345c6c38cb91b6a18ac72e80510b1e00bc2588e551cc60f9c09884e31c260b1c1608d51002e315c6e9400d801200f468b8dff001a0a0c14582851cce524c6da400d80f239746c3803d1a2e37fc0c7802f01d6388c077880d102e203c41c877f0eca323403f8e31001a01444218db51cd61adc7338585219a395426884a10ad23eca075c0091b0e00f468b818f005e03ac73386b71cd618fc25883151b6a3954028854081d7171c01e817a80f300f468b8d871bfe00bc0948db5237a1dfc40b80eb0422002401e8d171b0e37fc01781291b6a46f43bf881701d6168c3bd884900f238c40c785c7264e16dc00080d5043e13fc4db8485203600e4294852f088626c44b486e9209104a603c8e311bfe04a46c38e23007a345c0c7802f150250e2094c0791c6213d46ff80e901eb433434b86cb0d9a12dc3ab8f191a4903a6004863e80f3100401e84f51b0e345c6ff818f01ea399c2ce80e91c4603ac03c900b10260a0c1428de9109236d42dc87931f5a) (ReplayFast.packedGroup 6 0x4c8431f8dfb1b620c548b740519c7604140178131007a053497d8e59013a0f9c0288107197200146d8824b1041041e730803d00c2031a028c0090932012400193210c7e37ec6d88285049601443e381d51c5a115c0384105807a344c08b8cf081f7130c02482c108a206540fc803d097a12dc00191850506177407d81050b1a018465c8107108a344c08bc7ad1a15041e67880c51a6d041672c8d4b0f5a38e207dc443065239846c28e530f5a38f2030c0030b8e033c0308038819f002406740618012130c0128f95054a09642218449096e167c33786850d023e7428f80610002263c06a89b7136218c436a80fb041a157c8a891492552113c17389a281f700249fc826d08f6260411689ad0eaa46cc34486cc80c3018413693688097010400192db1cd2353c68a802d0096361473081db213a374416081f90e1a0b4c708404b809612fc72d404b9cd2031c25c8e531cc2000c65c8db30c9a012c71793b7103e22345f640f99cd21bec70840eb80120692069c6330005031e00480d3007203ac06340d3818e00f400192db01f21b2c25f84490962034c6a98cf11a923f3c69640d3807a12fc07d84430006041425f80d31b1104166e586f9020a35ec6bf85e90c9a2df477f8ebe820b1be418a85cd0aca07d468740fb9cca344c6c18fcf1ca103e66fd80f91bf212fc2248443096235cc69e82ff1be503e627a86ca81eb346437c8d1281df38cc37c8e2c818f37f4365800325b600f468a8e69097e12c46c2811b1cc2394c01785cd09c6353c1638e108097130c25c84bf019a00f4001804b018e35346a48cf11a9e1b2c37c864d19723afc69b80ef1135031e02584c300064b6c25c803d018e070c7308e5301ea38f422180391c0a152c0918723012103d632685e916fa20a44468672818f012c00184b9007a031c68980fb1a1d031e004804b0986000c96d84b9097e000431980390886031c7288e3b07ce19342f480f50ce60da41608f9501f2373c1419369049a46bc12140f59132226c40c87651e46465c22b936b1b61031e25c84bf00c2110c02584c300064b6c37c80fb1c6e17a40638899113620643b28f23232e115c9b58dac818f168c339864b1f2a09b49b480f51b59012e00484c300064b6c25c80cd029a00f46a98d191cd2395c732802d000218cc01c84431c82534c04e94ed105a20a440c87d50f1620f4440924f1bd6012c54f8b8b1e0a031c70a831b05821f846ea87f119321f2a07dc4c325b61be43268673113a221444d876501f632e400288b90ace174207dc4c3097e1b2a07ac5930c0e220c077c765232d00ae001838d006e39b403e85930df60c5c0a48d2d005635b46c280ef007a0bf40ca8dcb070e00e407a86071112110c3c4948c81eb17a42218d7a81df00dc18b838d1cda00ac6c2807d029235b42d6800528ca3f1c6bb402b853e3e5401540cba77e3e7c110844108ce1cea033c43300ad017e0338d6e8033171c5aa805f05c6006473682c70582000ca32803701960eec0778315012b35dc67c8d2d012a35ba077cd051ae637bc69e8dbf039a48ea065cfa9062a35dc69683fb1add006602f859d26420a7c00c80cb240e34ac004829f260a1afa065c03700560c5c8da82c11c060da401b8f1f102622342c98287116900ae01b91b50b264c84015805f03ee0b8c5aa8d7719f234b41fb88131022223444280951ade0b046ba8ef90df615bc3398036812b0fdc4088885102e1e2c40688250b26497c92991a123462de408390e480bf2d542e3803700fa377404382c705820f842cb91b528ca53641fb880d102e2044412878b110a017c67c8d711ade180c127864f24be494c8d091a316f23cec306810702d1017e1878d0317ee28546de400f8b5a3b9414c8ca9001e386a01bc05f019602540778e6d00fa05246db8e691b12389401b80c881df000c07a82e305820e3402f8e25019639a42c88d89008237542f58e25006e354c077809b1e2e47d466e86d703b632647658f9a81eb0b046ea824d00be38940658e690b22362401b8deb000617ac0208d5301de026c78b91f505d2337439f862f0126076c29d40ef9c4a0fec6a9409580be38940658e690b22362401b800501de01f46f582c7060e04bc6a980031c020fdc4068825012a346416080031aa60fdc40683e11baa09d492940ef81960014734805f1c4a05247368e01058e0a2c6a980031a320fdc5ce880d05820b2c41292e88197171c02f8e25187636242ce8b551a32032ca718d5300060fdc50a80ef102e375472f87a30f160b040c88a111c2903be02f859d16aa032ca718d531a32171c7128c3b1b1228546ea82c10d8639b2065cb551a32017c6c48283053e0a54700818f16aa34646db80510006346413f8e2480bf36240658c9f1a3200bc0248f9526420a0c14a80411cda38046db8d530582063c18380511baa37ac02f844300724d24113405f8b36327c68c8e0100be37542f58db700a2092c6a9802f167a39047a483e51cae08f473240cb801239a46c480411aa6032c069803901d7033c00140d3888612c47328e410f5a395a065cd89007a34640178f95050639a472f800303224b6c7df8e33018a36dc65c80f51c0103162d680511b22174204ac149173a0b041658c5d1baa019e08b8dbc80830b1c4668040808700240b540418006019c02082830586010c16380cd012a)) (q (ReplayFast.packedGroup 6 0x18c4db81230002121448e891b02b229c40398197014501ce0bf812302b229c407180010c2601cc031826306c626dc24282390a9205d40bb8697040205bc0c48abd0d0649520bfcaa500e6018c1318363136e055c9e88a0a82ef01cc031826306c61d5c4db80010e8a048c242854902ea3fdc6b9869709ea1b248a284bb251d0566552807300c6098c4db8123000212142a4860922924cec8e2820b141606040ab8aed078a05d2031c073136e00043a28123090a08e403184f524aa0a74431820501c61e947fa8a71154a47143b586091479018e4db80010e8a048c2428063053a08147fa812301c629c41a180df00e61d5c06086992389030636486cd0d021a1c392946680c701cc3ab89b727ca1a5c0318343238a4d643668f0d02fe3c9414b921f0545018e4db93e50d2e01cc3ab85490246000424280c1147a00ec682835f157a419453881590072015c208815d08ca03f482a843300c6526c39b4159936e28f40008123090a01cc1af8abd20ca29c42a48103a02a015a060c363064d01ce56889b700e602661a98aa480e72b444db8123000212141f584f500e605dc1934073954a048c000848515a20fac4db8189032201b40398f57100e1e543ff818f02b22b141dc82390a92247448d895b00aa026410b81fb14e2080c06086751579026611c810309f602640d6920e80ab1ebc0d481e100a9056656883b9136e00043a28123090a08e42a4891d12362a941a98f5707d6201c3ff88050f2a3dbc448815914e2184c071885d1fae446c10b917d005a06242c685eb013613ec0d3909c831f048c000848507d613d44db803b04c605dc68241838866010a0c0c123000212143a293e710be1fc40e58549123a246c0278a7100ae18a407e901520aa0a9c56289a120a5013e242874527ce21944488ed910be1fc47b7886b035614ac11c83bf0c26038c1348b471f22085c804907d22fa484c02785ad013602f42c6811505dd05e6a6e805682ef05dc0bc80010e8a15240918231068622dc7ab810b22ba087440180b9040a038c56f87a514e206640a681db14162ef43f5869f2506104c0c084cf08a610d487441818c520ff41ff858924a242a40148435057a020a0bdc03902ba32e40b3417780021d141a193e515ce0fac9688ad106c6098a0bacae715e248fc00041718b1a01cc84e416d86864f449868ad106a64c34552416b8b8e096414040cf84660f4c40187a503424572018c0390006033c01881691c4100d60018595007218cc3908d4f1c0a27d43234031800600e40188f89102e1e2c00086330e4201046a78f3b1dc23744160932d03be23ea018c035006201046784169897a070c025400980120a6a0b3c00905e5004600480108003002400040838012020a0b0c00904b50576004816c82b300241224145801228ea0a0c00904690236004808c825700240954139801208a209ac009110d04c60049326825f002498a4129801206d2093c009034504760048b02823700240c14117801205d2083c0090bc1041600489e881f700244c240af801227f202cc00900b1029e0048a74814b00244ea40a1801223b2040c00911d501ee00489a880a3002456a404d819a1a147fd83630982013400e84bb008a172c02889a124920ed443a4051803a130435c804d212212ec2d080450b96039c9028bd310ea4a9c39483ed04ed01367fd84bb008a007426084c301ce059c09c93fb06c601340b08925083611ac22a404d803a130425d804502ce4fec073841b0067122446c401d99060334a4b800900663fec2d084bb0986033426086b50d521a041b08afb0b1200746b5841502d6115200ec009003a02d405782c903de283c2c5822b08a900ce00481650b96529426180cd261a08b479b949701ee119421b8435086635ac034820b22162c8a017cd4b1a9e33c40178d3700f618ac3bf8d53102e31f46a08033096e3522017c0511a9233c46a780a1096e352c678802f296a2d646a0859121be204c424804d1a7a05240018d3b025e0fa41fc830b1a7e0b0469c85eb09fe35342978f16809b00bc86f880f0eca204c42488170efe164414585d509fe2f7c0408fe30e8a08bc026804f090a14d40e883ce8143352c6a7802f1aa63b3c69d81491a7a031c18a828b10f63502028c051006632e406340519a820f846a78d4b029a519486f880d10262234407876500a2354c42488170efe1d840508d3d19ca064c69b8fad09fa2a046a140a18932352c6a793f119e24ecc6a1807b05220d3a03dc00527be34da028c64d23964e5c75f8d3b1a7a000c21681491a6d00ce0288c9f0066353a028c009097a52d4005844300724e6412e40338006033c01c80138886002e0048003006635346a2850b001612f46a989bd1076209c42a922d2716115c2a4822c801700cc6a68d4516b2041401e814d0006352ca5a800b032a07440eb81dd0a162d64017813107ce0b0469c824d014e46ec41688290faa004c41e87cb009a013c29b876f23cd002e285802f026205643cc879d0f36206424f88550eee10bc26a853300160294050854d0a9614d403d4033820a00bc098800300a21eb40ed8107097a38e40c881590f3a1e1401980fb1b8d041e0ed8e410b261be4271909d1c0e0b046e34051820a04c41f38049000638ec04e8051097a399432681071cc2031c0ae8cb91b61041e004813107ce) (ReplayFast.packedGroup 6 0x293c1788a4c80cf0d0c00d801d1526019c529897b07260d345238a4501ba07e434c8163030d019e5508239000204a4070801d12b64ad406e81f902ca0d0c9268199038e10ec7648f8704de035a00ec90500e602c4550823900021d1409480030bfa00741df861301c62f74033852f192205dc586900910be21ac83e80bd01763dbc46988d1034e16bc08a897080cf000400e861301622a843a281291382019c3ec88950b5e09e431c401d8036037c4e5801d27a1037e0588aa10a5e006c50b897b00ee0c92058c01b154200043a2812917ba24041c683a50162236c46e897b1396291c29781a902a2053c3d840b186c62f7455080010e8a04a403380a38c261f6444a85af02d618e2033c00102522a844338c9113bd00761d7837b003a0da202ac01b000204a455088c9118e028c4e5401b8036019c5ee8055154214bc4ef405580ce02c41d8801b17ba015433b40b180ce06041538bdd20fe2a840008129120a143a033c0411542037c033930d1a66006a033c0df0162019c79a91c308a6070425b8af707fe117206fc001152602c4001801b154208e406f81370dfe40ec403883302b6279c129825100ba12ac0ff8faf08b90176211843300b9056e058801b256a493406e878104da0ff40aac06708a504de0318aa081bf00045508a9301a34ddc03140b180022a4c00d8aa101624ddc29580630183158c54f40b182b602c495a801a8163277c54982f128ea00040948aa10492263c81a8a9c80372a8400080b1152632c41c68f8b10d62024068801b03422a4c0008a1f0a7e0e3a058c01b0162000409487570d32504c7b2835f0f6a00e410680c11ff2046c08181390c520d1a00dcaa10002006c3a88a9319620e34466401b81a202c455080011f1621ac40483431b2a2a4c83f83b103023e3c159820b0e1a006c92b874e81a305e4058c0b101a22a1448280b1154200047c5886b10120344542930d13b22a4c658903d071a068453c40d18162262455080011f1602c406f886b101204dc4ec933b1526037406888c514f104de55080011f1602c406f88f111de21847b4823926ee2a4c83f890114f20e347ea814f02a1037e435880910ca3b645508239000204a450d898900ee502c29f8f7701be2a4c53f907f17ba18a453c82dd284a2762058caa1000204a40588a93196222dc1c6834d119a0e340c082af071d02c609b80b1120a2a840008f8b10ca3b6411c8155154e057c3f74155800241fc5488aa11f16217c42584110846145c2198aac816304dc5ee907f154200047c5885f1096219411c80b113b605544f08411084610cc28b89e482ab3b6410a87ee816304dc83f8aa100023e2c4328ed910be212c1658129016228740aa8a8901ca502c4c541558822108c2199045151902c67c58861113e3da442f87f104721d1436b81e50e0602c464c83991e523e6c62e82ed23b21f4209bc1a30eae45241b1820d004204dc34480e90d8d04de83f8aa100023e2c43187e7034a50b45ee8901071a0d8c8a4820d0eae0084188898f065e093c09b8aa913c62a2c47c82eb02a104de55080011f16218c3f381a520fe50b45ee8901071a263c0b7832d065e210427b9071238a277c09b83e7049e2a840008a8702a33e2c4308f69047205440aa8fd48347000409481a2834b00040948259034743dc0218038833f12642644187976a067c0c0415ba61a277a070d37510be3dbc4358613203a48743a28b0d201241f47c885af005a1f4c1b6836f04d2056c0c3835b0fda32a2037c06f01c106861578180833f09441e14199837a04140fc41958d0a3e0a082c5210972114a02ec05d020a3df44f04193960a41120c4c4a5078a084c290412982a604a499e847d16262a7c0c490e31525062606c807308fa06244ef8c0b03fa02e410c418988fa527a0c0c041059105fe1608dbe82b7184c07183bf057e056a0bbc6130a5e484a0bad2a717a60ed20acc3d705b5048e01c80d31c4103fe2328bba81d712f406340cf85220a246b640998cbe458435286b1107d01ce4db805580aa01cc04c8ad080e7018c578943d00ab033c091800100d62b446ca88051122201c3ca874700aa0d8455e816f02ee29c488d807302b203ac56f885d198a45f422f82f680e7033c02a8361157a01ac5688aa500c62bc43aa807309ea03fc7fe8a0a82b3018c57881590002048c0358ad102ee29c4067805506c22af40b78d950ffe08c41dc80e309f6018c0ba8af082ef033c02a8361157a05bc552806b15a2018c57881230002320c505845f01fe2b7c8648ac4819f28f40358ad100c62bc40918001154a033c23e84db02ae0562067c06315e201cc27a939880d701cc27a80630eba2bc202ac06315e20f74091800115a236543ff83b900e608c40318af100d634140c8818900aa033c505845f15be432453880e309f605d60d58b1315d9033e0318c8315e10156091800115a23654403806315e22b144ad805502b101ae035832680e701cc56280cf00c6439c578407382ea033c26f8175019e01cc091823106be2af43d38aa506ce01cc0318af1157a0b9487a8ae70a0a0bec68e40cf80e6048c118806315e20004568874720c2033c573847d0a024e620bac32700e701cc5688263154a00043a3806315e205d455e816f17ae05620bac06315e20d842838df882b3320c505407384c6018c93d8af080c7))) (q (q (ReplayFast.packedGroup 6 0x3d400d93a506861be437a8e251aa630ec72b831d182e1f84121843101e605242d48093049e37aa028c507097e033401e8017000e015c01393a508ae0c0403984c1000603d40779343051633aa00bc03d000e12fc71080cd0006165400b8813111a001c73084b50982394c734864d17d9005e1fb88a719e1001e01e80e9097e033400b850708a6060c36186b700a24f449028fc30ea20a0c0038def26863414035916b1b45001e039844f0486399470f80071bc90146283803d01d201142ce84bf019a005c0b3805708a610d421b86c30d3a119c02881cb1ad601a476082c1111d014625f80cd002e141c02b8453086a060c065403f86d201ca011c001004600fc04584f701a900fe01184f5002208ec06a811f01da4c3429f818f100e219c06e818b0152454c23e94828047004401180510686121427a8549007e042c05c83651e32307c03781f90972009a037c365183e0ea482880b902f500fe0088343116e15240c5930d007d014627a8011076600ec24285490036062c028803f116e32c417a83510109014600d83b300223414028835106a60212028cd071a0a0ea4792834a80471214008823b0a9200ec51a930d0156008c00d926f073a0d448378cb11a0a037401f8077249a3f040aa898107fa1e047d780390b120b7c2e181388047152498680ab007612140088343116e037400d839d0046341c997803f037a04140c18038804713d42a48011261a02ac242834306ca28d406e88b70a52008c0a6816302ca07bc0f584db0282089476a89b108760412011c3a906ca1a6406e930d090a152401c80431f2a133c22986810d6a10d40aa8513004603fc2dd402782ce1152008c027025a01440088a2b00761cac99b8d12804f009c27a806f0d2e44ec86783c50e5a06241b2817d08663eec7ce406f804e00442a2405180a24c3401380bd0022002446684f507560004466838d0d0a1d144fb8abf0a8e1b6c0a6819f0a29009e00880090022009c466930d12da02f403789f70a56153c0d5838d10c23da40dc81e280df009c028c5631595009e05e8a2b004e01bc03a812d00a227e456989a500ee308400d40518112014405e811d002201bc4b6802714ca154405788611ed201ec2c3801a811304b403a80bd023a0044037896d004e29942a888651db2217c4258a2b20fa022405d8401017e27dc52f8193158d02fe072940b134502ee03780bd004e299409680bb1456268c01d80771a4d02ee51580bd002201bc4b6812d023a009c532855110be20bc584807520fa02ec7fc8ac721ee297a05dca2b017a0044037896d025a04740138a650aa2217c4178b09011201d483e884b158e27dc52f92dd09320d3c87b408980c602f203ac011001101be00880090396009c05e811d145604b4000890712120224031933715964d3436a885f10ca41f43f88ed914be01bc01c80430c5203f405d8075020641541538abf12b60dda05dc12d00021cac6014075840606cc0d7829d00ea483a013ca2b0176009c4fb8011001202fc0de815d00ae00e409c904f0b0a448205fc0bd025a08e408e8011001215544328ed9021e038c52f4027825a004400480730022009c05e811d0aaa219476c810f01c600e40c18043023a009c2aa885f0fe2072c52f8629027240fc0c48abf13e2433436b82e0817b2b34008c011145602ee395812c8023004464189f68023000406c80730e7e04b4044890701760f8405e85950bfa02fc2968acb07e62c4c089880d00222b1c56486110fde4064201878d0f7a20bc3458f7d0a72108c38a8abe817f000405e80d900e600042fe80bb0b2a1cfc0968089120e0f843aa85490a0e23641f9871b08fa00ec6948b41101a204c56388490c221fbc80c84f91db2135c201914309d902f606c80730e7e04b4044871300662b1a05dc03b01763e1412081b919f102ee05e80bb0b363dfa05ec5070176130c51186ca817700ec68440b1840606b40d882b906060a72036c5730035019e08b803880ab1eac00d404f80f240c200dc01b009e091c549404f80aa013c54d405580360364000874702a604a411b83c90c22039402a8639112a225c3ca8809021a4ce405c838d1f7101564c788f311ea015400d80d9154a00043a3815302520f2402e94552671017607286110e8e08dc1dc88070ffe20143ca883311221fbc230863700da16ac2ff85fd21ae1744369887908621d84345840c80ab5184027800102c2054c14187471536092447b404f8066006a00ec65310ed006e0a9801d00360004550930d0182277c52588f511e6013a00ec0011542007454980d1154208e4000812900ba01540018067016202ec07086ff02da2652033c05500ba0074549801b12f6019c1ab8a168177038c0008613003a2a4c5508239025240ec74c891120de171c12c80be80bb006c00e8a93154208e400087450252272c4f5906f267236544f880e10dfe279c8be8715112a20cc02e4055803601540588067139502c6000801d152636544028891100e1e540948aa10e8a446c837821710ba45f47eb81711329019e00d801d152600040948aa1116e02c41f5405580360074550800100ce272c4f58963068a01540cb84f72012278c8ad89e680cf02ec1c68066817700745498aa1047200040948cb10e6640ec4038795017641bc42e8197132902ee00d8aa10163294c4bd852909ee) (ReplayFast.packedGroup 6 0x1ae400690af0032006a011c023048e00b40118053024e051451c811f00e6270c46a88d7192201540248a28805b2f74011c0231906014ca27897500a60044011811f147a0514119903b100a22443aa850711b21c6c23e88d511ae00b4519402380a6008c51c8145023e12144ae4023824e51649da80231471014e4ba801b120a4c340088353028a03640ce88cd00a64bac1c688070f5e270c3a581950f6628da029c0d91471012683f83a502e6007201dc2830eae0e947b18005041a0b0401d82dd0b7a188ca3b403b8eae3fa44289257282500ce72d8d111c3a0a4445382891b5d007600e8a5f0066286402c83a51201007600e803b0792027c02489cf26ee018c342818d250a32c42958146809300742a4930d00e601a41d480490a5229ac8b480dd03f212e40aa4049803a260401d809f090a0bd400d401d809200ec0298a6d285e0072024c9cf0076027c53681850a0e1d5411b80490036275c81d805300662394473871b13024d14533805d2055014e039804981b229b2016c05d0091007652d801d0072027c2418a67162629ac016949f139d00b636b912327d607f200ec09f08fa296c1c986d70e8608dc46288070ffe20143ca88330fe222440368611119645d47be80491eee2c2429c88e511ce17f404e802d00a616ac00e8fa5241e0dcc0998376803b17fc36b88bd003a448a036c48914cd01a60398033143201a4080805914b6027c0368071139901b69bb89ce80d3027c01d805914b601a40368a490036016452d806d11c623849a6885f0fe2072c0198a1900de0d8452a897f0162083a037c01b01ba016452d806d11c623849a6885f0fe208e40e586d7006628644bf80b1041e455c1bb8a5505c60a9c34c8bb50a624f1407282130416460c5308437211d01b6242839325c901a60198a19090a13d4034823900b2296c178801b072e01b40378cb10a5229aa036c3611e4901a653484f7130101660198a1900b250b453840598066286499d89cf14b6091c02c8a6d00da015202cc0331432016404080a1014e0d8c9e880a500d21852037ca5514b2298c111908a80d300cc50c8485020100ee0198101143100ce14180331302286403b809e806700cc50c806900de0ec41d283af003600ec1aa80fb01aa261c4b0807112f900ee019803b00362864682835f1fd2001416c8fc3003d01c6242805480df01bc034803b00e201d4a18803280eb341c00d807519f2055c0ec81dd01f6300c06a4075803648140268f8080e300cc50c80a5028625843a284850eae50c414b83db0686001410592d1226215b44e8406f806606040e580dd00763e546788f331a12337406e8cf1047e0274685910b23a901a60348033074a0ebc12389d314ba006c0198a190076260c1aa81571a0a1f041af910314ae0b94681406980663e4c5ee803b120a09ea019c09f143200cc03b8980806701a453680d914e2004411b800100de273c64a88070f2a1fbc0198a6680df01a46418a6c80d301a4000406d890a027a034c011013e01a40368f590046273a036c01100da2862034c011143201a4036c351003501a6008809f090a19ac45b852b028e29c2028cdf9000e35ca024c6110f99007e00c800d801a03a40288c9f00924c8400f84b700824e4c340801b1f2a45842ee82cf059201a41ee93d1074a04641c0802512de360c1838de480d3012400f84b700823e542ee86b10d4a1a048b08afb0b3603a49908b3d00a234946b9800b1bed00a6727800b1b01007e028801f058201249908e6d0035007e028800d00924c84074859b003e01047a6801b0bb201bc7a490d5283610f4166401f80a21324006c4b100921b0c02086b709ea03a4028859b193e141c036847d0886046c22b80c3001a0d9c0c68f9511d201c4234946b164e11b417c92bf005201a41058bbd229202cc1c682c118261f3c457400d8036014435b84b100da110c00f80e90d86003401b8c13062a35e46b68d7b1b0616c46bf4071a886506c5de82c10165007e036811b0d7a1b0c35b80510b6e11a400f88a500de006a036c6ab0d7a012436180410d6e01442288afb1f62458400d806d277211bc332806f810e00da036cc9f01d21b0c0248fb10d7a1aac283804108a22bec8b0821f09621adc028859b00da1b9c4748f6b057619b409782f9187211c40148069177a01d2036c5070d7a1aac020845115f612c4024805122c201b43328057029611e2036cc9f01d21b0c283821f00da060435e86ab0082114457d84b100921adc028859b00de30e406d82cd00e24f4403ac039089e07cc03c407180e634949a1406f825e124c0ac847f076901b635e86ab0082114457d80490d861adc0748051058202d4056806d059a43442204051a15e166c25f84c326be0d2400d80510eba459464188d9221a0e0c22185b301e1014625f805109864d7c00d8349284212e40238057002e04f40b1813b0cda01bc221847b041a3f0c8a492a703d101be16880b680a3166c25c807109860144a358131097e006c85794210cda458421a85fb058207a2028d0af0b6e007c02384b900e24a349028051019a0b040f5806ba0820192028c4c3097e0d2401f4017811a52b2003c0cd007a005c003814d097e014402684b50062141c02b802708a6115c0c1843500020dc40358073261a1c341d880ca80d7000c31786310bfa0da41c6803d0006)) (q (ReplayFast.packedGroup 6 0x4003868500e6002400185fd0bfe01040088c41073a34f46f6806d02fd002e71094ef1a11001e009800b00123f0c0118005000e0fbca36875717ba039c55840138036002c0048fc30046001412c80070d960d0c1f7946d1f2a01040a680010006004451194730e8e079c0398803100e0e743e487e310ce0a3c146831d01a61be445b80550091002e00480230012006c7ca8003001600b4020802b0106519401b8001000a17240a48ddd29b201f41f083f700260b04406867117ea017a005c01b0006007c73680c70d9600f402082c109ea023427780508013002402080170d621a9400585d90dfa43a200bc00b001242bc10f800b000e0024857942126be011400d8073002e0f743aa82b719062cd416a817503d1005e0058007001242bc9af8295008201140068057002e4f447ff8f3702564d0c1668d24802f015c0058007001242bca10935f00363e7c902813f03d219b416093f5016d004e78b856f2251002e004801b001a0064020800b0132131a007c06f12d1002e35b801e8013003c020802723fa004c1b0836305220024026946d007e027403b80168013004c148836306c20d0c00d80030002003c01391fd00e617fc39f8251008200f414180310cde12dc00488d91906454423e8443024a4aa4104802901361484019820d07a200844018e990fc60c74062800b1b5900ce4d189f7159614b497d4009807a003c000800900722c1c130805d0e410026009800f0082006c128802706c20d8c148803100ae0b1449f86d1000201d430981d3096e19bc1de8343000647f403985fd0bfe00f4141847d088600a404d800903f22ef48c9838d27de151402c8e988013074c03992a9037e00240c8831c806347f40398003007a51b41f78037008600ac37c92fb009e1d54641809716360242009c027008200f400780c7098612dc03080251a9e361472980d500263812013c00f004e00c4026946d05220d8c128801b006a03646418032806b00040138363003600c402080670c26003c02683ef00064b6c0358283007a00d41b083bd0686094402b8155025647f422b927100e617f401f837103860e3437c93370dea0162019c03d01ce4aa4902817528dd00c6035802706c6003c018868500e6006c0018041000217fc0449465052200f4141827d0066268c1ce808300a60202035c283000200f40208035004e003c035804d00ee059a01ac035024501de3aa8c8301ce0f8a035c02705220d8c1a18041001e100401e800104fa03544d18b451ffe26b2018c02700360104007807f0995009e03b800f00820a0401393f90d960c7c129803d0d0200c4035807908a901ae15b806a80f3015c0958155292e115c233837104d6113c1398d6a80ef003c0208281004e000c000831f00e617fc01e8283004a0354045802f00ee0424390407780060004007831f00e617fc141803d00820a0401380250116035439f93f90d96094c34080310146219c02483dd163a320c6928ca512d101264d981550336454c4d8403180ee01e403d4027a19a22a4013400f850600f40208003001e12f40b484b101d600c496d84430522046c22b803f05820254234832b0ff23bc201fc8cd007d003e00786bb05023fe4020803d00921a142839273010a015a024c00f0d760a047fc86b30d0a000c020803d000e00041c6808301a600e4024927b267604d4042c45702aa113c1b840498002000c003838d0106034c01c800f04a2010435986850d76141c08d8681010a055422981211a4a012421b8ed524b1003e020800728ca006c001803d05064b6c01b802b0106021c148946f0582027c195800e813f141c0134087800200f400d8003000e0104015808301a600e404682531cda3fbc944808705821d5c91593f5026902760228a2f0122320c00bc045058225cc5178017254d026e67c800b1a1d025ea3687550e6a1c6c43e409580361aec00186c325b6001c01b82c106fa5354a6c8de10df22d5c6428dc680df03540bb89b280db026c1fb8cdd101a072c4128111076901a61b1835f00461f0c0024067809a094c00383ef008a01bc09e8163007a0a440348067058251c4036946e801f17447e388791a12369c6e1800f1bb9020668480c51b4d01fe141836105223d240404043800600ac01b93c3008635d403f8d06812300f495385f502e902360208343018e00dc7369465062a0c241608094811733e46bb870f1af1021e6f78d730006380473682c1010e36fc37894de8107010401e8c2b1c220b040414089807a33e46c28d2d1aee033c1fb408580820212043c041018e39b4042c2c12476463c7d440839c42353c6c28d15142a3742040d46506fe535c0648ddc803b056400e407b8206007203cc2b5003901de12f801c80eb057400e407182720072037c45d003901b604b801c80d70b2c75b40699e960072010c0210039019e905801c80cb0b2c7f4406385660072023c2af0039005e0f584c307de005c023405d832201e202cc00100e61cfc0f383cd10061ffc88c87e308620c6432986910b52093c47e90d680131f943f1886710060f2c4fb8acd0012324202ac0770121012e2dc80548087003407c804a802f110c0b180430106005c07b8064808f00e40238163022e4a3403594ac802f011c046801700cd01562cc8106809f268c02789b280a70cac7e340498d4e125457d86ee805b) (q (ReplayFast.packedGroup 3 0x1c34280730002002400185c70d72012c35b803d004a001412393d1001e0072002c01b000e000c35c800d001231040098dee8007005c00385a10d0a002401180050036095c00a800b0006004412389ab00d2015c032829300b601ec031804700e22c8a001c0170036002c1a18001000e1a140398009000617f42ff8f950046001412c8041007a1cfc33783b9073a020c906862f0b92200c3ff87e3063a0c64017824f0032024c0f68e03118603541608b8310ee370a00cc6d3011d002e00480070b42095c00a8f950046001401e800b16521d5c0094017800e12f435986bb007a0024011800b0036004c01d83d88027) (ReplayFast.packedGroup 0 0x480071ff6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30585 : (runProg 6 (evenMask 217) (s30585,get4 s30585 0) p30585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h86 h88 h90 h100 h102 h106 h110 h118 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s30585 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z731 15),(R (R Z5149 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R (R Z6358 u24 24) u88 88),Z1765,Z1765⟩,⟨(R Z2774 u38 38),(R (R Z7511 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z166 u36 36),Z3810,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z969 u81 81),(R Z5517 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2039,(R Z6555 u110 110),Z2039,Z2039⟩,⟨(R u124 (R u106 Z2994 106) 124),Z7640,(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨Z353,(R (R Z4476 u36 36) u100 100),Z353,Z353⟩,⟨(R (R Z1286 u81 81) u90 90),Z5853,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u106 Z2269 106),(R (R Z6779 u24 24) u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3200⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4956 u36 36) u76 76) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1491,Z6107,Z1491,Z1491⟩,⟨(R u113 Z2532 113),(R (R Z7090 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z754 79),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,(R (R Z6381 u24 24) u88 88),Z1817,Z1817⟩,⟨(R u127 Z2846 127),(R (R Z7528 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3848,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u82 Z1012 82),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z2107 u42 42),Z6600,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3062 127),Z7717,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z402 u88 88),Z4636,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1343,(R (R Z5973 u24 24) u88 88),Z1343,Z1343⟩,⟨(R Z2343 u110 110),(R Z6825 u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u127 Z3250 127)⟩,⟨⟨Z590,(R Z5001 u76 76),Z590,Z590⟩,⟨Z1519,Z6148,Z1519,Z1519⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7307 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z788 79),Z5306,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1923,(R (R Z6400 u24 24) u88 88),Z1923,Z1923⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7545 u24 24) u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4081 u36 36) u76 76) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R (R Z5668 u36 36) u100 100),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u106 Z2178 106),Z6636,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u124 Z3116 124)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R Z6013 u110 110),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6949 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z657 79),(R Z5059 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6264,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z938,Z5456,Z938,Z938⟩,⟨Z2002,Z6492,Z2002,Z2002⟩,⟨(R u113 Z2947 113),(R (R (R Z7561 u24 24) u88 88) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4325,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1181,(R (R Z5774 u36 36) u100 100),Z1181,Z1181⟩,⟨Z2212,(R Z6691 u110 110),Z2212,Z2212⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z485 u42 42),(R Z4906 u76 76),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u124 Z1429 124),Z6054,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u49 Z2509 49),(R Z6980 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3318⟩,⟨⟨Z692,(R Z5107 u90 90),Z692,Z692⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6311,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2696 u100 100),(R (R Z7495 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z742 79),(R (R Z5154 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1787 u36 36),(R (R Z6364 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7515 u24 24) u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z188 u76 76),Z3816,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z980,(R Z5524 u90 90),Z980,Z980⟩,⟨(R u102 Z2058 102),(R Z6563 u118 118),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3018,(R Z7665 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z366,(R (R Z4515 u36 36) u100 100),Z366,Z366⟩,⟨Z1292,Z5890,Z1292,Z1292⟩,⟨Z2295,(R (R Z6796 u24 24) u88 88),Z2295,Z2295⟩,(R Z3226 u110 110)⟩,⟨⟨Z574,(R (R Z4966 u76 76) u90 90),Z574,Z574⟩,⟨Z1497,(R (R Z6115 u24 24) u88 88),Z1497,Z1497⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7094 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3378⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3666,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z759 15),(R (R Z5248 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1892 u38 38),(R (R (R Z6388 u24 24) u88 88) u110 110),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2852 127),(R (R Z7532 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1046 u22 22),(R Z5576 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2113 106),Z6608,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u124 Z3101 124),(R Z7729 u110 110),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z406,(R Z4740 u76 76),Z406,Z406⟩,⟨Z1356,Z5980,Z1356,Z1356⟩,⟨Z2351,(R Z6874 u110 110),Z2351,Z2351⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z621 15),(R Z5009 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u86 Z1534 86),Z6159,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2596 49),(R (R Z7311 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3729,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z810 u76 76),(R Z5420 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1963 102),Z6416,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z7549 u24 24) u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4135 u90 90),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5711 u36 36) u100 100),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6647 u118 118),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R u124 Z3120 124)⟩,⟨⟨(R u65 Z452 65),(R (R Z4849 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1397,(R Z6023 u118 118),Z1397,Z1397⟩,⟨Z2454,(R (R Z6953 u24 24) u88 88),Z2454,Z2454⟩,(R u63 Z3274 63)⟩,⟨⟨Z669,Z5072,Z669,Z669⟩,⟨Z1606,(R Z6279 u110 110),Z1606,Z1606⟩,⟨Z2654,(R (R Z7404 u24 24) u88 88),Z2654,Z2654⟩,Z3510⟩⟩,⟨⟨⟨Z139,Z3763,Z139,Z139⟩,⟨Z948,(R (R Z5467 u36 36) u100 100),Z948,Z948⟩,⟨Z2009,Z6516,Z2009,Z2009⟩,⟨(R u113 Z2956 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4332 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1242,(R (R Z5779 u36 36) u100 100),Z1242,Z1242⟩,⟨Z2230,(R Z6703 u118 118),Z2230,Z2230⟩,(R u127 Z3164 127)⟩,⟨⟨Z512,(R (R (R Z4911 u36 36) u76 76) u100 100),Z512,Z512⟩,⟨Z1452,Z6068,Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z6989,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3323⟩,⟨⟨Z702,(R Z5112 u90 90),Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6323,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R (R (R Z7499 u24 24) u88 88) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z746 79),Z5187,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,(R (R Z6371 u24 24) u88 88),Z1808,Z1808⟩,⟨(R u63 Z2814 63),(R (R Z7519 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3829,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u82 Z998 82),(R Z5531 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u102 Z2071 102),Z6572,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u63 Z3037 63),(R (R Z7683 u110 110) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4572 u36 36) u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1300,Z5934,Z1300,Z1300⟩,⟨Z2316,(R (R Z6801 u24 24) u88 88),Z2316,Z2316⟩,(R u63 Z3232 63)⟩,⟨⟨Z580,(R (R Z4975 u76 76) u90 90),Z580,Z580⟩,⟨Z1503,Z6131,Z1503,Z1503⟩,⟨(R u49 Z2544 49),(R Z7114 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z763 15),Z5265,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1897,(R (R Z6392 u24 24) u88 88),Z1897,Z1897⟩,⟨Z2870,(R (R (R Z7537 u24 24) u88 88) u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1052 86),Z5587,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2164 106),(R Z6616 u110 110),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u124 Z3108 124),(R Z7768 u118 118),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4754 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,Z5991,Z1369,Z1369⟩,⟨(R (R Z2369 u38 38) u42 42),Z6894,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5016 u36 36) u76 76) u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u86 Z1541 86),Z6236,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2610 49),(R (R (R Z7316 u24 24) u88 88) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3742,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 (R u82 Z902 82) 86),(R Z5427 u90 90),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6450,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u49 Z2926 49),(R (R (R Z7553 u24 24) u88 88) u110 110),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4197 u90 90),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1153 u24 24),(R (R Z5716 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,(R Z6659 u110 110),Z2189,Z2189⟩,Z3124⟩,⟨⟨Z462,(R (R Z4863 u36 36) u100 100),Z462,Z462⟩,⟨Z1405,Z6032,Z1405,Z1405⟩,⟨Z2477,(R (R (R Z6957 u24 24) u88 88) u118 118),Z2477,Z2477⟩,(R u127 Z3294 127)⟩,⟨⟨Z678,Z5096,Z678,Z678⟩,⟨(R Z1630 u24 24),(R Z6288 u118 118),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R Z7408 u24 24) u88 88),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,Z3522⟩⟩,⟨⟨⟨Z149,Z3769,Z149,Z149⟩,⟨Z952,(R (R Z5472 u36 36) u100 100),Z952,Z952⟩,⟨Z2019,Z6539,Z2019,Z2019⟩,⟨Z2972,Z7577,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z334 79),(R Z4371 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1259,(R (R Z5785 u36 36) u100 100),Z1259,Z1259⟩,⟨Z2240,(R (R Z6717 u24 24) u88 88),Z2240,Z2240⟩,Z3177⟩,⟨⟨(R u15 Z519 15),(R (R Z4923 u76 76) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1465,Z6080,Z1465,Z1465⟩,⟨(R u49 Z2521 49),(R (R Z7082 u24 24) u88 88),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3327⟩,⟨⟨Z718,Z5127,Z718,Z718⟩,⟨Z1712,(R Z6342 u118 118),Z1712,Z1712⟩,⟨(R u113 Z2738 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z750 79),(R (R Z5212 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1812 u100 100),(R (R Z6375 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2834 127),(R (R Z7524 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3842,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1005,(R Z5541 u90 90),Z1005,Z1005⟩,⟨Z2083,(R Z6588 u110 110),Z2083,Z2083⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7701 u110 110),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z394,(R (R Z4580 u36 36) u100 100),Z394,Z394⟩,⟨(R Z1310 u18 18),Z5959,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2338,(R (R Z6805 u24 24) u88 88),Z2338,Z2338⟩,(R u63 Z3238 63)⟩,⟨⟨Z586,(R Z4987 u76 76),Z586,Z586⟩,⟨Z1510,Z6139,Z1510,Z1510⟩,⟨(R u113 Z2569 113),Z7127,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z767 15),(R (R Z5273 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1905 102),(R (R (R Z6396 u24 24) u88 88) u118 118),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2884 u24 24),(R (R Z7541 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨(R u86 Z1059 86),(R (R Z5613 u36 36) u100 100),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2171 106),(R Z6624 u118 118),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u124 Z3112 124)⟩,⟨⟨(R u65 Z434 65),Z4780,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,Z6000,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6932 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z646 79),(R Z5032 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6248,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2624 113),Z7334,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3747,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z917,Z5443,Z917,Z917⟩,⟨Z1978,Z6468,Z1978,Z1978⟩,⟨(R u49 Z2932 49),(R (R (R Z7557 u24 24) u88 88) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4216 u36 36) u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1176 u88 88),(R (R Z5763 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2198,Z6672,Z2198,Z2198⟩,(R u63 Z3137 63)⟩,⟨⟨(R Z481 u42 42),Z4882,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1417 u60 60),(R (R Z6045 u24 24) u88 88),(R Z1417 u60 60),(R Z1417 u60 60)⟩,⟨(R Z2501 u110 110),Z6974,(R Z2501 u110 110),(R Z2501 u110 110)⟩,(R u127 Z3298 127)⟩,⟨⟨Z688,(R Z5102 u90 90),Z688,Z688⟩,⟨(R Z1654 u88 88),Z6304,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u124 Z2682 124),(R (R Z7489 u24 24) u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩,Z3542⟩⟩,⟨⟨⟨Z162,Z3793,Z162,Z162⟩,⟨(R Z964 u81 81),(R Z5509 u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2028,Z6544,Z2028,Z2028⟩,⟨(R (R Z2989 u42 42) u60 60),Z7635,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4399 u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1280,Z5827,Z1280,Z1280⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R Z6734 u24 24) u88 88),(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,Z3194⟩,⟨⟨(R u79 Z551 79),(R Z4936 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,Z6090,Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3353⟩,⟨⟨(R Z722 u110 110),Z5143,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6350 u24 24) u88 88),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2745 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z732 15),(R (R Z5151 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1782,(R (R Z6360 u24 24) u88 88),Z1782,Z1782⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7512 u24 24) u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z167 u36 36),Z3811,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z970,(R Z5518 u90 90),Z970,Z970⟩,⟨Z2040,(R Z6556 u110 110),Z2040,Z2040⟩,⟨(R u124 Z3002 124),(R Z7641 u118 118),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z354,Z4484,Z354,Z354⟩,⟨(R Z1287 u81 81),Z5863,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u124 (R u106 Z2271 106) 124),(R (R Z6793 u24 24) u88 88),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3201⟩,⟨⟨Z567,(R Z4962 u76 76),Z567,Z567⟩,⟨Z1494,Z6108,Z1494,Z1494⟩,⟨(R u113 Z2534 113),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),(R Z5231 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,(R (R Z6382 u24 24) u88 88),Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R (R (R Z7529 u24 24) u88 88) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3854,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1016,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1016,Z1016⟩,⟨(R Z2108 u42 42),Z6603,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3063 127),(R Z7719 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z403 u88 88),Z4696,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1349,(R (R Z5974 u24 24) u88 88),Z1349,Z1349⟩,⟨(R Z2344 u110 110),(R Z6827 u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3251 127)⟩,⟨⟨Z591,(R (R (R Z5002 u36 36) u76 76) u100 100),Z591,Z591⟩,⟨(R Z1525 u22 22),Z6151,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7308 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3722,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z792 79),Z5309,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1951 102),Z6404,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7546 u24 24) u88 88),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4083 u36 36) u76 76) u100 100),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z5669 u36 36) u100 100),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u106 Z2182 106),(R Z6639 u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u124 Z3117 124)⟩,⟨⟨(R u65 Z447 65),(R Z4822 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R Z6015 u110 110),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6950 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z658 79),(R (R Z5063 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6268,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z940,Z5459,Z940,Z940⟩,⟨Z2004,Z6500,Z2004,Z2004⟩,⟨(R u113 Z2952 113),(R (R (R (R Z7562 u24 24) u88 88) u110 110) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4327,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,(R (R Z5775 u36 36) u100 100),Z1235,Z1235⟩,⟨Z2214,(R (R Z6695 u110 110) u118 118),Z2214,Z2214⟩,(R u127 Z3154 127)⟩,⟨⟨(R u106 Z492 106),(R (R Z4907 u76 76) u90 90),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u124 Z1438 124),Z6056,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u49 Z2510 49),Z6984,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3319⟩,⟨⟨Z694,(R Z5109 u90 90),Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6312,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,(R (R Z7496 u24 24) u88 88),Z2700,Z2700⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z743 79),(R (R Z5156 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),(R (R Z6366 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,(R (R Z7516 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3817,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z990,(R Z5526 u90 90),Z990,Z990⟩,⟨(R u102 Z2059 102),(R Z6564 u118 118),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z3030 63),(R Z7674 u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4516 u36 36) u100 100),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1294,(R (R Z5899 u24 24) u88 88),Z1294,Z1294⟩,⟨Z2300,(R (R Z6798 u24 24) u88 88),Z2300,Z2300⟩,(R (R Z3227 u110 110) u118 118)⟩,⟨⟨Z576,(R (R Z4967 u76 76) u90 90),Z576,Z576⟩,⟨Z1499,(R (R Z6116 u24 24) u88 88),Z1499,Z1499⟩,⟨Z2541,Z7095,Z2541,Z2541⟩,Z3380⟩⟩,⟨⟨⟨Z35,Z3668,Z35,Z35⟩,⟨(R u15 Z760 15),(R (R Z5258 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1893 u38 38),(R (R Z6389 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2855,(R (R Z7534 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1048 u22 22),(R Z5577 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2115 106),Z6611,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u124 Z3105 124),(R Z7763 u110 110),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1364,Z5984,Z1364,Z1364⟩,⟨Z2352,(R Z6876 u118 118),Z2352,Z2352⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z622 15),(R Z5011 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1535 86),(R Z6163 u118 118),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2597 49),(R (R Z7313 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3452⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z6419,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨Z2912,(R (R (R Z7550 u24 24) u88 88) u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4152 u36 36) u100 100),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1129,(R (R Z5712 u36 36) u100 100),Z1129,Z1129⟩,⟨(R u106 Z2186 106),(R Z6648 u118 118),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u124 Z3121 124)⟩,⟨⟨Z455,Z4855,Z455,Z455⟩,⟨Z1399,(R Z6024 u118 118),Z1399,Z1399⟩,⟨Z2465,(R (R Z6954 u24 24) u88 88),Z2465,Z2465⟩,(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨Z671,(R Z5088 u90 90),Z671,Z671⟩,⟨(R Z1627 u24 24),(R Z6280 u110 110),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2668 u36 36) u60 60),(R (R Z7405 u24 24) u88 88),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3764,Z141,Z141⟩,⟨Z949,(R (R Z5468 u36 36) u100 100),Z949,Z949⟩,⟨Z2010,Z6522,Z2010,Z2010⟩,⟨(R u113 Z2958 113),(R (R (R Z7566 u24 24) u88 88) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4357,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1247,(R (R Z5780 u36 36) u100 100),Z1247,Z1247⟩,⟨Z2236,(R Z6710 u118 118),Z2236,Z2236⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z513 15),(R Z4916 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1454,Z6071,Z1454,Z1454⟩,⟨(R u49 Z2516 49),(R Z7018 u110 110),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3324⟩,⟨⟨Z703,(R Z5114 u90 90),Z703,Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6326,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z7500 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z5189,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R (R Z6372 u24 24) u88 88),Z1809,Z1809⟩,⟨(R u63 Z2815 63),(R (R (R Z7520 u24 24) u88 88) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3830,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u82 Z999 82),(R (R (R Z5532 u36 36) u90 90) u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u102 Z2072 102),Z6580,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7684 u110 110),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z383,(R (R Z4576 u36 36) u100 100),Z383,Z383⟩,⟨Z1301,Z5954,Z1301,Z1301⟩,⟨Z2317,(R (R (R Z6802 u24 24) u88 88) u110 110),Z2317,Z2317⟩,(R u63 Z3233 63)⟩,⟨⟨Z581,(R (R Z4976 u76 76) u90 90),Z581,Z581⟩,⟨Z1504,Z6132,Z1504,Z1504⟩,⟨(R u49 Z2546 49),Z7117,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z764 15),(R (R Z5269 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1899 102),(R (R (R Z6393 u24 24) u88 88) u118 118),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2871,(R (R Z7538 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1053 86),(R (R Z5598 u36 36) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u106 Z2165 106),Z6619,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u124 Z3109 124),(R Z7846 u118 118),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u1 Z423 1),Z4757,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1371,Z5992,Z1371,Z1371⟩,⟨(R (R Z2370 u38 38) u42 42),Z6896,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z633 15),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u86 Z1546 86),(R (R Z6238 u24 24) u88 88),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2621 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3743,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 (R u82 Z903 82) 86),(R Z5430 u90 90),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6456,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u49 Z2927 49),(R (R Z7554 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4199 u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1154 u24 24),Z5746,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,(R Z6660 u110 110),Z2191,Z2191⟩,(R u63 Z3125 63)⟩,⟨⟨Z465,(R (R Z4864 u36 36) u100 100),Z465,Z465⟩,⟨Z1406,Z6039,Z1406,Z1406⟩,⟨Z2478,(R (R Z6958 u24 24) u88 88),Z2478,Z2478⟩,(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨Z680,Z5098,Z680,Z680⟩,⟨(R Z1631 u24 24),Z6292,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2672 u36 36) u60 60),(R (R (R Z7409 u24 24) u88 88) u118 118),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,Z3524⟩⟩,⟨⟨⟨Z152,Z3771,Z152,Z152⟩,⟨Z953,Z5484,Z953,Z953⟩,⟨Z2024,Z6540,Z2024,Z2024⟩,⟨(R (R Z2986 u42 42) u60 60),(R Z7584 u110 110),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4381 u36 36) u90 90) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1260,(R (R Z5787 u36 36) u100 100),Z1260,Z1260⟩,⟨Z2241,Z6719,Z2241,Z2241⟩,Z3182⟩,⟨⟨(R u15 Z524 15),(R Z4926 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1469,Z6083,Z1469,Z1469⟩,⟨(R u49 Z2524 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3328⟩,⟨⟨(R Z719 u110 110),(R (R Z5128 u36 36) u100 100),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z6343 u118 118),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2739 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z751 79),(R Z5222 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1813 u100 100),(R (R Z6376 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2837 127),(R (R Z7525 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3843,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1006,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1006,Z1006⟩,⟨Z2096,(R Z6594 u118 118),Z2096,Z2096⟩,⟨(R u127 Z3056 127),Z7712,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z397,(R (R Z4585 u36 36) u100 100),Z397,Z397⟩,⟨(R Z1313 u18 18),Z5960,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2339,Z6806,Z2339,Z2339⟩,(R u63 Z3247 63)⟩,⟨⟨Z587,(R Z4991 u76 76),Z587,Z587⟩,⟨Z1512,Z6140,Z1512,Z1512⟩,⟨(R u113 Z2570 113),(R Z7154 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z768 15),(R (R Z5274 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1906 102),(R (R Z6397 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2885 u24 24),(R (R (R Z7542 u24 24) u88 88) u110 110),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z249,Z3886,Z249,Z249⟩,⟨Z1063,(R (R Z5614 u36 36) u100 100),Z1063,Z1063⟩,⟨(R u106 Z2172 106),Z6628,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u124 Z3113 124)⟩,⟨⟨(R u65 Z437 65),(R (R Z4803 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,Z6004,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6946 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z647 79),(R Z5047 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6252,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R Z7349 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3749,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z922,(R (R Z5444 u36 36) u100 100),Z922,Z922⟩,⟨Z1989,Z6472,Z1989,Z1989⟩,⟨(R u113 Z2940 113),(R (R Z7558 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4313 u90 90),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R Z1177 u88 88),(R (R Z5764 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2203,(R Z6675 u110 110),Z2203,Z2203⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z482 u42 42),Z4900,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1418 u60 60),(R (R Z6046 u24 24) u88 88),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2502 u110 110),Z6976,(R Z2502 u110 110),(R Z2502 u110 110)⟩,(R u127 Z3299 127)⟩,⟨⟨Z689,(R Z5103 u90 90),Z689,Z689⟩,⟨(R Z1656 u88 88),Z6306,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u124 Z2684 124),(R (R Z7490 u24 24) u88 88),(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3543⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3794,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z965 u81 81),(R Z5510 u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2029,Z6547,Z2029,Z2029⟩,⟨(R Z2990 u42 42),Z7636,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4419 u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5828,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6737,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3195⟩,⟨⟨(R u79 Z555 79),(R (R Z4952 u76 76) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1479,Z6091,Z1479,Z1479⟩,⟨(R u113 Z2528 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3355⟩,⟨⟨(R Z723 u110 110),Z5144,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6352 u24 24) u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2750 u118 118),(R (R (R Z7508 u24 24) u88 88) u110 110),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z735 15),(R (R Z5152 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1783,(R (R Z6362 u24 24) u88 88),Z1783,Z1783⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7513 u24 24) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z173,Z3813,Z173,Z173⟩,⟨Z978,(R Z5520 u90 90),Z978,Z978⟩,⟨Z2050,Z6558,Z2050,Z2050⟩,⟨(R u124 (R u106 Z3003 106) 124),Z7642,(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨Z357,Z4500,Z357,Z357⟩,⟨Z1289,Z5867,Z1289,Z1289⟩,⟨(R u124 Z2274 124),(R (R Z6794 u24 24) u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R (R Z3224 u110 110) u118 118)⟩,⟨⟨Z569,(R Z4963 u76 76),Z569,Z569⟩,⟨Z1495,Z6112,Z1495,Z1495⟩,⟨(R u113 Z2535 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z757 79),(R Z5234 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1886,(R (R (R Z6386 u24 24) u88 88) u110 110),Z1886,Z1886⟩,⟨(R u127 Z2849 127),(R (R Z7530 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3861,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1021 u88 88),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u106 Z2110 106),Z6604,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u124 Z3099 124),(R Z7723 u110 110),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4733 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1350,(R (R Z5975 u24 24) u88 88),Z1350,Z1350⟩,⟨(R Z2345 u110 110),Z6834,(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3252 127)⟩,⟨⟨Z618,(R Z5007 u76 76),Z618,Z618⟩,⟨(R u86 Z1528 86),(R Z6155 u110 110),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2594,(R (R Z7309 u24 24) u88 88),Z2594,Z2594⟩,Z3434⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3724,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z793 79),(R Z5418 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1954 102),Z6410,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z7547 u24 24) u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4084 u36 36) u76 76) u100 100),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1110 86),(R (R Z5671 u36 36) u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6640 u110 110),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R u124 Z3118 124)⟩,⟨⟨(R u65 Z449 65),(R Z4825 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,(R Z6016 u110 110),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6951 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z659 79),Z5068,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6272,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R (R Z7402 u24 24) u88 88),Z2645,Z2645⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z941,Z5463,Z941,Z941⟩,⟨Z2006,Z6503,Z2006,Z2006⟩,⟨(R u113 Z2953 113),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4329 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1236,(R (R Z5776 u36 36) u100 100),Z1236,Z1236⟩,⟨Z2217,(R (R Z6696 u110 110) u118 118),Z2217,Z2217⟩,(R u127 Z3162 127)⟩,⟨⟨(R u106 Z503 106),(R Z4908 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1441 u76 76) u90 90),Z6063,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2511 49),Z6985,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3320⟩,⟨⟨Z695,(R Z5110 u90 90),Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6316,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2701 49),(R (R (R Z7497 u24 24) u88 88) u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z744 79),Z5167,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),(R (R Z6368 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2808 63),(R (R Z7517 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z190 u100 100),Z3823,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5527 u90 90),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u102 Z2060 102),Z6566,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z3031 63),(R Z7676 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4560 u36 36) u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1295,Z5918,Z1295,Z1295⟩,⟨Z2304,(R (R Z6799 u24 24) u88 88),Z2304,Z2304⟩,(R (R Z3228 u110 110) u118 118)⟩,⟨⟨Z577,(R (R Z4968 u76 76) u90 90),Z577,Z577⟩,⟨Z1500,Z6120,Z1500,Z1500⟩,⟨(R u49 Z2542 49),Z7096,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z761 15),Z5260,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1894 u38 38),(R (R Z6390 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2859,(R (R (R Z7535 u24 24) u88 88) u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1049,(R Z5580 u90 90),Z1049,Z1049⟩,⟨(R u106 Z2116 106),Z6612,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u124 Z3106 124),(R Z7766 u118 118),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4747 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1366,Z5986,Z1366,Z1366⟩,⟨Z2358,(R (R Z6887 u24 24) u88 88),Z2358,Z2358⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1536,(R Z6164 u118 118),Z1536,Z1536⟩,⟨(R u49 Z2598 49),(R (R Z7314 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5425 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6428,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u49 Z2920 49),(R (R Z7551 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z281 86),Z4172,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1142,(R (R Z5713 u36 36) u100 100),Z1142,Z1142⟩,⟨(R (R u106 Z2187 106) u110 110),Z6652,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u124 Z3122 124)⟩,⟨⟨Z459,(R (R Z4860 u36 36) u100 100),Z459,Z459⟩,⟨Z1400,Z6028,Z1400,Z1400⟩,⟨Z2467,(R (R (R Z6955 u24 24) u88 88) u110 110),Z2467,Z2467⟩,(R u127 Z3292 127)⟩,⟨⟨Z676,Z5091,Z676,Z676⟩,⟨(R Z1628 u24 24),Z6284,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2669 u60 60),(R (R Z7406 u24 24) u88 88),(R Z2669 u60 60),(R Z2669 u60 60)⟩,Z3519⟩⟩,⟨⟨⟨Z146,Z3765,Z146,Z146⟩,⟨Z950,(R (R Z5469 u36 36) u100 100),Z950,Z950⟩,⟨Z2013,(R Z6527 u118 118),Z2013,Z2013⟩,⟨Z2961,Z7567,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z4359,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1248,(R (R Z5782 u36 36) u100 100),Z1248,Z1248⟩,⟨Z2237,(R Z6712 u118 118),Z2237,Z2237⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z517 15),(R Z4917 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1455,Z6075,Z1455,Z1455⟩,⟨(R u49 Z2517 49),(R (R Z7054 u24 24) u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3325⟩,⟨⟨Z708,Z5116,Z708,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6328,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2718 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z5191,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1810,(R (R Z6373 u24 24) u88 88),Z1810,Z1810⟩,⟨(R u63 Z2824 63),(R (R Z7521 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z194,Z3831,Z194,Z194⟩,⟨(R u82 Z1000 82),(R Z5537 u90 90),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2076,Z6584,Z2076,Z2076⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7685 u118 118),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z386,(R (R Z4577 u36 36) u100 100),Z386,Z386⟩,⟨Z1304,Z5955,Z1304,Z1304⟩,⟨Z2318,(R (R Z6803 u24 24) u88 88),Z2318,Z2318⟩,(R u63 Z3234 63)⟩,⟨⟨Z582,(R (R Z4978 u76 76) u90 90),Z582,Z582⟩,⟨Z1506,Z6135,Z1506,Z1506⟩,⟨(R u49 Z2547 49),Z7121,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z765 15),(R (R Z5271 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1900 102),(R (R (R Z6394 u24 24) u88 88) u118 118),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2882 u24 24),(R (R Z7539 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1057 86),(R (R Z5609 u36 36) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2166 106),(R Z6622 u118 118),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u124 Z3110 124),(R Z7852 u118 118),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4758 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1375,Z5996,Z1375,Z1375⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6897 u110 110),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1549 u90 90),(R (R Z6240 u24 24) u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2622 113),(R (R (R Z7318 u24 24) u88 88) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3745,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 (R u82 Z909 82) 86),Z5432,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z6460,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u49 Z2929 49),(R (R (R Z7555 u24 24) u88 88) u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z4213 u36 36) u100 100),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1167,Z5751,Z1167,Z1167⟩,⟨Z2193,(R Z6667 u118 118),Z2193,Z2193⟩,(R u63 Z3127 63)⟩,⟨⟨Z470,(R (R Z4865 u36 36) u100 100),Z470,Z470⟩,⟨Z1408,Z6040,Z1408,Z1408⟩,⟨Z2479,Z6960,Z2479,Z2479⟩,(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨Z682,Z5099,Z682,Z682⟩,⟨Z1644,(R (R Z6294 u24 24) u88 88),Z1644,Z1644⟩,⟨(R (R Z2673 u36 36) u60 60),(R (R Z7410 u24 24) u88 88),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,Z3525⟩⟩,⟨⟨⟨Z153,Z3773,Z153,Z153⟩,⟨Z960,Z5503,Z960,Z960⟩,⟨Z2025,Z6542,Z2025,Z2025⟩,⟨(R Z2987 u60 60),Z7587,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4383 u36 36) u90 90) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1273,Z5824,Z1273,Z1273⟩,⟨Z2242,Z6726,Z2242,Z2242⟩,Z3185⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,Z6084,Z1470,Z1470⟩,⟨(R u113 Z2525 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3351⟩,⟨⟨(R Z720 u110 110),Z5137,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6348,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2743 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z752 79),(R Z5223 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1814 u100 100),(R (R Z6378 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2840 127),(R (R Z7526 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3845,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u82 Z1010 82),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2104 u42 42),(R Z6595 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3057 127),(R Z7714 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4587 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1314 u18 18),Z5968,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2340,Z6813,Z2340,Z2340⟩,(R u127 Z3248 127)⟩,⟨⟨Z588,(R (R (R Z4992 u36 36) u76 76) u100 100),Z588,Z588⟩,⟨Z1513,Z6143,Z1513,Z1513⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z7165 u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3415⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3703,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z786 79),(R (R Z5276 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1907 102),(R (R Z6398 u24 24) u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2891,(R (R Z7543 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨Z258,(R (R Z3934 u36 36) u100 100),Z258,Z258⟩,⟨Z1065,(R (R Z5616 u36 36) u100 100),Z1065,Z1065⟩,⟨(R u106 Z2176 106),Z6631,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u124 Z3114 124)⟩,⟨⟨(R u65 Z440 65),Z4810,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,Z6008,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6947 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3264⟩,⟨⟨(R u79 Z648 79),(R Z5050 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6256,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z7398 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z924,Z5450,Z924,Z924⟩,⟨Z1990,Z6476,Z1990,Z1990⟩,⟨(R u113 Z2943 113),(R (R (R Z7559 u24 24) u88 88) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4315 u90 90),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1179 u88 88),(R (R Z5765 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2204,(R Z6676 u110 110),Z2204,Z2204⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z483 u42 42),Z4902,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1425,(R (R Z6047 u24 24) u88 88),Z1425,Z1425⟩,⟨(R Z2503 u110 110),Z6977,(R Z2503 u110 110),(R Z2503 u110 110)⟩,(R u127 Z3300 127)⟩,⟨⟨Z690,(R Z5104 u90 90),Z690,Z690⟩,⟨(R Z1657 u88 88),Z6308,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u124 Z2688 124),(R (R Z7491 u24 24) u88 88),(R u124 Z2688 124),(R u124 Z2688 124)⟩,Z3553⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3797,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z966 u81 81),(R (R (R Z5511 u36 36) u90 90) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2030,Z6548,Z2030,Z2030⟩,⟨(R (R Z2991 u42 42) u60 60),Z7638,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4431 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5834,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R Z6746 u118 118),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,Z3196⟩,⟨⟨(R u79 Z556 79),(R Z4954 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1480,(R Z6094 u118 118),Z1480,Z1480⟩,⟨(R u113 Z2530 113),(R (R Z7088 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3357⟩,⟨⟨(R u15 Z727 15),Z5145,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z6354 u24 24) u88 88),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2755,(R (R Z7509 u24 24) u88 88),Z2755,Z2755⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z741 15),(R (R Z5153 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1786 u36 36),(R (R Z6363 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7514 u24 24) u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z179,Z3814,Z179,Z179⟩,⟨Z979,(R (R (R Z5522 u36 36) u90 90) u100 100),Z979,Z979⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6562 u118 118),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u124 (R u106 Z3005 106) 124),Z7661,(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨Z364,(R (R Z4513 u36 36) u100 100),Z364,Z364⟩,⟨Z1291,Z5870,Z1291,Z1291⟩,⟨(R u124 (R u106 Z2280 106) 124),(R (R Z6795 u24 24) u88 88),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,(R Z3225 u118 118)⟩,⟨⟨Z573,(R Z4965 u76 76),Z573,Z573⟩,⟨Z1496,(R (R Z6114 u24 24) u88 88),Z1496,Z1496⟩,⟨(R u113 Z2537 113),(R (R (R Z7093 u24 24) u88 88) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z758,(R (R Z5237 u36 36) u100 100),Z758,Z758⟩,⟨Z1887,(R (R (R Z6387 u24 24) u88 88) u110 110),Z1887,Z1887⟩,⟨(R u127 Z2850 127),(R (R Z7531 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1023,(R Z5565 u90 90),Z1023,Z1023⟩,⟨(R u106 Z2112 106),Z6607,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u124 Z3100 124),(R Z7727 u110 110),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4737 u76 76) u90 90),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1351,(R (R Z5976 u24 24) u88 88),Z1351,Z1351⟩,⟨Z2347,(R Z6852 u110 110),Z2347,Z2347⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z619 15),(R Z5008 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1530,(R Z6156 u110 110),Z1530,Z1530⟩,⟨(R u49 Z2595 49),(R (R Z7310 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z794 79),(R Z5419 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1957 102),Z6412,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2910 u88 88),(R (R (R Z7548 u24 24) u88 88) u110 110),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4133 u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z5709 u36 36) u100 100),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6646 u118 118),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R u124 Z3119 124)⟩,⟨⟨(R u65 Z450 65),(R (R Z4828 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1396,(R Z6022 u118 118),Z1396,Z1396⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6952 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z660 79),Z5069,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6276,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,(R (R Z7403 u24 24) u88 88),Z2647,Z2647⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z943,(R (R Z5465 u36 36) u100 100),Z943,Z943⟩,⟨Z2007,Z6507,Z2007,Z2007⟩,⟨(R u113 Z2955 113),(R (R (R Z7564 u24 24) u88 88) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4331 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1241,(R (R Z5778 u36 36) u100 100),Z1241,Z1241⟩,⟨Z2224,(R Z6702 u118 118),Z2224,Z2224⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4910 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1447,Z6067,Z1447,Z1447⟩,⟨(R u49 Z2514 49),Z6986,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3321⟩,⟨⟨Z697,(R Z5111 u90 90),Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6319,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2705 49),(R (R Z7498 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z745 79),Z5184,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1791,(R (R Z6370 u24 24) u88 88),Z1791,Z1791⟩,⟨(R u63 Z2811 63),(R (R (R Z7518 u24 24) u88 88) u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3826,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z5528 u90 90),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u102 Z2070 102),Z6568,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u63 Z3036 63),(R Z7678 u110 110),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4568 u36 36) u100 100),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1298,Z5930,Z1298,Z1298⟩,⟨Z2314,(R (R Z6800 u24 24) u88 88),Z2314,Z2314⟩,(R (R Z3229 u110 110) u118 118)⟩,⟨⟨Z579,(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),Z579,Z579⟩,⟨Z1501,Z6124,Z1501,Z1501⟩,⟨(R u49 Z2543 49),Z7107,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z762 15),Z5264,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1896 u38 38),(R (R Z6391 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2860,(R (R Z7536 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z233 65),Z3875,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1051 86),(R Z5581 u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2135,(R Z6615 u110 110),Z2135,Z2135⟩,⟨(R u124 Z3107 124),Z7767,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4753,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1367,Z5988,Z1367,Z1367⟩,⟨Z2364,Z6889,Z2364,Z2364⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z631 15),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u86 Z1540 86),Z6168,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2609 49),(R (R Z7315 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3739,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5426 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 Z1973 102) u118 118),Z6448,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u49 Z2921 49),(R (R Z7552 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z285 86),Z4176,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1151 u24 24),(R (R Z5714 u36 36) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R u106 Z2188 106) u110 110),Z6656,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,(R u124 Z3123 124)⟩,⟨⟨Z460,(R (R Z4862 u36 36) u100 100),Z460,Z460⟩,⟨Z1402,Z6031,Z1402,Z1402⟩,⟨Z2476,(R (R Z6956 u24 24) u88 88),Z2476,Z2476⟩,(R u127 Z3293 127)⟩,⟨⟨Z677,(R (R Z5092 u36 36) u100 100),Z677,Z677⟩,⟨Z1629,(R Z6287 u118 118),Z1629,Z1629⟩,⟨(R Z2670 u36 36),(R (R (R Z7407 u24 24) u88 88) u110 110),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3521⟩⟩,⟨⟨⟨Z147,Z3767,Z147,Z147⟩,⟨Z951,(R (R Z5470 u36 36) u100 100),Z951,Z951⟩,⟨Z2015,Z6536,Z2015,Z2015⟩,⟨Z2965,(R Z7576 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),(R Z4369 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1254,(R (R Z5783 u36 36) u100 100),Z1254,Z1254⟩,⟨Z2238,Z6713,Z2238,Z2238⟩,Z3175⟩,⟨⟨(R u15 Z518 15),(R Z4920 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1456,Z6079,Z1456,Z1456⟩,⟨(R u49 Z2518 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3326⟩,⟨⟨Z709,(R (R Z5117 u36 36) u100 100),Z709,Z709⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6336 u110 110),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z7502 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z749 79),(R Z5208 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1811,(R (R Z6374 u24 24) u88 88),Z1811,Z1811⟩,⟨(R u63 Z2826 63),(R (R Z7522 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3832,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1004,(R Z5538 u90 90),Z1004,Z1004⟩,⟨(R Z2081 u100 100),(R Z6587 u110 110),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7687 u118 118),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z392,(R (R Z4579 u36 36) u100 100),Z392,Z392⟩,⟨Z1307,Z5956,Z1307,Z1307⟩,⟨Z2319,(R (R (R Z6804 u24 24) u88 88) u118 118),Z2319,Z2319⟩,(R u63 Z3237 63)⟩,⟨⟨Z585,(R (R (R Z4981 u36 36) u76 76) u100 100),Z585,Z585⟩,⟨Z1507,Z6136,Z1507,Z1507⟩,⟨(R u49 Z2549 49),Z7123,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z766 15),(R (R Z5272 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1901 102),(R (R (R Z6395 u24 24) u88 88) u118 118),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2883 u24 24),(R (R Z7540 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z244,Z3884,Z244,Z244⟩,⟨(R u86 Z1058 86),(R (R Z5611 u36 36) u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2170 106),(R Z6623 u118 118),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u124 Z3111 124)⟩,⟨⟨(R u1 Z426 1),(R (R Z4774 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1381,Z5999,Z1381,Z1381⟩,⟨Z2401,(R (R Z6918 u24 24) u88 88),Z2401,Z2401⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1553,Z6244,Z1553,Z1553⟩,⟨(R u113 Z2623 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3746,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5439,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1977,Z6464,Z1977,Z1977⟩,⟨(R u49 Z2930 49),(R (R Z7556 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4215 u36 36) u100 100),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1168,(R (R Z5762 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2197,(R Z6668 u118 118),Z2197,Z2197⟩,(R u63 Z3128 63)⟩,⟨⟨Z471,(R (R Z4867 u36 36) u100 100),Z471,Z471⟩,⟨Z1411,Z6042,Z1411,Z1411⟩,⟨Z2498,Z6971,Z2498,Z2498⟩,(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨Z684,Z5101,Z684,Z684⟩,⟨(R Z1653 u88 88),(R (R Z6296 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u124 Z2678 124),Z7426,(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3536⟩⟩,⟨⟨⟨Z158,Z3774,Z158,Z158⟩,⟨Z961,Z5505,Z961,Z961⟩,⟨Z2027,Z6543,Z2027,Z2027⟩,⟨(R (R Z2988 u42 42) u60 60),Z7633,(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1274,Z5825,Z1274,Z1274⟩,⟨Z2249,(R Z6727 u110 110),Z2249,Z2249⟩,Z3191⟩,⟨⟨(R u79 Z550 79),(R Z4931 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,(R Z6087 u110 110),Z1471,Z1471⟩,⟨(R u113 Z2526 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3352⟩,⟨⟨(R Z721 u110 110),(R (R Z5138 u36 36) u100 100),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6349 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2744 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z753 79),(R Z5224 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1815 u100 100),(R (R Z6380 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2841 127),(R (R (R Z7527 u24 24) u88 88) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3847,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u82 Z1011 82),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z2105 u42 42),(R Z6596 u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3061 127),(R Z7716 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z401,(R (R Z4588 u36 36) u100 100),Z401,Z401⟩,⟨Z1341,Z5972,Z1341,Z1341⟩,⟨(R Z2342 u110 110),Z6818,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3249 127)⟩,⟨⟨Z589,(R Z4998 u76 76),Z589,Z589⟩,⟨Z1516,Z6144,Z1516,Z1516⟩,⟨(R u113 Z2575 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3704,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z787 79),Z5303,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1911,(R (R Z6399 u24 24) u88 88),Z1911,Z1911⟩,⟨(R Z2906 u118 118),(R (R (R Z7544 u24 24) u88 88) u118 118),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4012 u36 36) u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1075 u81 81),(R (R Z5653 u36 36) u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u106 Z2177 106),Z6632,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u124 Z3115 124)⟩,⟨⟨(R u65 Z441 65),(R Z4813 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,Z6012,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6948 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z656 79),(R Z5053 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6260,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z935,(R (R Z5454 u36 36) u100 100),Z935,Z935⟩,⟨Z2001,(R Z6488 u118 118),Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R (R Z7560 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,Z4324,Z300,Z300⟩,⟨(R Z1180 u88 88),(R (R Z5767 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2211,(R Z6683 u118 118),Z2211,Z2211⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z484 u42 42),(R Z4904 u76 76),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u124 Z1427 124),(R (R Z6048 u24 24) u88 88),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2504 u110 110),(R Z6978 u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3317⟩,⟨⟨Z691,(R (R (R Z5105 u36 36) u90 90) u100 100),Z691,Z691⟩,⟨Z1659,Z6310,Z1659,Z1659⟩,⟨(R u124 Z2691 124),(R (R Z7494 u24 24) u88 88),(R u124 Z2691 124),(R u124 Z2691 124)⟩,Z3559⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3799,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z967 u81 81),(R Z5513 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2038,Z6552,Z2038,Z2038⟩,⟨(R u124 Z2992 124),(R Z7639 u110 110),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z349,(R (R Z4432 u36 36) u100 100),Z349,Z349⟩,⟨(R (R Z1285 u81 81) u90 90),Z5836,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R Z6765 u24 24) u88 88),(R (R (R Z2268 u36 36) u42 42) u60 60),(R (R (R Z2268 u36 36) u42 42) u60 60)⟩,Z3197⟩,⟨⟨(R u79 Z557 79),(R Z4955 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,(R Z6095 u118 118),Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3359⟩,⟨⟨(R u15 Z728 15),Z5147,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z6356 u24 24) u88 88),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2764,(R (R (R Z7510 u24 24) u88 88) u118 118),Z2764,Z2764⟩,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30585 ok30585)
