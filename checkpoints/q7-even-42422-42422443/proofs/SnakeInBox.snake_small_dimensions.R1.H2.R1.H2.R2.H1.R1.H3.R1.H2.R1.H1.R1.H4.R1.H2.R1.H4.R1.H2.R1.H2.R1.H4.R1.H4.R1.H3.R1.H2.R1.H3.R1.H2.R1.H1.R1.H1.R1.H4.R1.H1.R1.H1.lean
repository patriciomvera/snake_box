import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s35479 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473719) (lf 1044953871946678310) (lf 90117)) (node (lf 15369412741) (lf 95663954444312) (lf 15369412741) (lf 15369412741)) (node (lf 58829174300683) (lf 864786791067549742) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194319) (lf 1062972117002059788) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 3514795) (lf 9003002001051137835064) (lf 11476787339)) (node (lf 131954281660560) (lf 6443139096) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311441748167) (lf 1116991671688134708) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043461982863540) (lf 122610043732050) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5570453523) (lf 79167790186512) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558553) (lf 900805692481929244) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766813) (lf 1135009369001033786) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889558109) (lf 8560199052099731406856) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 33537050976269) (lf 7379562399781945344016) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 1116992771199516716) (lf 1564859) (lf 1564859)) (node (lf 7584161895) (lf 131948912214092) (lf 7584161895) (lf 7584161895)) (node (lf 1157563659344281792) (lf 747678906030800916) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 891820489767960618) (lf 1409359877)) (node (lf 7046897703) (lf 1135006070465789976) (lf 7046897703) (lf 7046897703)) (node (lf 59929625468941) (lf 95663954755630) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194349) (lf 107763280371750) (lf 16175194349) (lf 16175194349))) (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 1062970465587003452) (lf 80999653353768227677749252)) (node (lf 1089973376620322962) (lf 819740897712635932) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 16644776150) (lf 864791189650931766) (lf 16644776150) (lf 16644776150)) (node (lf 16577650871) (lf 972854494452875272) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801155093) (lf 6715317483540607893520) (lf 46732801155093) (lf 46732801155093)) (node (lf 136901614297269) (lf 9298086840443081441308) (lf 136901614297269) (lf 136901614297269)) (node (lf 12987084341976450695200) (lf 1116998268757835840) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104664527069) (lf 6272640659568023879692) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572181645) (lf 1116971880478769168) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 981890277923356716) (lf 1614019) (lf 1614019)) (node (lf 1117020816129425608) (lf 963883576398102606) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408145) (lf 9002839851673342902292) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 9002839868166017318962) (lf 9597689991)) (node (lf 128654538793098) (lf 102261024309272) (lf 128654538793098) (lf 128654538793098)) (node (lf 16174882961) (lf 837768492375031860) (lf 16174882961) (lf 16174882961)) (node (lf 7718199347) (lf 118760075100216) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973575) (lf 3416479) (lf 1044950575425060946) (lf 1140973575)) (node (lf 16443154611) (lf 9297942725255005323292) (lf 16443154611) (lf 16443154611)) (node (lf 120410684874907) (lf 1080963973643927606) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 972868788104249352) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838659603) (lf 963849490866208784) (lf 5838659603) (lf 5838659603)) (node (lf 855786745484361882) (lf 9298275991627431346204) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1089999768121016514) (lf 1135012667535917120) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2105595) (lf 8560090967907697573900) (lf 2105595) (lf 2105595))) (node (node (lf 86441664369572614215221262) (lf 819740897712504856) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 138546787221548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772246187) (lf 1135039055815114836) (lf 15772246187) (lf 15772246187)) (node (lf 3440925) (lf 972888580119150612) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4899086345) (lf 3424599) (lf 107764488044600) (lf 4899086345)) (node (lf 11142328850567594819598) (lf 109957605818392) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 120410953375891) (lf 900818887963639860) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528305913909) (lf 14967046340) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1224988445433233416) (lf 5100822572) (lf 1062970472834891868) (lf 1224988445433233416)) (node (lf 135802102669479) (lf 7379535384781250838556) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605901) (lf 9298023806540972556346) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056315) (lf 8707691939896383438856) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 8855247882485865283600) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977629) (lf 900818886352863276) (lf 35738221977629) (lf 35738221977629)) (node (lf 7986815079) (lf 963880277863219272) (lf 7986815079) (lf 7986815079)) (node (lf 8658067577) (lf 945863683283238924) (lf 8658067577) (lf 8658067577))) (node (node (lf 2214830097) (lf 109955994976280) (lf 2214830097) (lf 2214830097)) (node (lf 119310502125765) (lf 131948912312364) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104396091621) (lf 122604673794056) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506477) (lf 882806693174902822) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 9003074048749571244070) (lf 286739)) (node (lf 15302295684) (lf 819754091852234776) (lf 15302295684) (lf 15302295684)) (node (lf 99740291233316286277107722) (lf 900815589428756526) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 107762072412180) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 3260771) (lf 108864805060668) (lf 13624500363)) (node (lf 30240126951443) (lf 1080981565829988376) (lf 30240126951443) (lf 30240126951443)) (node (lf 119311441649815) (lf 9150566944242804670516) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 129757339123820) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 864770297587499024) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 9298059818845317169180) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553297944732) (lf 900825483691229248) (lf 138553297944732) (lf 138553297944732)) (node (lf 68726792364093) (lf 1062968268442927112) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85835946946058649289785356) (lf 9150449830861283524624) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806208975238779568160) (lf 102259682132012) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8121098345) (lf 117654187327564) (lf 8121098345) (lf 8121098345)) (node (lf 3219847) (lf 765693304540315668) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122437) (lf 3211591) (lf 990899681570291754) (lf 1122437)) (node (lf 162734700691494) (lf 927841584031383576) (lf 162734700691494) (lf 162734700691494)) (node (lf 1495254456089550860) (lf 1080959575597514798) (lf 1495254456089550860) (lf 1495254456089550860)) (node (lf 16175177961) (lf 122608701227050) (lf 16175177961) (lf 16175177961))) (node (node (lf 81000834017453136196747268) (lf 3277173) (lf 909835989533933638) (lf 81000834017453136196747268)) (node (lf 33538661834773) (lf 85767007600668) (lf 33538661834773) (lf 33538661834773)) (node (lf 1794139) (lf 900819986133090358) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515496) (lf 6567707497755597504520) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 83418980840616371454885892) (lf 702640712344371216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1116998273120780468) (lf 1080949679992766492) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 942181) (lf 9298086860234290741312) (lf 942181) (lf 942181)) (node (lf 1153060609606910172) (lf 972868788372684812) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 990879889489084556) (lf 1080943082922999824) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125357748953282) (lf 1135012667535654956) (lf 125357748953282) (lf 125357748953282)) (node (lf 7315742795) (lf 1135020364117311566) (lf 7315742795) (lf 7315742795)) (node (lf 3522833) (lf 118757188403220) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3440975) (lf 1062947375842558002) (lf 11208351879)) (node (lf 59927477723179) (lf 900825483422728216) (lf 59927477723179) (lf 59927477723179)) (node (lf 16107815056) (lf 7379562419573154644020) (lf 16107815056) (lf 16107815056)) (node (lf 16443662515) (lf 13154115644) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 3359103) (lf 127557845942376) (lf 9731956875)) (node (lf 16443154581) (lf 810733699934355484) (lf 16443154581) (lf 16443154581)) (node (lf 8191345281055680184474) (lf 1080963973644025910) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905641238713) (lf 882798994580127752) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159239) (lf 1116971880478507024) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 900815587817930796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906709733) (lf 109956800544840) (lf 15906709733) (lf 15906709733)) (node (lf 2105535) (lf 972878683977482252) (lf 2105535) (lf 2105535))) (node (node (lf 1564833) (lf 927827290380009496) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 1117005965339246636) (lf 127008023109831) (lf 127008023109831)) (node (lf 68726792478797) (lf 1135024762163822678) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359007) (lf 1062968269248233492) (lf 3359007) (lf 3359007)))) (node (node (node (lf 900799099506311300) (lf 3490139) (lf 1062950674377441336) (lf 900799099506311300)) (node (lf 11745419407) (lf 5637767192) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970752647314) (lf 98961684267060) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676557187077582258228) (lf 127556503011423) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 9731956877) (lf 864790088797028387) (lf 8707908158857985982556) (lf 9731956877)) (node (lf 135801968320663) (lf 837755299040804892) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057749) (lf 102260219150394) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599027) (lf 990866690986704904) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 819734302656217104) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 98962489376812) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 1135017065582428232) (lf 16040927463) (lf 16040927463)) (node (lf 8658034801) (lf 1062957273595084812) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346521) (lf 117653515894808) (lf 4362346521) (lf 4362346521)) (node (lf 128107668906183) (lf 1135039055815114796) (lf 128107668906183) (lf 128107668906183)) (node (lf 138554573168874) (lf 122610043125768) (lf 138554573168874) (lf 138554573168874)) (node (lf 3440943) (lf 107763280085030) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3178813) (lf 828755793951522858) (lf 1204357)) (node (lf 100617059360903) (lf 98961147199512) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173398212802) (lf 95663954690094) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 945837291984273428) (lf 1974385) (lf 1974385))) (node (node (lf 42333143932939) (lf 3178861) (lf 120959433146428) (lf 42333143932939)) (node (lf 100617462112403) (lf 131948912312344) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061571270) (lf 9150666023434607001652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 1099008066416705644) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 963849490866044944) (lf 14161240211) (lf 14161240211)) (node (lf 3825639449) (lf 981870486714155036) (lf 3825639449) (lf 3825639449)) (node (lf 778331) (lf 9150485886046581620800) (lf 778331) (lf 778331)) (node (lf 114852675792889672121417788) (lf 8707908112678497615880) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663780156267462668) (lf 7896107262643771342864) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705568800) (lf 1080966172666970156) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136905372803303) (lf 136347495694412) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293443) (lf 801722101559345172) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 9002902914162754109482) (lf 13221601413)) (node (lf 32438747504683) (lf 1080963973643681816) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198023) (lf 7084369478396991160372) (lf 13893198023) (lf 13893198023)) (node (lf 1974509) (lf 107764085678130) (lf 1974509) (lf 1974509))) (node (node (lf 702640716170477700) (lf 3375481) (lf 1098987173883838534) (lf 702640716170477700)) (node (lf 64325524332597) (lf 85768349777948) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357895706) (lf 100062001201206) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259417144) (lf 972858892499451912) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85771907383428) (lf 9297861653864642740240) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 963856088607408156) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 1116998268757901376) (lf 1892581) (lf 1892581)) (node (lf 1056887) (lf 882798994848563212) (lf 1056887) (lf 1056887))) (node (node (lf 270359) (lf 981863890047156240) (lf 270359) (lf 270359)) (node (lf 125357547602052) (lf 1080973869248479276) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040960235) (lf 1080981565829988436) (lf 16040960235) (lf 16040960235)) (node (lf 3293461) (lf 891820488291565588) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3195219) (lf 945863685833375794) (lf 13356032135)) (node (lf 1351139265865949226) (lf 963875879145439256) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 47834460741651) (lf 7896071253637961613364) (lf 47834460741651) (lf 47834460741651)) (node (lf 16846315699) (lf 134155384815676) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 2953076760) (lf 1062970471492714588) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 9150395794262824747036) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 9298239977124063477814) (lf 1810525) (lf 1810525)) (node (lf 141303956054201) (lf 882803392626704392) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 31337759285257) (lf 6715425569931664982032) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723839311931) (lf 963865983540641836) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443613413) (lf 1117002666804346952) (lf 16443613413) (lf 16443613413)) (node (lf 2056383) (lf 107761535254540) (lf 2056383) (lf 2056383))) (node (node (lf 1564827) (lf 1080949679992307736) (lf 1564827) (lf 1564827)) (node (lf 8486466154191170060422) (lf 131948912214060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 59930162339885) (lf 9298276025712291807322) (lf 59930162339885) (lf 59930162339885)) (node (lf 3162411) (lf 765703200144965670) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138699) (lf 3293533) (lf 118760410644536) (lf 1138699)) (node (lf 12953444497) (lf 136347495530520) (lf 12953444497) (lf 12953444497)) (node (lf 64327135158293) (lf 1116991671688069172) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028083) (lf 134153572876383) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731940489) (lf 105558217089088) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 7379562406379015110684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057693) (lf 1135009369000869946) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315739) (lf 909834885995773960) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 7084387473004291375120) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 837769590141796396) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911047) (lf 981897974504865868) (lf 16040911047) (lf 16040911047)) (node (lf 8657969217) (lf 1062968268711362572) (lf 8657969217) (lf 8657969217))) (node (node (lf 6510092321) (lf 136347495268376) (lf 6510092321) (lf 6510092321)) (node (lf 128107668906181) (lf 810743596881182766) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584211051) (lf 1004403881369075724) (lf 7584211051) (lf 7584211051)) (node (lf 3162419) (lf 1044926379994873894) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 107763548520490) (lf 1204363)) (node (lf 126455515504774) (lf 981883680853491736) (lf 126455515504774) (lf 126455515504774)) (node (lf 8634058124478159274122) (lf 927837186387722286) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723052) (lf 1004423673115541524) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 42333143965709) (lf 3375473) (lf 127557845188668) (lf 42333143965709)) (node (lf 837769598330101906) (lf 1135039055815114776) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 9076798001593970114710) (lf 8855274924974350483510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 6567671468958578475016) (lf 16712130743) (lf 16712130743))) (node (node (lf 46730922074131) (lf 1116971880478343184) (lf 46730922074131) (lf 46730922074131)) (node (lf 8120705081) (lf 1134992876326453276) (lf 8120705081) (lf 8120705081)) (node (lf 1827031) (lf 963875879145537600) (lf 1827031) (lf 1827031)) (node (lf 139105067180253) (lf 666609714691473420) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572230797) (lf 79170474967056) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231119008) (lf 105558217064492) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 136905372803273) (lf 1135043453861691468) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244301) (lf 8560090972305744085012) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3195211) (lf 9003056036550084984874) (lf 1105927)) (node (lf 129205167055019) (lf 900822184887795736) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 9150404814656219037748) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 107764488331320) (lf 1990771) (lf 1990771))) (node (node (lf 85771370446980) (lf 3506553) (lf 1062960575888064586) (lf 85771370446980)) (node (lf 12416622771) (lf 6641611578635998052380) (lf 12416622771) (lf 12416622771)) (node (lf 138003542139083) (lf 927841585239539766) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554745) (lf 9002677715489687502856) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237015) (lf 864770297587662864) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 1116978477548699676) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 8855419045659984740416) (lf 1925351) (lf 1925351)) (node (lf 1007727) (lf 801717703512834060) (lf 1007727) (lf 1007727))) (node (node (lf 221199) (lf 9150666003643397701648) (lf 221199) (lf 221199)) (node (lf 98531217821735768226848834) (lf 5637767212) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943819) (lf 131948912312404) (lf 16040943819) (lf 16040943819)) (node (lf 3424537) (lf 990899680093896724) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1140924423) (lf 3391829) (lf 1062957276145221682) (lf 1140924423)) (node (lf 1433647) (lf 1116998268757737496) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222141603906) (lf 9150449850652492824628) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867123) (lf 122609104093258) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7600842263877932630150) (lf 85767544659996) (lf 1099008064604766316) (lf 7600842263877932630150)) (node (lf 101717107957927) (lf 819740899725983772) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 7600923351756606799930) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812229816) (lf 828737102253850632) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10330428896601853558792) (lf 810727102864588816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064438813) (lf 1135002771930857516) (lf 33539064438813) (lf 33539064438813)) (node (lf 2007269) (lf 1080973869248577608) (lf 2007269) (lf 2007269)) (node (lf 1958111) (lf 1062926485121630220) (lf 1958111) (lf 1958111))) (node (node (lf 1826959) (lf 98959536521240) (lf 1826959) (lf 1826959)) (node (lf 180324806475784) (lf 1080981565829988396) (lf 180324806475784) (lf 180324806475784)) (node (lf 110016824881924623630434348) (lf 9298276037806919712880) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3326251) (lf 801731997163995174) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597722763) (lf 3408225) (lf 1098986073566904376) (lf 9597722763)) (node (lf 12886327440) (lf 1080977167783411736) (lf 12886327440) (lf 12886327440)) (node (lf 1531287651155091476) (lf 9150512901047276126260) (lf 1531287651155091476) (lf 1531287651155091476)) (node (lf 139104933028021) (lf 122610043666506) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1187977) (lf 131948912214051) (lf 1187977) (lf 1187977)) (node (lf 3825655861) (lf 864776896805077020) (lf 3825655861) (lf 3825655861)) (node (lf 68725718491165) (lf 963872581281824826) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846119099) (lf 1044942874817134600) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 837748701165731856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 100061195714604) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 1135020364117164108) (lf 15503777959) (lf 15503777959)) (node (lf 17249050817) (lf 8707908114877520871436) (lf 17249050817) (lf 17249050817))) (node (node (lf 105563922071696) (lf 900815587817930776) (lf 105563922071696) (lf 105563922071696)) (node (lf 15638012041) (lf 8855256906177794457646) (lf 15638012041) (lf 15638012041)) (node (lf 7449927727) (lf 118756651819020) (lf 7449927727) (lf 7449927727)) (node (lf 3326259) (lf 945863685028069414) (lf 3326259) (lf 3326259)))))) (node (node (node (node (node (lf 548869) (lf 3506487) (lf 1062968270456193062) (lf 548869)) (node (lf 1474692) (lf 1080959575597105176) (lf 1474692) (lf 1474692)) (node (lf 99740291233317385855918146) (lf 864786791604420654) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194287) (lf 1099000914021089292) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 3539297) (lf 8707908139066776682552) (lf 13624270987)) (node (lf 16107700368) (lf 131948912214040) (lf 16107700368) (lf 16107700368)) (node (lf 135804250415315) (lf 1135006070466052148) (lf 135804250415315) (lf 135804250415315)) (node (lf 1117027414004498612) (lf 1099000918718709842) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10134659219) (lf 810727101253746704) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 900805693018800156) (lf 66524816023607) (lf 66524816023607)) (node (lf 16913244378) (lf 9150666026733141884986) (lf 16913244378) (lf 16913244378)) (node (lf 68727329366109) (lf 9002956938666584981512) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 864770298393133072) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 1135007169977434156) (lf 1564855) (lf 1564855)) (node (lf 8121032807) (lf 136347495596108) (lf 8121032807) (lf 8121032807)) (node (lf 3162371) (lf 882796796362145812) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 909834888277475370) (lf 1409392645)) (node (lf 7046750217) (lf 864791188308672536) (lf 7046750217) (lf 7046750217)) (node (lf 1495254456089550922) (lf 1080959575597416494) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 16175194349) (lf 122608701194278) (lf 16175194349) (lf 16175194349))) (node (node (lf 81000833945388945089052676) (lf 3506545) (lf 1062977062656868412) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 837755296490553372) (lf 1482805) (lf 1482805)) (node (lf 136354006221000) (lf 864791190456238134) (lf 136354006221000) (lf 136354006221000)) (node (lf 9150697582724241866934) (lf 8117197971152999383048) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 46732801187861) (lf 7084252365015470014480) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184567) (lf 963856087936303132) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450695200) (lf 1135012667535753280) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345131228) (lf 6789149493632830849036) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 720662262378037388) (lf 1134986279256686608) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630403) (lf 105559559241772) (lf 1630403) (lf 1630403)) (node (lf 1117024664621465800) (lf 981897974907617358) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3440913) (lf 107762072125460) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 107764085391410) (lf 10134560903)) (node (lf 128655344099466) (lf 1080966172666970136) (lf 128655344099466) (lf 128655344099466)) (node (lf 16107815112) (lf 837768493180338228) (lf 16107815112) (lf 16107815112)) (node (lf 16577896691) (lf 122610043519032) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154255887) (lf 3473789) (lf 1062964973934575698) (lf 3154255887)) (node (lf 134702322573461) (lf 6862999529118679597084) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407855771) (lf 1116992771199762486) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956283609) (lf 8117315064743311228936) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5838921751) (lf 981863889644126224) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078634) (lf 810743593928343596) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315726437) (lf 9150666030031676768320) (lf 7315726437) (lf 7315726437)) (node (lf 2105591) (lf 8707664920497642422284) (lf 2105591) (lf 2105591))) (node (node (lf 1319067) (lf 864776894657298456) (lf 1319067) (lf 1319067)) (node (lf 118211393167559) (lf 113255335444524) (lf 118211393167559) (lf 118211393167559)) (node (lf 9224444023324234301610) (lf 1135043453861691476) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473693) (lf 8560199058696801173524) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4899151881) (lf 3490135) (lf 118759604322360) (lf 4899151881)) (node (lf 11745452199) (lf 1117002666804314136) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970954113218) (lf 9150485879449511854132) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727329169461) (lf 120959433171036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1224996691971784716) (lf 5637505059) (lf 1098999269853921372) (lf 1224996691971784716)) (node (lf 135802102669463) (lf 837755297698627612) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398229021) (lf 900822186498523194) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615707) (lf 9002839845076273135624) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107144219) (lf 9150395787665754980368) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311925) (lf 98961147199532) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274567) (lf 9150566955237920948296) (lf 7047274567) (lf 7047274567)) (node (lf 8658067569) (lf 118760410284044) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346525) (lf 5100634136) (lf 4362346525) (lf 4362346525)) (node (lf 14564270279) (lf 136347495694380) (lf 14564270279) (lf 14564270279)) (node (lf 1135039063399416036) (lf 107764958429192) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522861) (lf 972878685722312742) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 801734196187250730) (lf 77978150488493595035746308)) (node (lf 15302295684) (lf 837768490630152216) (lf 15302295684) (lf 15302295684)) (node (lf 99740291233317385788735498) (lf 9150485876150976970798) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 122608701046804) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 111063828348988) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 119853210615832) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164807) (lf 1080962874132398132) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 134155385634932) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 900799095143333904) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 927827290380402716) (lf 4362543157) (lf 4362543157)) (node (lf 16913244316) (lf 900825484228100160) (lf 16913244316) (lf 16913244316)) (node (lf 114852675792889672658419804) (lf 1098997065461956616) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127537679366701088780) (lf 9298023783451228373008) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705601592) (lf 927843783054671916) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584161865) (lf 119853210615884) (lf 7584161865) (lf 7584161865)) (node (lf 3227907) (lf 882798995385434132) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 1044942877098836010) (lf 13221568645)) (node (lf 1333122668064718856) (lf 100061195714584) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1695823) (lf 1116988373153349678) (lf 1695823) (lf 1695823)) (node (lf 16175177961) (lf 118758665084970) (lf 16175177961) (lf 16175177961))) (node (node (lf 81000834017453136398098436) (lf 3309941) (lf 118760544960582) (lf 81000834017453136398098436)) (node (lf 64325524299827) (lf 927827290380140572) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398278219) (lf 900819987475267638) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943288) (lf 666607515668217864) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 99516339626131) (lf 702640713149677584) (lf 99516339626131) (lf 99516339626131)) (node (lf 136351858475188) (lf 1116978477548601372) (lf 136351858475188) (lf 136351858475188)) (node (lf 942183) (lf 981890277923520576) (lf 942183) (lf 942183)) (node (lf 1139548161054703836) (lf 8560036924712169029644) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990878240020267148) (lf 1116971880478834704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 109964384813188) (lf 109956263641132) (lf 109964384813188) (lf 109964384813188)) (node (lf 7315742763) (lf 9150666037728258162766) (lf 7315742763) (lf 7315742763)) (node (lf 3178773) (lf 990873288056471572) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 1098976173398392882) (lf 13355835527)) (node (lf 59926403964941) (lf 105558217064472) (lf 59926403964941) (lf 59926403964941)) (node (lf 16107765904) (lf 864790089602433076) (lf 16107765904) (lf 16107765904)) (node (lf 16577880275) (lf 14966882364) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 3383707) (lf 129756869197932) (lf 9731956871)) (node (lf 1098979476296319124) (lf 810733700471226396) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029675162) (lf 1116992771199860790) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641107641) (lf 972870987127537672) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14429642887) (lf 1134986279256424464) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 95662612267052) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443580645) (lf 981894675969966152) (lf 16443580645) (lf 16443580645)) (node (lf 2056439) (lf 8117396131735627300876) (lf 2056439) (lf 2056439))) (node (node (lf 1826977) (lf 85767544340504) (lf 1826977) (lf 1826977)) (node (lf 8486466157489772093634) (lf 117653516222508) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930637) (lf 1080983764853325914) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375401) (lf 1098997066267262996) (lf 3375401) (lf 3375401)))) (node (node (node (lf 109960357789828) (lf 3178845) (lf 1098979471933276216) (lf 109960357789828)) (node (lf 16040452263) (lf 119852807847960) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 981883680853688372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434528969722038816768052) (lf 127558315704424) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956877) (lf 864790088998453300) (lf 9003074085033454960744) (lf 9731956877)) (node (lf 7010591510958326464662) (lf 8855274910680699322396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555767837) (lf 102261024456762) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599019) (lf 1044909887320457224) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 819734303461523472) (lf 12550643867) (lf 12550643867)) (node (lf 33538661785629) (lf 1080962874132037676) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577798375) (lf 9298239987019668127816) (lf 16577798375) (lf 16577798375)) (node (lf 8658034785) (lf 1098986070614114316) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830169) (lf 119852807585816) (lf 6509830169) (lf 6509830169)) (node (lf 14564270277) (lf 1135043453861691436) (lf 14564270277) (lf 14564270277)) (node (lf 138554371817700) (lf 1004423672310235144) (lf 138554371817700) (lf 138554371817700)) (node (lf 3457327) (lf 891803990382575654) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 882806693443338282) (lf 1597573)) (node (lf 127005875364007) (lf 927840484519739416) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982089117834) (lf 1080959575597350958) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323242088) (lf 1004418175557320724) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 24740152582149) (lf 3260781) (lf 127556503011388) (lf 24740152582149)) (node (lf 133602945179827) (lf 136347495694360) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191327264458147414166) (lf 9298239976024551850036) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130803) (lf 5460866824533992112136) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 981863889643962384) (lf 14161436819) (lf 14161436819)) (node (lf 8120639541) (lf 85768350040092) (lf 8120639541) (lf 8120639541)) (node (lf 778327) (lf 9298059838636526469184) (lf 778327) (lf 778327)) (node (lf 114852675792886373586534460) (lf 9003074032256896827400) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736230924) (lf 900799096754339856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12953526433) (lf 1116994970222805036) (lf 12953526433) (lf 12953526433)) (node (lf 136904835915977) (lf 138546787385420) (lf 136904835915977) (lf 136904835915977)) (node (lf 3318163) (lf 882803393432010772) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1220741) (lf 3424585) (lf 1044953872215113770) (lf 1220741)) (node (lf 90068884478223274941366282) (lf 1116992771199516696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 819754093328646196) (lf 16040714443) (lf 16040714443)) (node (lf 17248952553) (lf 122608701292594) (lf 17248952553) (lf 17248952553))) (node (node (lf 702640716170477700) (lf 3424633) (lf 118760813396042) (lf 702640716170477700)) (node (lf 64325255864341) (lf 1080949679992438812) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439179) (lf 1080963973643862070) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710125199416) (lf 8117233999950018412552) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 98966516703378) (lf 810727101253910544) (lf 98966516703378) (lf 98966516703378)) (node (lf 33539064487979) (lf 981870487116922908) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 1135012667535818816) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 972870987395973132) (lf 1056879) (lf 1056879))) (node (node (lf 270351) (lf 1080943082923098128) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 1117002666804314156) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 119853210615892) (lf 16846266603) (lf 16846266603)) (node (lf 3326229) (lf 909834886801080340) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3227987) (lf 118760410595378) (lf 7305658333200028598407)) (node (lf 1351139264859291660) (lf 981890277923356696) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 50033618214931) (lf 8043645206227906461748) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 108864805265478) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 4496654360) (lf 1098999268511744092) (lf 13892706443)) (node (lf 93696104730989123407855654) (lf 9297969746852769595420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555817045) (lf 9298276005921082507318) (lf 53332555817045) (lf 53332555817045)) (node (lf 136904835801273) (lf 7748434226463977652232) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84626873552489231146975240) (lf 6862999522521609830416) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33539064504365) (lf 95663954444332) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676933) (lf 1135017065582264392) (lf 15906676933) (lf 15906676933)) (node (lf 2023663) (lf 118756651532300) (lf 2023663) (lf 2023663))) (node (node (lf 1826971) (lf 1116978477548142616) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 136347495596076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68726792233005) (lf 1117024657037197408) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244331) (lf 882798996593393702) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2885787659) (lf 3342685) (lf 990899682509815864) (lf 2885787659)) (node (lf 16174817455) (lf 138546787221528) (lf 16174817455) (lf 16174817455)) (node (lf 64327672045589) (lf 1135006070465986612) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641320629) (lf 134155385471092) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10805715085) (lf 5637767203) (lf 10805715085) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 864776895462899740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556749) (lf 8855364999165921312826) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846315707) (lf 945863683014803464) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 7379535378184181071888) (lf 12550627467) (lf 12550627467)) (node (lf 95509714816837451367415836) (lf 864791188308672556) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040911015) (lf 113256140750924) (lf 16040911015) (lf 16040911015)) (node (lf 8657838145) (lf 8560280119092047478796) (lf 8657838145) (lf 8657838145))) (node (node (lf 10805813393) (lf 138546786959384) (lf 10805813393) (lf 10805813393)) (node (lf 119310502109321) (lf 9150395804158429397038) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211047) (lf 107761535541260) (lf 7584211047) (lf 7584211047)) (node (lf 3227955) (lf 1062940778772791334) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 873778601320824964) (lf 3408193) (lf 118758664798250) (lf 873778601320824964)) (node (lf 126456052375686) (lf 98962489376792) (lf 126456052375686) (lf 126456052375686)) (node (lf 59929625469003) (lf 9150512897748741242926) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200723048) (lf 1062972117538930708) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 42334217707533) (lf 3408241) (lf 129756868476988) (lf 42334217707533)) (node (lf 1089973376620331187) (lf 1135043453861691416) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 136903762043081) (lf 7379562420672666271798) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577880247) (lf 6789032397843495747592) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944596496389) (lf 1134986279256260624) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524816023577) (lf 927827290783072284) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827023) (lf 981890277923455040) (lf 1827023) (lf 1827023)) (node (lf 141304224719085) (lf 882786900220477452) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521223348365) (lf 963849490866470928) (lf 88521223348365) (lf 88521223348365)) (node (lf 581699) (lf 927847081589604396) (lf 581699) (lf 581699)) (node (lf 9150666052579048063176) (lf 113256140800078) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293453) (lf 828743699323617300) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 9003074050948594499626) (lf 2617319431)) (node (lf 129204361715851) (lf 102259682131992) (lf 129204361715851) (lf 129204361715851)) (node (lf 16174932169) (lf 7084387492795500675124) (lf 16174932169) (lf 16174932169)) (node (lf 7852679251) (lf 122608701341752) (lf 7852679251) (lf 7852679251))) (node (node (lf 85771571798148) (lf 3539321) (lf 1098989372907094090) (lf 85771571798148)) (node (lf 101716973740181) (lf 783712102170083356) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510733373595) (lf 8855364996966898057270) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456473) (lf 6272640657369000624136) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3691192343) (lf 900799095143497744) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 1134992876326617116) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 9298140903429819285568) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 882803392895139852) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 9298239956233342550032) (lf 188431) (lf 188431)) (node (lf 98530627489893313900199942) (lf 6443073580) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943787) (lf 136347495694420) (lf 16040943787) (lf 16040943787)) (node (lf 3473689) (lf 1044942875622440980) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40133852209159) (lf 3424597) (lf 1098986073164251186) (lf 40133852209159)) (node (lf 11142112669538808283150) (lf 1135012667535654936) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438002440724053245970) (lf 9298023803242437673012) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329415221) (lf 115461875032146) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1187857) (lf 109955994976291) (lf 1044953874362597450) (lf 1187857)) (node (lf 101717107957911) (lf 819740900531290140) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294605) (lf 864793389479493690) (lf 51133398294605) (lf 51133398294605)) (node (lf 9187586568371679461560) (lf 882806691161636872) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10330428900450345598984) (lf 7600869285471334072336) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860077) (lf 819754091852234796) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876165) (lf 1117002666804412488) (lf 1876165) (lf 1876165)) (node (lf 1958079) (lf 1098955282677465100) (lf 1958079) (lf 1958079))) (node (node (lf 8191210140627507527822) (lf 100059182366744) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1477237857281687560) (lf 119853210615852) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 110016824868412175078228012) (lf 14966882367) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3375405) (lf 882803394639970342) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10403029131) (lf 3440993) (lf 1044953873154637880) (lf 10403029131)) (node (lf 16107700398) (lf 1117005965339246616) (lf 16107700398) (lf 16107700398)) (node (lf 1761367) (lf 981883680853753908) (lf 1761367) (lf 1761367)) (node (lf 136905641205941) (lf 1044946171204460618) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1319057) (lf 131948912214083) (lf 1319057) (lf 1319057)) (node (lf 31339772813337) (lf 8855301932278463594524) (lf 31339772813337) (lf 31339772813337)) (node (lf 105181121531399715726983244) (lf 981886979791339578) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9298289549712696230074) (lf 1062957273326649352) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 837748701971038224) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 963870381587218476) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 117653516222540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17249018097) (lf 9003056020057410568204) (lf 17249018097) (lf 17249018097))) (node (node (lf 319523) (lf 95662612267032) (lf 319523) (lf 319523)) (node (lf 8560262138234951729288) (lf 837765193840148526) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449731119) (lf 122610043158540) (lf 7449731119) (lf 7449731119)) (node (lf 3375413) (lf 118760410497062) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155659) (lf 3522871) (lf 8560280133385698639910) (lf 155659)) (node (lf 1867956) (lf 1116988373152940056) (lf 1867956) (lf 1867956)) (node (lf 99739700883462732043010058) (lf 900815588086579246) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 1004396185324437524) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 3162467) (lf 9003056044246666379320) (lf 11476885643)) (node (lf 1466419) (lf 136347495596056) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 9150548929844295155764) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980596) (lf 122610312216668) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10403094675) (lf 819734300642705424) (lf 10403094675) (lf 10403094675)) (node (lf 3825655833) (lf 900805693824106524) (lf 3825655833) (lf 3825655833)) (node (lf 14832844956) (lf 9298239979323086733370) (lf 14832844956) (lf 14832844956)) (node (lf 68727329366077) (lf 990910674404868104) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569877) (lf 864770298930003984) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564847) (lf 864793387331960876) (lf 1564847) (lf 1564847)) (node (lf 8121032805) (lf 138546787287116) (lf 8121032805) (lf 8121032805)) (node (lf 3187075) (lf 7453232284685629177876) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 945863685296504874) (lf 9463472261)) (node (lf 7046897673) (lf 900819985864507416) (lf 7046897673) (lf 7046897673)) (node (lf 1495245658989871116) (lf 1116988373153251374) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16175194345) (lf 1004423674323501094) (lf 16175194345) (lf 16175194345))) (node (node (lf 81000834017446539126980612) (lf 3539313) (lf 1099005860212703292) (lf 81000834017446539126980612)) (node (lf 31339638579221) (lf 864776894657429532) (lf 31339638579221) (lf 31339638579221)) (node (lf 136354006221000) (lf 8855301946572114755638) (lf 136354006221000) (lf 136354006221000)) (node (lf 2039929) (lf 8559919828922833928200) (lf 2039929) (lf 2039929))) (node (node (lf 83417800140907063963435012) (lf 7379400270195359711248) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136902151184565) (lf 981870486714220572) (lf 136902151184565) (lf 136902151184565)) (node (lf 1585337444088922144) (lf 927847081992372288) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1153060609606975724) (lf 747674507984289804) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8117288054694580748428) (lf 927820694518611984) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 1080969471201902636) (lf 1663171) (lf 1663171)) (node (lf 1117024664621449416) (lf 1080977167783559246) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3457297) (lf 909808493555843092) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 118759201669170) (lf 11208302727)) (node (lf 1053944579064422538) (lf 1116994970222805016) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 13826064528) (lf 9150422829054728552500) (lf 13826064528) (lf 13826064528)) (node (lf 16846332147) (lf 1004423675531460664) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 3506557) (lf 1098993770953605202) (lf 5301739535)) (node (lf 12416622741) (lf 7084360458003596869660) (lf 12416622741) (lf 12416622741)) (node (lf 138003407790235) (lf 981884780768084022) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956283577) (lf 8707610875103090622472) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159251) (lf 79171280011280) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 819750793317302316) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852597349) (lf 9298239982621621616704) (lf 7852597349) (lf 7852597349)) (node (lf 2105583) (lf 828739301277106188) (lf 2105583) (lf 2105583))) (node (node (lf 1319063) (lf 900805692213133336) (lf 1319063) (lf 1319063)) (node (lf 127007486189767) (lf 113256140750892) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941613) (lf 981902372954128470) (lf 1941613) (lf 1941613)) (node (lf 3490077) (lf 972892978165727252) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79174032212100) (lf 3359067) (lf 990893079265771576) (lf 79174032212100)) (node (lf 11745452175) (lf 1135017065582231576) (lf 11745452175) (lf 11745452175)) (node (lf 981902380672499858) (lf 9298059832039456702516) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582389332) (lf 122610312052828) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1224996691971784712) (lf 5637693484) (lf 1062977069904658536) (lf 1224996691971784712)) (node (lf 100617327796375) (lf 7600896313666168111132) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 9150485882748046737466) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 107761266819080) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107389979) (lf 9297969740255699828752) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 927840484519739436) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274535) (lf 1080973869248675912) (lf 7047274535) (lf 7047274535)) (node (lf 8658067553) (lf 990899679557025804) (lf 8658067553) (lf 8658067553))) (node (node (lf 6509830173) (lf 113254932512792) (lf 6509830173) (lf 6509830173)) (node (lf 15638012103) (lf 138546787385388) (lf 15638012103) (lf 15638012103)) (node (lf 1135039063399416036) (lf 107761267105800) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359023) (lf 8707691956389057855526) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 882803394908405802) (lf 1106053)) (node (lf 1368103) (lf 864790088797028376) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 927837185985052718) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040714415) (lf 1004411578487455764) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 3342691) (lf 115461874925628) (lf 1155085)) (node (lf 92487031319405306755432466) (lf 1080983764853276696) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 118211661586583) (lf 1116991671688233012) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 1062972122370768988) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 79169937670160) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542169) (lf 85767544733724) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826911) (lf 900825485033406528) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 8560280116893024223240) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280084) (lf 900799095412162576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 102260219002924) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121032777) (lf 1135026961187029068) (lf 8121032777) (lf 8121032777)) (node (lf 3260675) (lf 7453250299084138692628) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 1062957275608350762) (lf 10000375941)) (node (lf 162734700691464) (lf 981884780365135896) (lf 162734700691464) (lf 162734700691464)) (node (lf 12322920488879339945998) (lf 9150666020136072118318) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952557) (lf 122610043404330) (lf 17248952557) (lf 17248952557))) (node (node (lf 86321394720907) (lf 3342709) (lf 990900782826750022) (lf 86321394720907)) (node (lf 64324987412501) (lf 85767544471580) (lf 64324987412501) (lf 64324987412501)) (node (lf 104575551798932480008470554) (lf 927841584031563830) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 13872528070710259515448) (lf 882786899952041992) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 99516339626117) (lf 8855139796094808195088) (lf 99516339626117) (lf 99516339626117)) (node (lf 136352328261814) (lf 1134992876326518812) (lf 136352328261814) (lf 136352328261814)) (node (lf 942187) (lf 105559559405632) (lf 942187) (lf 942187)) (node (lf 1153060609204256988) (lf 8707610877302113878028) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 990879889489035404) (lf 1134986279256752144) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1026930679425286276) (lf 981894675969933356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960491) (lf 9298239990318203011150) (lf 7449960491) (lf 7449960491)) (node (lf 3227925) (lf 1062930883168141332) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 891820490304831538) (lf 11208417415)) (node (lf 59927477723149) (lf 927847081589604376) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728595) (lf 7600923348458071916596) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 122610311200828) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745239183) (lf 3441023) (lf 134154915709044) (lf 11745239183)) (node (lf 1499191) (lf 810733701276532764) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1135007169977778230) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956185305) (lf 8560054936911655288840) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14429905047) (lf 6641611572038928285712) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026797) (lf 927837185984806956) (lf 35738222026797) (lf 35738222026797)) (node (lf 15638241477) (lf 109957605851208) (lf 15638241477) (lf 15638241477)) (node (lf 2056431) (lf 8560117989505461846028) (lf 2056431) (lf 2056431))) (node (node (lf 1269911) (lf 963856087935844376) (lf 1269911) (lf 1269911)) (node (lf 7896134315035445444742) (lf 119852807913516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930605) (lf 1117012562409160794) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424553) (lf 8707854076080038838292) (lf 3424553) (lf 3424553)))) (node (node (node (lf 109960827576454) (lf 3244381) (lf 909834889216999480) (lf 109960827576454)) (node (lf 131403384971431) (lf 6443073560) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045651) (lf 98962489573428) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676543674628493180980) (lf 129755526299743) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1187983) (lf 98961147322420) (lf 1187983) (lf 1187983)) (node (lf 9076653869361651925158) (lf 9150422815860589019164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057741) (lf 1080966172667117626) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599003) (lf 1062924286098374664) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 8855256889685120040976) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810925) (lf 1116991671687872556) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638257863) (lf 9298276015816687157320) (lf 15638257863) (lf 15638257863)) (node (lf 8658034753) (lf 8560199054298754662412) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346513) (lf 6442811416) (lf 4362346513) (lf 4362346513)) (node (lf 15638012101) (lf 810743595539005486) (lf 15638012101) (lf 15638012101)) (node (lf 138554573168868) (lf 1044909887320743944) (lf 138554573168868) (lf 138554573168868)) (node (lf 3506479) (lf 118758396362790) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3326269) (lf 972878685990748202) (lf 1138823)) (node (lf 100067236438150) (lf 98961684070424) (lf 100067236438150) (lf 100067236438150)) (node (lf 1053955576127045770) (lf 1116988373153185838) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323242088) (lf 118757188689940) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42332338626565) (lf 3342701) (lf 129755526299708) (lf 42332338626565)) (node (lf 102816485367955) (lf 138546787385368) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798002144061571222) (lf 9298276004821570879540) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 6124949611188743929864) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 79171279847440) (lf 1220629) (lf 1220629)) (node (lf 66524279119897) (lf 1080949679992700956) (lf 66524279119897) (lf 66524279119897)) (node (lf 778319) (lf 927847081589702720) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 6567707499954620760076) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86322065875085) (lf 9150485859658302554128) (lf 86322065875085) (lf 86322065875085)) (node (lf 17248559289) (lf 1135009369000722476) (lf 17248559289) (lf 17248559289)) (node (lf 136905372803301) (lf 1117024657037197388) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326211) (lf 7453286327881157722132) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 1062968270724628522) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 1135007169977434136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893197967) (lf 819754094670823476) (lf 13893197967) (lf 13893197967)) (node (lf 1974505) (lf 1004423675128807474) (lf 1974505) (lf 1974505))) (node (node (lf 79174300680324) (lf 3449251) (lf 990902981850005578) (lf 79174300680324)) (node (lf 64325524299797) (lf 1116978477548273692) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139091) (lf 1116992771199696950) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554793) (lf 8559955857719852957704) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 98966046916740) (lf 819734300642869264) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124558541550665754) (lf 9298140883638609985564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 8855401031261475225664) (lf 1990885) (lf 1990885)) (node (lf 1056863) (lf 8560054939110678544396) (lf 1056863) (lf 1056863))) (node (node (lf 778273) (lf 1116971880478933008) (lf 778273) (lf 778273)) (node (lf 47834058006599) (lf 1135017065582231596) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726091) (lf 1080983764853276756) (lf 15906726091) (lf 15906726091)) (node (lf 3375385) (lf 945863683820109844) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3277139) (lf 990899682107162674) (lf 1122313)) (node (lf 11068532865973856059404) (lf 105559559241752) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 63227757748243) (lf 864790090944610356) (lf 63227757748243) (lf 63227757748243)) (node (lf 9224480056519836713138) (lf 122608835657798) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 13086916632) (lf 1062977068562481256) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 7084369465202851627036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817037) (lf 7379562422871689527354) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445854497302812360920) (lf 8707664918298619166728) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10330320810210796666888) (lf 7084360451406527102992) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064504349) (lf 1080959575597105196) (lf 33539064504349) (lf 33539064504349)) (node (lf 1941733) (lf 7896134315027861192776) (lf 1941733) (lf 1941733)) (node (lf 2023647) (lf 990868890009960460) (lf 2023647) (lf 2023647))) (node (node (lf 1237135) (lf 1134992876326060056) (lf 1237135) (lf 1237135)) (node (lf 1646665) (lf 138546787287084) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623630630956) (lf 1135039055815114848) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260715) (lf 8560054953404329705510) (lf 3260715) (lf 3260715)))) (node (node (node (lf 5033271307) (lf 3318163) (lf 1044942878038360120) (lf 5033271307)) (node (lf 16174669969) (lf 113255335444504) (lf 16174669969) (lf 16174669969)) (node (lf 1531287651155091538) (lf 927840484922605620) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 139104664576181) (lf 118760544133190) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10805715085) (lf 5637767235) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 7600923335263932383260) (lf 1515577) (lf 1515577)) (node (lf 51132995575837) (lf 102261024522298) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846250203) (lf 118760410251272) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 837748700628860944) (lf 14698111115) (lf 14698111115)) (node (lf 95509714830349899516968988) (lf 900819985864507436) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16577781959) (lf 1080977167783411788) (lf 16577781959) (lf 16577781959)) (node (lf 17249050873) (lf 8707854071681992327180) (lf 17249050873) (lf 17249050873))) (node (node (lf 12953329821) (lf 810743593928343576) (lf 12953329821) (lf 12953329821)) (node (lf 15638143177) (lf 819750795330633774) (lf 15638143177) (lf 15638143177)) (node (lf 7584211023) (lf 122608700981260) (lf 7584211023) (lf 7584211023)) (node (lf 3277107) (lf 1098969576328626214) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1089541) (lf 3440961) (lf 1044928579018129450) (lf 1089541)) (node (lf 1035927981531652230) (lf 1080962874132037656) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132458688525) (lf 963865983540953134) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200706664) (lf 1099000914557960212) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 42334217674757) (lf 3441009) (lf 134154915053628) (lf 42334217674757)) (node (lf 1089971177462849682) (lf 783712100156801052) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 136354006221000) (lf 864791189114060854) (lf 136354006221000) (lf 136354006221000)) (node (lf 16577781975) (lf 630578718649188360) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004497941) (lf 702640709660016656) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639513) (lf 927827291588378652) (lf 8120639513) (lf 8120639513)) (node (lf 1585337444088922204) (lf 105559559340096) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304224719069) (lf 8117234002149041668108) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682645) (lf 79171280273424) (lf 121506840682645) (lf 121506840682645)) (node (lf 614467) (lf 105558753935404) (lf 614467) (lf 614467)) (node (lf 1117024664621465828) (lf 1117005965339295822) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326221) (lf 882806691966943252) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 828760191998033970) (lf 4764803079)) (node (lf 102266259726474) (lf 102260219002904) (lf 102266259726474) (lf 102266259726474)) (node (lf 13893181585) (lf 7379535397975390371892) (lf 13893181585) (lf 13893181585)) (node (lf 7852679219) (lf 1004413779926663224) (lf 7852679219) (lf 7852679219))) (node (node (lf 1171471) (lf 3187075) (lf 118761350266962) (lf 1171471)) (node (lf 134702591025331) (lf 783712102706954268) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003542139035) (lf 9150512902146787754038) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775456441) (lf 747672308961034248) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838675991) (lf 79169937834000) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109979) (lf 9150666010240467468316) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990891) (lf 1080969471202164800) (lf 1990891) (lf 1990891)) (node (lf 909407) (lf 972875385442549772) (lf 909407) (lf 909407))) (node (node (lf 778263) (lf 85764859985944) (lf 778263) (lf 778263)) (node (lf 98531217785703672605851654) (lf 131948912148524) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250187) (lf 138546787385428) (lf 16846250187) (lf 16846250187)) (node (lf 3490073) (lf 1062957274131955732) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1677860873) (lf 3359063) (lf 1062968271261499442) (lf 1677860873)) (node (lf 11142328850567594852390) (lf 109956263641112) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438020455122562727954) (lf 900818886621462580) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 122609640964178) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035172900632860393480) (lf 109955995164716) (lf 990910679370924114) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 9150404801462079504412) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718605909) (lf 8855301948771138011194) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302006923448) (lf 972878683709046792) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10330428900450345582600) (lf 810727103401459728) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570860061) (lf 837768490630152236) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892455) (lf 1135017065582329928) (lf 1892455) (lf 1892455)) (node (lf 9445859000902036996286) (lf 891820487754694668) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1318945) (lf 102258474057752) (lf 1318945) (lf 1318945)) (node (lf 180326886875144) (lf 1080983764853276716) (lf 180326886875144) (lf 180326886875144)) (node (lf 110016824881924623227781164) (lf 860288693024784392) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3391789) (lf 8707664934791293583398) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11476770955) (lf 3473761) (lf 1062968271664152632) (lf 11476770955)) (node (lf 16107552912) (lf 117653516222488) (lf 16107552912) (lf 16107552912)) (node (lf 12618104422856248672278) (lf 98962489638964) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664461493) (lf 1062972121162809418) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422724115) (lf 119853210615843) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 9150449837458353291292) (lf 66524279136309) (lf 66524279136309)) (node (lf 105181121531399715726983196) (lf 1080966172667281466) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2072701) (lf 1098986070345678856) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477269) (lf 8855274904083629555728) (lf 33537319477269) (lf 33537319477269)) (node (lf 516143) (lf 100062001020972) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 119852807913548) (lf 1908841) (lf 1908841)) (node (lf 17249018049) (lf 9003074034455920082956) (lf 17249018049) (lf 17249018049))) (node (node (lf 352291) (lf 927837185984806936) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 837765194645454894) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 1004423672578670604) (lf 16175194347) (lf 16175194347)) (node (lf 3359031) (lf 1062957275339915302) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548875) (lf 3359035) (lf 8707908129171172032550) (lf 548875)) (node (lf 1867908) (lf 1135002771930857496) (lf 1867908) (lf 1867908)) (node (lf 99740291179273090748661770) (lf 900815588623450158) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 122605479100436) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3195235) (lf 9003074058645175894072) (lf 13624369291)) (node (lf 32439284441139) (lf 138546787287064) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415303) (lf 981883681256456244) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982748852) (lf 127558315868264) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12013707411) (lf 837748699420622864) (lf 12013707411) (lf 12013707411)) (node (lf 8120639543) (lf 9150485866255372320796) (lf 8120639543) (lf 8120639543)) (node (lf 138553297944732) (lf 9298276008120105762874) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727329235005) (lf 1044953869933412360) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569869) (lf 864770299735310352) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581121) (lf 900822184887795756) (lf 1581121) (lf 1581121)) (node (lf 66528037642313) (lf 981902372551442508) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195139) (lf 8707610881700160389140) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 118760410529834) (lf 10000343173)) (node (lf 162731479318536) (lf 100060658843672) (lf 162731479318536) (lf 162731479318536)) (node (lf 12249124504285601153036) (lf 1135002771931168814) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1974511) (lf 107763548807210) (lf 1974511) (lf 1974511))) (node (node (lf 81000834017453136398098442) (lf 3178869) (lf 1099008059235991612) (lf 81000834017453136398098442)) (node (lf 64325255864371) (lf 900805692213264412) (lf 64325255864371) (lf 64325255864371)) (node (lf 16644776136) (lf 9150449851752004452406) (lf 16644776136) (lf 16644776136)) (node (lf 66528306077753) (lf 8707493781512778776584) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83418980840614172431630340) (lf 702640711807500304) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532897460) (lf 85768350105628) (lf 105565532897460) (lf 105565532897460)) (node (lf 876645) (lf 9150512907644345892928) (lf 876645) (lf 876645)) (node (lf 1153060609606975708) (lf 882796795825274892) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489084564) (lf 79171280338960) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1728707) (lf 1116998268757737516) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 1117005965339394126) (lf 1925227) (lf 1925227)) (node (lf 3490065) (lf 945837291111677972) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355786375) (lf 3408207) (lf 1044932977064640562) (lf 13355786375)) (node (lf 33538124898317) (lf 1135009369000722456) (lf 33538124898317) (lf 33538124898317)) (node (lf 131955221397648) (lf 9297996781644673400884) (lf 131955221397648) (lf 131955221397648)) (node (lf 16443662547) (lf 1099000916973879352) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 3539325) (lf 120960776175708) (lf 5301985295)) (node (lf 16443187381) (lf 7379508363183486566428) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956933029675210) (lf 8855419040162426601526) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905641238745) (lf 765686707470549000) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429642899) (lf 1080943082922672144) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998013082) (lf 864786790262095916) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852630117) (lf 9298276011418640646208) (lf 7852630117) (lf 7852630117)) (node (lf 2105567) (lf 882806691430072332) (lf 2105567) (lf 2105567))) (node (node (lf 1319055) (lf 85767007469592) (lf 1319055) (lf 1319055)) (node (lf 127008023060679) (lf 1080977167783411756) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722712141) (lf 1080981565830070358) (lf 62129722712141) (lf 62129722712141)) (node (lf 3522845) (lf 990910675210174484) (lf 3522845) (lf 3522845)))) (node (node (node (lf 900799099506311300) (lf 3391835) (lf 1044936275599523896) (lf 900799099506311300)) (node (lf 16040452267) (lf 113254932774936) (lf 16040452267) (lf 16040452267)) (node (lf 1089988771729391762) (lf 927840484519936052) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582389300) (lf 127556503724136) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1224996691971768328) (lf 138546787147820) (lf 1099008065946943596) (lf 1224996691971768328)) (node (lf 135801968418983) (lf 837755298235498524) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767885) (lf 9298059835337991585850) (lf 53332555767885) (lf 53332555767885)) (node (lf 8255135803) (lf 118756383096840) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 7084369458605781860368) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311917) (lf 98961684070444) (lf 68723839311917) (lf 68723839311917)) (node (lf 6912794663) (lf 1117002666804510792) (lf 6912794663) (lf 6912794663)) (node (lf 8658067521) (lf 1044942875085570060) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214797329) (lf 5637505048) (lf 2214797329) (lf 2214797329)) (node (lf 13490512009) (lf 1117024657037197356) (lf 13490512009) (lf 13490512009)) (node (lf 131957302051044) (lf 122608700948488) (lf 131957302051044) (lf 131957302051044)) (node (lf 3408175) (lf 9002839861568947552294) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 8707664936990316838954) (lf 1138821)) (node (lf 3691372583) (lf 900818886352863256) (lf 3691372583) (lf 3691372583)) (node (lf 120410416439435) (lf 95663149383726) (lf 120410416439435) (lf 120410416439435)) (node (lf 8855513644349823500462) (lf 1004413777510744084) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42332338626571) (lf 3178857) (lf 14497120316) (lf 42332338626571)) (node (lf 102816619602099) (lf 1135026961187029016) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116066455) (lf 1135006070466150452) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 1099000919389798492) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 79170474541072) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023605) (lf 963856087936237596) (lf 66524816023605) (lf 66524816023605)) (node (lf 794719) (lf 8855337980866691924032) (lf 794719) (lf 794719)) (node (lf 114852675792889672658288700) (lf 8707854069482969071624) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 900799095949033488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601568) (lf 102261024309292) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 108807751488355205487820872) (lf 131948912312396) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3285391) (lf 6789203541226405904404) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1155205) (lf 3293511) (lf 1098986072627380266) (lf 1155205)) (node (lf 1400875) (lf 100062001020952) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 9298239972726016966702) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17248952557) (lf 1004423674591936554) (lf 17248952557) (lf 17248952557))) (node (node (lf 86321394720901) (lf 3252619) (lf 1062958376864809030) (lf 86321394720901)) (node (lf 33538930286613) (lf 963856087935975452) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961242) (lf 100061195894838) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496543863466164280) (lf 7453151213295266594824) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 810733704834072708) (lf 9150287701274697891856) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136352328261812) (lf 8043744272225569259548) (lf 136352328261812) (lf 136352328261812)) (node (lf 106994141370981130044981282) (lf 1080969471202066496) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056891) (lf 6789167508031340363788) (lf 1056891) (lf 1056891))) (node (node (lf 270363) (lf 963849491537641488) (lf 270363) (lf 270363)) (node (lf 1026930679425286276) (lf 109957605818412) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7181262891) (lf 117654187327572) (lf 7181262891) (lf 7181262891)) (node (lf 3277077) (lf 1098959680723976212) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3162451) (lf 909834888814346290) (lf 13355901063)) (node (lf 1351112876580225036) (lf 105558753935384) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 50033618231379) (lf 864790090139303988) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 129757338239036) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892722831) (lf 3539327) (lf 1044956072983199836) (lf 13892722831)) (node (lf 31339772796967) (lf 8855247889082935050268) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 9150666024534118629430) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956185273) (lf 8707628889501600137224) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 963870385950048390) (lf 783705505637187600) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738222026781) (lf 95663149137964) (lf 35738222026781) (lf 35738222026781)) (node (lf 1908965) (lf 1080973869248512072) (lf 1908965) (lf 1908965)) (node (lf 2056415) (lf 8707691942095406694412) (lf 2056415) (lf 2056415))) (node (node (lf 1269903) (lf 85768349646872) (lf 1269903) (lf 1269903)) (node (lf 8486430125394151096454) (lf 6443139116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722466349) (lf 1135026961187078234) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522857) (lf 8707908119275567382548) (lf 3522857) (lf 3522857)))) (node (node (node (lf 109960827576452) (lf 3277149) (lf 945863686236028984) (lf 109960827576452)) (node (lf 8781505959233624260750) (lf 131948912148504) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995624981) (lf 1080962874132234292) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187076642734132) (lf 129757338959980) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9731940489) (lf 105558217064483) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 9297996768450533867548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555702301) (lf 1116994970222952506) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980598971) (lf 891820487486259208) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 9150404794865009737744) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 1135006070465789996) (lf 68723570810909) (lf 68723570810909)) (node (lf 15638257831) (lf 113255335444556) (lf 15638257831) (lf 15638257831)) (node (lf 8657969249) (lf 1044953870201847820) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830161) (lf 131948911886360) (lf 6509830161) (lf 6509830161)) (node (lf 13490495625) (lf 810743596075876398) (lf 13490495625) (lf 13490495625)) (node (lf 1957999) (lf 1004384090159480844) (lf 1957999) (lf 1957999)) (node (lf 3522863) (lf 990883183661121574) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 8707691958588081111082) (lf 1204359)) (node (lf 126456052433063) (lf 963869282075574296) (lf 126456052433063) (lf 126456052433063)) (node (lf 1053962173196812426) (lf 1135002771931103278) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657386792662171752) (lf 122610043224084) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 24740957921293) (lf 3285391) (lf 134153572876348) (lf 24740957921293)) (node (lf 133603213615283) (lf 1117024657037197336) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002144061472918) (lf 837769592691966006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 6272523563778688778248) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944596496403) (lf 1080943082922508304) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362543129) (lf 1116978477548535836) (lf 4362543129) (lf 4362543129)) (node (lf 1827035) (lf 105558754033728) (lf 1827035) (lf 1827035)) (node (lf 139105067245789) (lf 6789068428839538032652) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572230805) (lf 9298059812248247402512) (lf 121506572230805) (lf 121506572230805)) (node (lf 17248559265) (lf 900825483422728236) (lf 17248559265) (lf 17248559265)) (node (lf 136904835899593) (lf 1135039055815114828) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178765) (lf 972875385979420692) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1613957) (lf 3162443) (lf 8707908131370195288106) (lf 1613957)) (node (lf 102816082649227) (lf 864793387331960856) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714439) (lf 8855256909476329340980) (lf 16040714439) (lf 16040714439)) (node (lf 2105585) (lf 122607895019576) (lf 2105585) (lf 2105585))) (node (node (lf 85771571798154) (lf 3473785) (lf 1044946177378549834) (lf 85771571798154)) (node (lf 11363716799950966136882) (lf 1134992876326191132) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510733439131) (lf 1135007169977614390) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775554777) (lf 8707529810309797806088) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 98966516703364) (lf 837748699420786704) (lf 98966516703364) (lf 98966516703364)) (node (lf 94905178124558541550600218) (lf 1080949679992864796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 981890278326222912) (lf 1876163) (lf 1876163)) (node (lf 1007735) (lf 9002776796880513089548) (lf 1007735) (lf 1007735))) (node (node (lf 221207) (lf 1134986279256850448) (lf 221207) (lf 221207)) (node (lf 47834057990151) (lf 113254932774956) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726059) (lf 1135026961187029076) (lf 15906726059) (lf 15906726059)) (node (lf 3408153) (lf 118760410349588) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13745036271623) (lf 3342675) (lf 1044942877635706930) (lf 13745036271623)) (node (lf 1351139265865949196) (lf 1080969471201902616) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 63228026183699) (lf 8855301945472603127860) (lf 63228026183699) (lf 63228026183699)) (node (lf 2007157) (lf 111063828521034) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 85767544397852) (lf 1099005865581510760) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 819740899189112860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 864793388137316410) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812360888) (lf 9002812823478508863496) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330428900450345598996) (lf 7379508356586416799760) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860085) (lf 1116988373152940076) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 109957605916744) (lf 16443547845) (lf 16443547845)) (node (lf 2023615) (lf 1044912086343712780) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 95660598984728) (lf 1826967) (lf 1826967)) (node (lf 57729259986953) (lf 117654187327532) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016382146554406048989228) (lf 1135043453861691488) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3309867) (lf 8707628905994274553894) (lf 3309867) (lf 3309867)))) (node (node (node (lf 5033517067) (lf 3375457) (lf 1062957276547874872) (lf 5033517067)) (node (lf 16174817425) (lf 113256140750872) (lf 16174817425) (lf 16174817425)) (node (lf 12544308438262509879316) (lf 927840485727911988) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028069) (lf 118760812568650) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187981) (lf 6443073571) (lf 1187981) (lf 1187981)) (node (lf 35737953558581) (lf 864776895999770652) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718556701) (lf 1080966172667183162) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 990899679288590344) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 7600896307069098344464) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 100060658843692) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 1117005965339246668) (lf 16577781927) (lf 16577781927)) (node (lf 17249050865) (lf 9003001976861882023948) (lf 17249050865) (lf 17249050865))) (node (node (lf 12953329809) (lf 819750793317302296) (lf 12953329809) (lf 12953329809)) (node (lf 14564270217) (lf 819750796135940142) (lf 14564270217) (lf 14564270217)) (node (lf 7584210991) (lf 1004413776973873164) (lf 7584210991) (lf 7584210991)) (node (lf 3309875) (lf 909834888009039910) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 872488965) (lf 3473729) (lf 1098971775351881770) (lf 872488965)) (node (lf 3825524745) (lf 1116991671687872536) (lf 3825524745) (lf 3825524745)) (node (lf 59928551710733) (lf 981880382318870574) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507192107241) (lf 107764958674982) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 42334217805837) (lf 3457393) (lf 1044956066809086012) (lf 42334217805837)) (node (lf 1089973376486105234) (lf 810733698323677212) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14564376776) (lf 7600923349557583544374) (lf 14564376776) (lf 14564376776)) (node (lf 16577781943) (lf 882782501905465352) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 6641530507245635469328) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288719541) (lf 8855364982673246896156) (lf 106115288719541) (lf 106115288719541)) (node (lf 1585320401457348640) (lf 1080969471202000960) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 141304224653533) (lf 8707529812508821061644) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506840682637) (lf 1080943082922934288) (lf 121506840682637) (lf 121506840682637)) (node (lf 680003) (lf 963875879145439276) (lf 680003) (lf 680003)) (node (lf 1080992019110461640) (lf 1135020364117213262) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375377) (lf 8117396136133673811988) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4765048839) (lf 3293515) (lf 882806693980209202) (lf 4765048839)) (node (lf 128655344124075) (lf 981886979388424216) (lf 128655344124075) (lf 128655344124075)) (node (lf 16174932113) (lf 837768491838160948) (lf 16174932113) (lf 16174932113)) (node (lf 7986896947) (lf 1004418177973239864) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140973579) (lf 3391869) (lf 990907379896516690) (lf 1140973579)) (node (lf 12148170901) (lf 783712103512260636) (lf 12148170901) (lf 12148170901)) (node (lf 138003407855819) (lf 100062001266742) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775325369) (lf 882796795556839432) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3691175955) (lf 79170474704912) (lf 3691175955) (lf 3691175955)) (node (lf 138001260044443) (lf 9298239962830412316700) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990851) (lf 1116998268757999680) (lf 1990851) (lf 1990851)) (node (lf 115457138689183988937637950) (lf 8117369110137863028748) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778255) (lf 783712100156669976) (lf 778255) (lf 778255)) (node (lf 98531217821732469624815622) (lf 136347495530540) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846250155) (lf 1117024657037197396) (lf 16846250155) (lf 16846250155)) (node (lf 3391773) (lf 1098986071150985236) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852274697) (lf 3408215) (lf 1098997068280528946) (lf 40133852274697)) (node (lf 11142328850567594852366) (lf 109956800512024) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361377491) (lf 900818887158333492) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 14497120351) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035172900632860393480) (lf 5100634147) (lf 1098997070428012626) (lf 10035172900632860393480)) (node (lf 101717107859607) (lf 7084387479601361141788) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398294557) (lf 9150449853951027707962) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445854496202495295672) (lf 8560117987306438590472) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1269787) (lf 810727104206766096) (lf 1269787) (lf 1269787)) (node (lf 35738221977645) (lf 864790088797028396) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449944167) (lf 8043744296414825070664) (lf 7449944167) (lf 7449944167)) (node (lf 2105473) (lf 909834886264209420) (lf 2105473) (lf 2105473))) (node (node (lf 2214830105) (lf 105557411594264) (lf 2214830105) (lf 2214830105)) (node (lf 13490512069) (lf 1135026961187029036) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091627) (lf 1004403881100640264) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457325) (lf 828753594928267302) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13624254603) (lf 3490145) (lf 8707854095871248138296) (lf 13624254603)) (node (lf 131954281660560) (lf 119852807913496) (lf 131954281660560) (lf 131954281660560)) (node (lf 12618104422856248573974) (lf 1080962874132299828) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1135043461982863588) (lf 1099000918181838922) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5570207763) (lf 702640708586242064) (lf 5570207763) (lf 5570207763)) (node (lf 4362543159) (lf 9298023790048298139676) (lf 4362543159) (lf 4362543159)) (node (lf 105181121531399715726917660) (lf 1116994970223116346) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 68727732084829) (lf 972888579313844232) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 33537319477261) (lf 9297996761853464100880) (lf 33537319477261) (lf 33537319477261)) (node (lf 1581247) (lf 1080963973643681836) (lf 1581247) (lf 1581247)) (node (lf 66528037642343) (lf 6443139148) (lf 66528037642343) (lf 66528037642343)) (node (lf 17248952513) (lf 6567788569145960087572) (lf 17248952513) (lf 17248952513))) (node (node (lf 417827) (lf 95663149137944) (lf 417827) (lf 417827)) (node (lf 50033081294923) (lf 8855274920576303972398) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 1044912086343999500) (lf 16175194343) (lf 16175194343)) (node (lf 3424567) (lf 1098986072358944806) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p35479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x822913d2271ffd48de132923581020902919c09b222148c60d1816d0a0548be3d888aaa45b177c2f08540a457011402883fa8a6f01442bc83d281ab0354068801a8027004c29b8206a443143c3b98520a17b1dcc275811f1d6a464c9104c9ba17a11c47db4a2599360c5c51252298dda14043934c9b94920c1464d4467874e119a913cff908e23e0a912c36509d648528f6c02923da14c410352238ade4484006821aa443078c1a7921f82c2063285fc471217d487623890c0819305d406481daa4371dac2899213089e219443388cb118221dc42f8521036211f290cc76b09d63ad490bc1e5110606343e3c8250f8d48560f89200a4270594373844f095d48463778342847308e41a145258a1e14921d7c02b075d483e28c849ca41b15bc2d0520b84c6086400a823ca41317fc2fe8540a40f21ec459c8b511653ad628781e509d61482759c31d060e0c645114eab9dd63a940c08eb49d273aac7598185030e3a4a759ceb303023a8a8fcc56f0b393aae7558e9d03063ba28dfc55b237d119e3298466994f329c8fc4cdf99be2bf4576834d1569119e0898466a40b2a1402e89aaa407480c59c84e7162d480e27584f51b21480628787730a4245dc8814cdf99be2e9c1a78b92a3ff2a4c02e89b4868b0e041a251fd8052011403251fb8b5601cc2978233111a1f6640b87d8994f0c5c1828ca6a3f328cc17f8a58a3ef042423451f5a3d247b28f9c027026247c600b8064a3df146425042378542006c11b8173068d47b6022821aa3d7145c28c8462a3d315dc2b9875c851707fc1454cdf86b20d9466f51e7874e042423351e58dde0d128f1cd21162e0d3c67751698eee45a21ccc779073147861d38466944b289417f8a48a3bf155410351dd804e01aa896c56f042d1f9689687e4a3b7030c130434787020d1a8ecc3810dde0d1a8ebc16b035147562e080890485472e03985ab0142472c8e851d38c16181c2a051d183fa01cc11a51cf931a2c0404b8baaa15743241eb90aaa39b3d947b4841b1ebd472e3e88796a3931d2c3a086dca38f107486851c583fa01dc11a51c38ab600dc10447b190ea1ec28e0c02f04051ece40b87b2a37f00dc10346fb8a7214ec37d51bd8a6614d437d51058af244128ddc123031946e63bc8728a36f17dc1be80c304bd46d645f88c111350e3e3b2837703e20d9c1c751b38bee173430c438d8ece0e328d8c50f0ede148a8d7c2c9234946b62a387050bb546ae3f887aa8d9f02ec3ba875c8d7b1af4367875c8fe322f43f851a9a35217342e78d92a3532eec2e58be4a34f0b148d2c0330411468e2a086710bc54686089846a85ab0dec16a517186ee45c28cfc05104d608628cec07f0825466e0b681690825466628c85ed0036059c0ed519791961f928cac50f0a46062c8c9c879232323043df518f8d1a45ba8c6c76f0a1e17d4217861b231744b442240bb8dd61ba42a040b7816e003c05d518980fe10528c3c5bd08221bc42a0518586fe0e62364c54b0d9216728c1c1b901c5460637685010e512d464a0827116a145fe0b184b0a2fb17dc30d517b8bee083c130517980fe105a8bbc82110ff220443f51758a9e45ce0178206a2e307c41c8516f86f6083c2fb826103760b5a8b6c6e702ca0cd28b5c3810dee45a62fe875ca2cf145c1c086f90eb945963298113053906b632185410d2a1a0a0d5c1ab038606b28acc52f22b2176a8b1c317060a32728b0c0f70169457e8a98f488dbf1bbc3ae46db8dbe1d0c36d515d8eee1c8a8adc85d11961ed28acc891117a22128abc70308e619b28a7c025229d455607c806481e303c40325153849a418a8a8c55b20e1453e07880b4a29b184413e514b8e0a19b28a4c6a1029a0bba8a3c0f900d1451623880ff0251450e350814d09291ebe44b87ae906f20dc45e8796875b00c41d65141827a1a2c0ad86b1227f1ef444088b8a27b0dec09d868d05ae44ee35887fd119622c209bc54f040904ce09b8011026501be03e80b080db01bc006806ca2730fd42cd91378d761b343ae5135874a44d22eec2df0bb3013410d45278bba149c2ec412f820a04ba89ac5c101121052899c3a107d60eb2898c6f7068544be03e826304810416082810303b51cb628d860d08711cae39587410e5920be43a882e87570e841d5512d91962262413c8bd106d1e163c28826a257041c09a47d1917a1f421d8c55307610eae1f583aa90ab16ac2d490228f1f1e3c42a5129821204c2893c019026120a6314859e8feb1e3c3fa47898f1220a2892c3a10755448e1628202a243153c103511f87420eba88ec3a10761446e2ed8837117a224288bc54d222d44662a7855b0aaa435288bc3a107da0eb288ac3a10aae0ec241fc6350b3d1e4e3c9883ea2271fcc3e9c8af0fa544460f5850f00ba148c887c0e7221b21f43d2c8a10f4917b60a3814b003517a62f685330bd1442e0a4814500354426376816d0995441e06180e4a20b014410d510386ee0e3a343c09701b91a0634385350d0144068809103062a0bf45115103a202329c17d8a58a2030c3c17b830d146543fe0e281cd035143f6839841d20d943ee0b4816d082d43e6836841f20ed43de2a286a70cc91d263a48747032e06740ed50f5838e073c0d450f38e921d040b583448a7f041c00d853f053d43c63a48747009201340ed50ef80620ec2876c1f10719) (ReplayFast.packedGroup 6 0x20d641a887c91132224430847ea5b3017c07252d7827204540aa52d5a4fa1862969c1ef00be4b46292924102b54b3e0189124a59b056c3dc87a2a597017c07392c9a21a1492963d1970f3d4b1637383ff09614b0e93d815aa583442c17852bf818e10ba95ec4f10d1d4a5637c84ce919f047c0ab468f83ca025c926929510fa06e43d280e28bf31b940b0837909e21d940f2850f10ee21e44039191111a0cdc19a818d031e1c4438788cf00e616ac31e80fd0132175c44887d10fe21f24119828b0d1e17e4443528f8bea4a3a95dc5350539231e94086188f8f1f1c46352b982ca1b9c19b52b782ca12c206ec1b901b94ad60228218a567154c1d452b1827a056a957c76722054ab62aa8204899b05b426652a78af20f4294ac1e5252949e63b192a7249922d637288b50bee08c444c9197100e49e412f52aba32e097a30ec1770df2133230bc61d0e66185a954c1e325494a9e43c887d111a225c95152a58ee2440a951c7110e721862950c5f7253f08c412f529d8f4e2082640c4e719014a6e0f8877322064a66410929790fe149294ad24d2326063a949c51f252321fc3f6528f818a10b2946c7a501c94a2e2a585a0a513225c30d528782c2063a942c07f01714a0e0c791930a3d4a0641188a4a4ff027c2e78256a4fb49d4292527b8f7a208293cc1b9066d49de2fa861aa4eb21fc451527381f201b2938c58b22f949be2fd8260a4db1f3c452526b81ca468c30d526981ce1e943e152678a3e49963889263911a21e2930d24d24bf44340724ca7827a329a92ec0c518f1496e43f851ea4b31f643df52578066153c1045255827a055a929c16d1911494602e809701cd443e0f7809b221e147a90dc0410086076a909c7910f2947ee2a4859ca3b706ec07251cba306063a8e3d10f249946ce071861923471ea44525195804a02c48c7c01500c9461e1e18496a2ff031407251698052080a8abc765227b13c428f50ed912e1862407c80f11053ace0898653053d329e3dc815a919f1c3c2a38710919b07f48fd48cb8aa2468a464c68b243523060f29194917f0c1c8c748bd8496472a290c76b0a4122d63b191b2915f0c2489e48a98a8e455a343c1e10d0d032628b80c8914314449094239870a08e244fc41f238d2206375916890eb0df48ed438d9d66329a1bbc377071921a6288917e88170e948c3439186ee0e4212fc37d04bd08d60fe8234846707f411943bf873a102a1dcc39b07710dee1cd83be85af0dec16b426186fa098212dc37d04b5101e1ce840685a70dec16942d186f60b4212ec37d04b90a360ff828c904b0ddc876438b86ee0e2a1c4c3770711116e1cf845a87770e6c1dd43bd87360ef21e0c39b078111661cf8458895b144425644b18a2212c2216c5150859208e4128822901f20944074805904a20123f7c8250fdd1f8e41287e28f9f20943e747a9904a1ea23e2c8810f892136440884c902f220443447a791021e9a3dec8810f79002e40b800a902b205c40a479d902e1e723fcc8170ff11e4643a879090e321d4438479b90ea1e6a44bc8a1113d212e450884a906b228441a47eb91421faa3efc8a10fbd216e45a885a90c322d44304833916a20ca446c8c1117d219e460886690b3230442c48439182210a404c8c110111f7646087dc910f232c44341c191960702432c8cb10c92176465885c908b232c42248079196201a3fec8cb0ff9222e44b88a890df225c4374813912e204a436c8af10d920ee457883a8f3322bc3cc47c9917a1f223c1c8bd0f05213e45e884e8e7f233c39f4889919a1cfa443c8c90e7d14be444852e910b221c29747c9910a14ba3dfc88d0a5d1e56445852e83831f240e0400b8f2a002a3c8c79100151e363c6800a8f171e2c00547878f0e002a3c1c7830015148e0f2850f0a4621e446087bf02c2063445f86e50e1e21dc4658807055a0cd2927c03522390cd61bc8334866f0de419b44af8a2212ba23ec51308f911fe289847e885f14542174405873a1012204c39d0811100e1ce840288bb0e7c22e451f8a1e148228ec50f0a390ec6287851e87430e841d8522183e24882908c38124210ebe1d083ae87330dfc1cc50ef874243ba8f2c38123c947de1d391f6a49b07bc8d851718ee645c28e2c5af2389466e1d2919aa33b0e948ce51a18ca646828bcc3a522f145b61bc916ca3130e948c443ad87420eb2898c381226144262809108a24700cc891524b806a0eaa137c38504dd10e628d8438898f145c26343a987420ea220cc3a50831104e1d2841288230e9420842ed87060bb2178c38305e10bce1c182f288c70e9c231434987020d221a1c38106850d061c0834088d70e9c2354465874e11921e8c3a307a1126628c8498892f146424b44958a321252175c38305d50bbe1c182ee87a70e8c1e943cf87460f3a1e5c3a307950f361d183cc882b0e9420a4417874a105a234c3a708d1124628c84908927146424944cf8a2e133a265c5170995132628b84c8899b145c26650fb874a43ea29bc3a30a6d49262aa9172a3d70e9c8f551af8ab246ba8a1c519228545261c19148a22f00c488b5247806a4452922c0fd051646ac094524382ae490643d87b9916a1ee291fc1e1012e1a1c0dc8188a47b441410d856f07f5467e2bc919e8f9b22d43e648639102218a3ffc8b50ffd48ee0b581a2a473085410b800d0a62)) (q (ReplayFast.packedGroup 6 0x4f562988216a52f14e420a4803a52e200a9e9c7890f0d4f46482830312114f3e2da9178a79b005405953cb8cf2129a9e4c43122694f1e2b183b8a78b12cc8bc53c387d60ea29e0c04707a14efe31585e8875f0fbc1d750ef8aae43ba9dec8030f7a055a9ddc3ed07514ee62598504a76f0fc42a683a8a76b044c32982a0a76716d42f147ef9a860c24652473f8bee09743f7873ea763156410353a187020e149d053af847e08f49d6c533001e081a9d5cba706022e0270fd1bf1c3d4ea61c2837f01ee09e29d3c64905354e9603980a8a7470ccc2d591d0a74301f411e437b87ae158c01e837aa73f12048f3445b8c82040422d43f38aae0fcc1d7539d81f209e29cdc0290ab208229ccc535002208229cbc383070a011410a539586c60dda443c3790dca221a326c6510c994e4e3728710a72316dc2f15303818e4c0a9c7c1eb271b055c3dc887b0a494e2e0bb86f90995498e3b29262a53b4a741c8538982c24e1e3728334a70b1a7c1794b6d83de2db29c1c1ef0a494e06348814305ad4b8e1b8823125c54dfe09e868b08f9202e3ff880aa6fb21ec43e88b3112e1ac439d8612a6f720144415379a216006c14882eea6eb4dd48d48be0a1db0794876536186124d829bbc30902761a3416b5375a35237542e98d8ea6e7162484153718d164d8c45c887f10c614949b7c1b108f94db62c49276a6d717343895369829a12629b3c6e324cd4d960f5815aa6c71a2c3564b7b827604f45bd536182764d329afc167034542d68e6889f21690436088810d03b54d762e785cb17d54d6e2c583daa6b313b427784d516694d5e4f985cb13dd4d562e78a98a6a74d4c27684f1138d4d4e53984ef13a94c5e1f79316a6a313b427784e716594d3e4f384eb13794d363b592d183d64b4296dc7670dc6138496d534b870205ac0ed534982d60d1a9a3c05f26214ca60a19328a34b0afc8d2534580fa4d0e2db8240a56f1b9c95b532582d647928abc1cf246e0d1a876c1610dce136419b9325031d169627c85cb0ec607948ab90ed24cd168e2d185310b494c1e3b181ef09d24c1a8e5c1e10f4e1f148e55341818a078499fd157267b44340714ad18ede07bc56852c983de49a696480e4831349a40c4533b80be056a99cc1b7066d4cde0f29156a66b1b8c3885333a64a0632425c84b10f945b6143916ca66313a40f59262a65f053424b532d89d249e2931c51f24c61c3a933c76524cd4cae0b581a6a6531a4416a5327812e46ca992c7c5101949e62e69278a1db21f439c90eca64700ec2b292128a4713c429153218f9a08aa98fc7910fad4c763b3931ba5860e4290dd21b00c94c66931851ea62f00ac89253158f7220741c852ef8aea0f42970c5330a7a1a0a929c559040948061018205001e32562998240991b218443d4c858dd6090a63cc11f031531c688692ec98c7219c43c44b1902e12c262cd29d22e131160f38bf380ba03925b6c0c501c52b462fa80c52365287e42e88770a49258e4b18a1f191a09d413b8c5903e22db44b18a1f191a31c49708ad124020d9c64a834d188a05ac8ec822f0eee1dcc21f8c7917e617ec0638c63015a090412f85df0fda321492d5201a5363232631c96303e632343b98c7124a6147c9008877232e211463152e189de0d949004c898a9e1682631c96303e6287c21f8c7918e2031c982930118c63224117850102da32541a892ef188946660579198992305849704a1f991a287c64852f78bee45ec979c7e50c3132466388c91191a1dbc4b192f315a207cc07b92530a3e21f444b8b6d0b9e186430b85f518f210f497b531382ce05a400d52f3a626316427792f2a6271dbc4b181f726262b4407b827117e62db42fb85cf0c32228c43f851f24a7134426a9252a6271dbc277851f10fa225c1388bf316da17dc2e78618943f07ac50f52e186ba4b82988c13b02b54c3e0b681a8994f0174653525da452069c32391e69903076c172826e98c7475c0d48c4502be05b46449305258a211e43388469873162c030926a92c730e44b18c8d03de320431b863116da31c404d8c85261e2fcc1398c590ee6147c887887d00c21e9463180e308764972987c1ef0186038c3cf87a5232e21f428f87330eca097c64a822f04623114986c16b23b1321627684d5192a46046444c81991a1124225827d01ae18346388b6d192232042e7896301361dbc0f7924d10f621e443e886110861e9444b842701c618641fe81bb0e7610e41d983c308fe3212985c5252482057297ec5f7018621dc43e91970f4a225c8db92fd01c54c263a1874b0e5122563ce8894a60f4b9c926530587fe4c0e2fd842c8c9b19343ae53018bf6097a97fc1f523ad4bf61258618a5f743ec21c52f98b7e0912929d25303514bde2c58c62845b162c11652f586e23d62978c161069e063a957c369255d30e64b18ad118e202640f08c8d09de4bc464886370c4e30e462c92f3a4020d945b64c3983c20dfc1398bf316da030c071879f0f4a465c43e91570a3e3254399825f10ea08bc118820f188a30e437791d90686070c0e9839905ba1d72978c09909de1dbc8888a1e8bf30d742fc52ef8df20d1a976c0c301c54bae3a9826ea5d31d9428f52e790fa225c3d28877232e030c2fb917d10ea088c07252e589a246e2971c16125c31b9419b52df8b6e08fa96ec76725b7440c388888d1035) (q (ReplayFast.packedGroup 6 0x5046f78bdf059e51ba5efd40f0e8e1d548d786d717bd334e0f791c697bf47bc6fd42cfa49e37d2105c74f0e8e38a43948bdf1c520b3c019820b19a63a447288e8e99a7334c38187071c9d334e74687051c990b3e5ef80331c52050473587470eaa082c89186d71a7637f47468e8f1c8a1a9c5f582cf22e614cc8978e2f04923932167ce4503ae1d541788e2519a60b3c71a8107057e4aec8d24d3b8e8e1d54019820b22461b5c7358df11a7651546e88e031c26375c2698dc29c0712ac7358e0328fe39fa701c6a708da370a6e8ce3f28fe12ac71e4d3b8396448c3a391850066082c28b8dd11a76515470983191c8e11b46db4df18396074c28b8e031be206a43538dd71ba213645a04e05820e0afc14f853504112f7e70c8e291c3644cc70e87030e9e1d1c39181411bde00bc70c8e1b028237bc0e581d3034e381c5ef82491c0a508e07b806e97bf145c5ef8ab6a26705046f7911f805e4ec2714c1411c1e49246f7455f8066081a0a0c141289e157a705c247030e02a22afc55f02825194705455f9cd644cc0a09465284651542a1946b0a2e146c714855f1cc239740fe8073049616ac1cf911f0f2e2244a4385030a0a379c37e817b003e1754a4880a0a8475194a3594231c5119963818664a84751947359455284646bc73954238b56092c0fe85431cba157c732839f08421c0c31d9158a81f15648d34e518e123942899c14128ca39ba88fc5ab0fa21f24a1186410c760cc471982c31ce52f7e5f284d917bd3a0e0bd85049cab16043e44d7183ae1d1c0e58755057e4614177838c828339546b881410e9e1d1c28b8033041651b272ace0f1ae1384e74186a71c7d383e01991de9c1b03e42224ddb83e21dcc1c89177244135c66b881409b0f068c2834d4b8396074c6a54d718396074c0468d4b8346213e28b85048283050470c8e0f1c16385c20e85190a2e146c4278e1309560fac6ed8e0d1b0e35c41da8d4a9bb7146428d911e909f146428b91eb08ca14d400891328283523ca408141109e51547438e8b0e9e3a04236943e91133a2c3538e42909f3a1c73c4141a91e52040a0479387ee49ca380c7b502b50ede22983b70f051bfe0078242881303149644141a8aa39ac72c8e731cba151431d846d02821a9c71d855f081216a473785618aaa469a204c4ab073a102441e87930f1e1e54004845c8abf146428d85650ac6143671185371ca9050673994551cba39ac2a2940f1c6611b4255863b073a376c286884f08b21174004814128f6102441e879311161e54332855f0ac2158c37f8701111151ee2d4948d1cdd503e236863b281e213e42788a70cca1c1c7254101873a503c080947a80d70114035549181b61844224548f9d0a492c732548d8aaa4692a40d1af2901522e3b794830761522628b84df09d6362aa43c51907ee127aa42c3d5093d520e93a8618a903382c7438e16a81f12aca0742c38c92041c161829ea8ff145c28d919ca8af43bc0e581d30a2e491ca2b51458c76294c8a2547d8a360fac07b8444a8f71e3c3c64e878a3251ea735ce6b0a323a1ca3dc3eb093d51e60f5876b0a3e51de90386b0a8eb04f40f5876528e7490c28f5471863a4502a37c74f0e8e145ca36c7250a054fb629893eca49f154c927546b8a2e146c04485c1083151a6324829ea8cf145c28154658a2e146c2098411001e14cc88e522f8a32145ca294127824e294e917866c947f145ca328a53147e0d445475465a8ca2a5426e8a80a8cb135c2698a86a8c719243425301818e4c02a30c51914f9517e07f863b24254a269448390a8bb49d430d545b8f321e2a944d289103d447e1e683cb001a14c488f54558a32145ca2a54598c8e47aaa2bc1a30a0951560848464a8a70e9c8d054518052477aa27c5170a3616d4208544d8eca1c4a592cb2d09ae2c92a25c6f902ee0d1a953c051254d512628784e90cba1484a23d2070d5951163bd86dc8dbf1ddc36f51aba3560a32a21c6d30b41102603a841d081150fe22684d1287d510615a81812289131e37684c6a87f131c255841d1af950f62db85e6a87714ec10d54398c62179aa1bc5b5082950d62e08416a853141428586ed28521c92052c075083e0292a19c50302da142aa18c5030a1650be0b684cea85b18dc3ae942b894e1a5c24f54298eea129a203c0750b52101aa13c56307ae00f41de5425856a452c0c088ab0f624512a11c5ab04964742a10c2d90435507e3778724a83b03ec0ed4407883e101aa0dc74b0e86506633e8724a6d31a849b454178a6614c421883cf002a105288dc0750b52107c88d8406a82b006405c5413803202d2a08c0f7016d503e080864108b95036002828ca8170fd42d0540986a22d7aa03c6cb0d05501641188baa8070a343fc87bea8031fc440853ff9176208c1c853fd8eda0e429fdc36917294fe6299853d0cfd4fde3c187aaa7eb005405a53f380220064059514b88e218ec8a54409895610229eac55b22e5387e9ea8e1ea7e320bc3ca53ef8b5e49648e253eb86120c6c5b953d587060e149ea420b8ab20b2410553d5a7aa4faa9f6c5390bd54fae1c18385042a4fa60068206a7cf14e42f153e58aba085a9f1c5510cfe14f42f14067804e0fdc03353e1a27e055a9efc2ff19854f760bd850aa7b7003400b8134a7b30e041c18385042a005c150853b042d4f5e2e080890489) (ReplayFast.packedGroup 6 0x7ac09d9500aa3705848c88a3eaa33197432f8a148f8f1c3c3e3818caa2f198c4b15319a6324e4a389c4f30cc61c4aa67c09f299d54561b19220aa271d949685511aa220c6c18789d8aa23277c18a8b5eaa1f0da45585447a88e1472a65c7610cba532a998c1eb281e197439b9330aa1b027c1b5811d09de0642a85c11f0321542628084cca8b7516c05453e1a7c21ab2a83c76b06da174c32f84ed0e2554163b58524aa07026455340d98032005c06c5501a4860ec2a7fc28f229153f60a682f2a89b4c64a264143828611f2567d4ff29fa2b3aa7fc11d023e31faa7ec121165102aea7e80ab153d53f608e811f16cd53ee02e9360a9f31d143a983250dad485e90b851ea9ef0c8c36b4a1fa326287aa7ac76509d2147aa79c31b0602333aa78d15b02b553be2788369244153b609d83092986029aa37c76928dd53ae0a38468a9d304ec96854e7851e4792a72c13b2349538e0f2928786b24a1aa70c35f2919200e3b58802a9bf49ec72e54dd8d1611fa401c1eb1005536e3b78524a9b304ec0ab4d3789b634daa6bc76f0a395356a0c87b4a9a71ffc16b480390064dda855d0ab1de953461b58afaa99f04740c854cd8d1a0c2435854cb89e61c4aa64cbd509da2ee2a63c77325a1531608781daa98744fc0ad50f9a1f23d1a840c7090e0a4202780cf111e02107c75254c186c24882a5fc567078152f63b5815b227e1ab2a5dc14d05e152e688680dea27744ec9c054198ffa0b5a0c9c6d30b4506460c881af032505763a68745283105660ae81b102b152de0db818c8a471d9429154b594ae0c546a154b3863a295aa58ceb305e552be6c085cd1b0952b63b59476a957173469154a98b9a173c6a947e38fc622921a4c1770691529e0288218a94b197c9b154a3809e12241e854a183d61a3409d876b0a4a21eca4fc7b90ffe22cc8d28157055a1ab278fc5cf013e3c7aa4ec1211309526e3b5949983d614929e6c00d279952360f8948ca92f0c0c4ed4835906a1492a4acb6f0b962d8aa49c3b508fd52460908156a91f0f5c8575221a44245dc412548d8ee64a6441254898d4e439aa40cb6717aa197c5e95477a8ee1492055c1211559029e34686b0800302ac00080a685770aec0d1547fa40e1492a3dc16b068951be30986b111662272a36c8970c252e56a36836306962e52a36cb8506ae2ea2a35c07d016951665e08b8906a22e629fbd3f70251515e331866117d551560f981a2a893158c4665441827a4b42a1fc047079d50ee31e80fd05190016094800501510ede07e83b6a84b005412054218a6a14c416c9421002e0a82258c767096104060ff8100a28b11c48a253ef873a4fba985c1eb26154b2e0f392caa4a3078492848cd84962332450c4d31141382e0398e0a8ccb151c332514b856a452aa07c76128914e5e2a39424a6cf135c9b3536b8ec64daa998c76526614d1e0f39346916b0d6c45a452386ae148a8fad39723e944be2b4912e9c6f07bc71b46df87021b7aa03c02328814e8e12493a2a60b031c98252c582ca4b1295ec371257914862878520a2f70df48bd52f184964bc2954c36525514e6e27a9488a7130d749c452af83c64aba11cc6f7047120963b98824a65f00a489051098a2e4422978c07325b716ac11952bb8966105a8f5c6a1265d471e2b4856b0eb9469634682d4a34305b4265513380c60c149b2512f8b6215242a050ef8ae20f3a748c04b03b5032e0f980cb03b53a3e15d81a69d1b193414f4e7f8a36033c0ed4e5d83d2055a728c3a30af202ea727c1e303da07a447f4e4da122106c8454e479c8e3934627811d149d3936091811f1419391e4e18ac502422bda722c5c10112140420b4e3d8c0a150271bc0c3267a4932716c5cd0ec61862714c0c50bea10ba711c0870976105a70cc07d048537ae3ba86d489631384371933525b623140d784b09bc3017449f4b2f83ea4612450c8a118c60ec251fc1e50319287e0f2818e8f2f078c978450d86060c0454943f38ed64d8a1dbc63d051508263b581eb143e4dfa0a0c50d0736072c0e985170a3615f410483f328b228fc6fd8e810282008c08a9457034a3a140c18b2f1bc239e4a358413289e38b40388e8903fa092c21080a916222c2c1db87969bc312ac20e8b10965f146428b8b0f165e13545984d8789ae29ca51fd0ef07e73984104c57d041615641048e29235e15f4105874f03ae1d1c28c81cb03a61d541f991c31be20b048c282ef068a128433c8d87034e38641128de11bd628fc0c2830515b1386628b8e371c8a0614592cb25164d37f62ac8e18841346fc71e8e470a32145c7118e5d08ca47ac7308011002e14ec29a8dfd0411391e0eb85190eaa145c7118e5d074e468423291eb05de005ca1d4e3f8ab238d271ed1bf08e239cc2ac8e299c4a38a471ac2c7040938be2ac82c7280d38a66f382251c7538962ac8e1d8052081a6c3c1cb03a6145c8778d869c371c94283455b8ab64f0a286d1bf0a19386616382088a1b146428d850c9c2703e48fe4e07858e4e6a078c045004a03c2701c2d9053a005ca104dfd84360c842504df1858e470a035c02900d5068608a81a09bdf1d1c28c87550dae12826e8c107005a04d269dc07d04812f7e6fa82cf8a3618c4427420b859e447c0d082cf0416492470d420b8b8a51bc105484f81ee11220d0c20b059e068442742cf8416)))) (q (q (ReplayFast.packedGroup 6 0x5502a84c69b2a65539618494e4a57f17ec95f547b8de651eaa5dc6ed2a11529e35094baa81715e4a53540383fe500a39fc6d328150df61be873ea5ef0df497b4c81870a3202b05c31717315826b0596091a41582e17f8319196958261838c9ca8bb5174a6d50ef886e43baaefc61f2bbd581e18b960586322a12b00d6032c023482b01c319063a292aa9cc1eb2a711236246846aac030c5c53855ff96f2083c5a755d19732574455455fd878647aa015c02b074149ee0ad927b071157ee27184ef1b65130604384c102f13d862388f60a7d7189c9f555f986322a4aa37c68d0b1251baafbc1e3250157d62c49074a9071dbca4194d68ae715cc10b5281a502571aaf9c4a7215557c61479210aacb0cb49b484a0a7d757a49f595e700265592af7c5692b5f153c2cf4ecd972e376c5d74ebb9d9a088475d4e959d4a088474a5565ab5e09ea762d0071e2208847625007844a087c80353eb8e9a1d149f5506783ca047cab24fdf9db23f7c11190668c1f15c421b860eab671624ae0550183d65402ac8d5b32b214a9694092a4abdb16342c58dbeab872e746ed8bcea5034a04ae155ebab6a2e92af4c5552a7d579e0fb8398abcb154ca9f403f807e484aaf1d07908e241ba769c63b0c7a3b4a779cead1dfa11c4779541580225052af0c4ef143f079450f55df8ad257762a4859ea0f71dbc921415d8e9a1d14392815d0cea48227f1cfe320f6088c76e55db8b1a162c6ca552799523524a938c04abab0c0c51455998ca65662ac8d5d515f12b76ac88af1172e0d6466a45bb95ba16ea9d5d3ab13bd57663a687450e5151763b7945cab1f0794ac755d7a32e4c02aeaccdb06b22e8aae9c4d91af95646ac88365069e2e1aac8caa7069a2b8264fc309193d525e9d5949713e1274eac889d2ab971dbcae555878b9e570a96ac76f03d64b522ddc5bb2b0d57461a78365171150163b694050721573e1ac8cd6ab9b043423255b5ab6a2acc1a68aeaab230c6cac855cb8b9e4b52ae4c231260151fea6d858728b91436286947f063628ba51fc16309b228faae3c7710721571634682d2ab871dc430c55c1a9ae56fe93a8616a5334a648b855bd85ae568c12e55bb8ede4b5263cc1df18f156cead98ae9069a2ac2adcc6790dad56de33c86d8ab6b0d941a78b90ab670d941a78b8e82e748440b991e4ab630d941a789dc95bb16ec0f481e3139d274e56e830113a556be3a687450e4a057433a91d2901f4cdc4078c90a8ff143466552638ed651fc1f951cd8b7210cc20850b58cba13a4931489fa39a42d444f842121715016a0286aeab5b3acc9b454c3827a530c9b1513d8ec244f2ad5c3152aa156a62e59392ab4f0f0c24c55a589a2211aac6c76d2b19568e3f58800ab430dbc680559f83d2077c491559d83e21492acdc88d0e1552e6a5c851eab33044c2345575aaea56644c4831512115666186830f123155d64b189550636240aa5fc28f2aea0d129e8c03f297d259eacc93d106360c244b3559993122464180896eab2f07bca56559580e616ac9095593838a0bc2a8fc74d0ea6547aac8c9c306062702ac7c161143d56363b08d40a6330d5466a483589e24c6215dc16b05760d121edc83507b552f60f594bc85a304ec168558b8ed61db469e54f394620c0c52b47efa9e61fba2ddc1f103ca07ac4e142458b760912a5ad4b518ad56262b883caab0b14c4ac250418552410281ed06b1f360ab481e46b38cc2546454343a387461acaac3ca5503be2be2aa0c5492a815616299860eaaf713e42728d8a8eb71d6c3a687590e8a55eaac1c5b90829560603d807903b555fe2dd8240aafb02140ed557ba3d20872abcc9cf0246286a425c84b0a3d55de14791e52aeb07341775573801a005405c5571801e0902ab7c7612adb13b428f556b8dce219425754cb8ba6532aab4c31b06ed559e00a83ceaacb13aca8055638b7608faab0c13d0d164f8618a93e0aabf17342e78c7280df00bc037555d89de230290cd243036e4862a3dc29728f5486608f9218a93f04ec346949eaa8b13acaa2555b850e2772aacc20f270151ce3b29472aaaf0ed4292884b257d54562749514a9830c3ca6054b78a7614f43074377823e07a41b484f706ee207441087b90f8a52daaaac30d12c55006a00837295472a8c54f834f16b92a8e1b0834b1545554e17782ed029208620b9c173048155463b2811d09e255123e3c4f70f8d553e1f18498a37705841aa91baa8e707ac09084e928e55536920851eaa9716c42f2554982d60a3c1a25547a40e1abaaa2c1df0a3e21ec43c87b9232252dea5b8156aa871d343a28724a66713dc9c4835d02c24ccaaa0c5690b3554fe2d885e69c7b182471e553d95660da45f4553b89d6047c1d89539a4820552a9bc36f15494f86090866127c14fae1638724874f00b409843a3874e0e8c24853aba7d64eaaa9ac199017154ce14982eea71b0c0c053524383d6047c9218eb4841304f4104936308e24e32a98c6e702ca12baa97c0ab13b2279c09189bc8d6717b424b46af8d661cc4357552d82da11a2a94c7652a511e5e04f8796a88f1dac33084e7288d54ae331812308ed54a6276851caa4f083c913552589ce13a45e04a1f943e0ec2a91c4211ec553ae24b94eb092154866cc866118e5211e96288472609547e26781cd093144ce09d91329573048408f8ab8aa3b) (ReplayFast.packedGroup 6 0x279c0fa80db2d0629fc1cc809b0b9e5b6451e930d1ba208bc268825315021f840f7925b8ede496ab6cc35304ae1f6c3ee8807113645b430b8a2b0b120c8c542568382da52ec28081a72d0606a245bc22f04624c3451e42bb83ea0e6417a831f2ca228ac542868d057609cc4f38a830ed2162435888b7112e185c9a2c5cf14d10aee9a289ff0ef207d41cc82bb147a279c118831f1456083cb288a8505ea5b644878277150616242fb96db84ba1fa43e68228adb327fc15d8a3d13ce08c4107868d05ea030c12d87e90fda1ffc43f82d7036255f42688521150155f689181aaa68b27fc3bc81f507320aec51e89e704620c7c515820f2ca22a1434682f5011a03dc48780c304b61fa43f687ff0f4e0b5c0d880e2810308f4040957c85771bbc986932505760af49a28724a67310ec52f523782d60b4c16b828502720d141a0934b0dee48da404c35b04621b9412d87e90fce1ffc404933905ad5b5ead182d2adab13bc53452c7841e030c2fb8875258e0392b69c31f294d5b4619286790db55b3e19186990db95b3625a8462915f1d8445755e3abc63e72457c20f115d59ae188831d12c55486b3595172a415b2eacc9368ad935b24aaa8a70ad930c3c18d8a10ad8f056498ac1e92629128e35084a2ac9707a4b2556c59496327417d8c4aa8ef51dc5e08351171151de1b3834d19e14eaea3b93aaa9670c64a5956c3952e0c5c6a144b187fe12c2b60c5cf0ba637029aed35d17ce174c6ec56bf8a7214cc2ce56bd8a7214cc2cd54c5a3d6502ca53549787060514a62939d8d320bba733d3130345378e1c2837f1cce4e746f14e679c3e0e141bf827b0c6a088c73340a9804606040545477870e525a945c6c7251550660f481ed122922c63b5858d060e083c0539477116206c4a0c56bb8b56176ab5ccb0d1b0a13c46bf4e8580664482732ce851cc95ade0fe80730f0544962fa948283f700dc892403f83f600fa743c6c7094d3a167438e84a89b1d94a2656b581fe11c431d845cad6707d40d35177ac8a45dcae34dd1a64a05ac8eb8dd1034d5ac634b849090bf1cc4397844f08fa12bc433885ead5f0c948c2569d870a182c3ae528383ca4a0a0bac1752d395a060129680ad5b0b041a256ab960a298408e8c60ad5315442f156a786462cbab52c5890c295a860bb929508ce5a82b51c1772d431be41a245578d2e126c8c343a98aae0ea2b4fc54b0cfd5a2e1d285512d155a760b8801aad37586c3ae5699804e44a2b4bc1d509314cce08f9332a52b05dc94a56958de21bd42a05127801e449ab49c5cb1cd95a4624084b3257614f4231568f84c6502ab46c02f016138562398e14ad1716d42a0512b857e44aab44c5150a2201dc2d783be99f3144c2878cf917ae0d6c6e44c8d8a72179a201c403191a13eab43c77b0d2e1b52b42c01702615a0e03f802d0169101628a8511080913ee288850f09f5116628885130c761162b40c07f003513ee38184fa8807145428885a908054f1e28a8513278d101603a8404991b209c435447fa9b6323423f56178e0a151c2ea48bb818e585a034c029008a01a23e7c20f014e08a43e788baacff19c433b8e3cacef0e0c34c875ca8e3079c02e9470a86b0224a1a459580a259da2c8c5950b221502b3ec6970dad504e0089412acf7408481583d71d91037e0dd80deaa07026ca815679941e01744ab56778af20f3ab3ac06300c2240ab39c69d092d59c6326829aacdf01744e2566d80ba28e2a8bc65d2a2d192e327864b0eb959ae6c28c690cbe360ab34c56f0435599e0ef81e11219263652e805d1319191632286430eb959960f08371012e063ab31c5590d0959860f6965f86ce440a993c1e1264d5976095812d01a949be063926e9c871d1c0e591849c83390c72081daacb717ec1078874a5331dcc94c56598a92166ab2bc7712531595634a86930a81594e1c881bb103a1ee499d54c7862e531ab28c77d064a2cba916c77b245a1a4c33886d6a53b07b494e564f8d161ac241bc599288902960528837080d59360f6805d253b4a74072428985120b52a63c05d298d592e09e868b0eda0e4440e87b910c222cc72e937f08e21ab2a6ec13d29b9590693e917ca677079c99d54eb8b2659021e3c6ed0dd21d2c24d8deb0cee53ac1e380baac931de419295b8ac8f00cc10156458ede4e0a9ffc76b061e4ffc1f95643881e10e2b20c597017558fe3ba87228d531da49c1887b10fa22cc44b86a92c7b1cec30d563b863645c2b1cc4e71bb558de3388deaac6b1a5c24b5633879656242bac5750eb91f9606387e4ac63471c2cd562fa1ae48747dd562da3aa09ba975d2eb05e5012e02583cc8fcb17dc30c87e504c158ae1189618ac2f17ec981961704c158a63238462ac4f589c624836718c9589e1af836d1a2558962fa92a4871717d41c553e78a624f9ab11c1cf034d50265ae940916dd00d601a9124ac4316f420848af8b1a22bab0fc6af117221fca4d547f8ed251faa58c14d23d6450ca0594b0ac3b1db494cc1f12531586e2ca85910175586698093032c2f21343f648c7828239aa1c5c771118e0e2ab0ac5490a7216cc35e859cac2703fc07e9050ac2350cca2a850aac1f10cc89a560d8ede1d946a255e58b16185a8a5c54722954e5e01193969193134c464559f8c425792ac6c76b2b19562e0f3959eaa831da4ac555338c3e)) (q (ReplayFast.packedGroup 6 0x413c2109055268a4f5c10c8217256a00e400b8ed12556115c80685c11c464cd222bd1bf083e413c99c904d107e509c3c4801f07ae158c1cd8543084241540fe80730b561e1c44286391aaa0e94234905126d2115422b8d5e874b18e41d284b3081a41442a0863b0ab2416a6aac413096641449b484551aa94aae20f91bf209e10ac45d913525554f5e8df825904c64aae978900c907f46fc82b92ab107e3f6a9ddc25925e14d162de84b9082d4ce62188594a66b0d149eb52aba37e415c31a91bf20ae49cc95553118c9611a2955ced1043e40fc0c99052a46f020c21a8412a31b12e4b10514d8976065c282483f8ade153c41f50a78c6a168a80fc00d001e4a5c1e74e8f8c6a112a721c4b308d137462758dda831f05841ae818e95a356b48a44a858eea1894b4d46858a6614f43424a7f86024c422a6c54d277529f68df8de291ab152431485e2914b193415048598a6a178a3fdc2690431039e3f78a9681c303840d980e685a71da440e881f1166225cb1e86b0857b07341a241af88f2216443c416f85a62a0c15e87fb02de243c4f381af1396025c54081e125da20063d2887d07611fee3fd8a8085a70b4c4f347fb835e5b544e542d382de45340b7890f035e272c1698a87257a2a02169ca8102de243c0d789cb012e0b4c54281e114d2173c27791b115a2202ca45868f10f229d42be85ef06d6210c06b8a15084e5924b6883fd28561f6e1f1843885a70b4c53446b3818a4632169c16f121e0b4c54189e7035e272c54085cf09de162440542d382de243c0d789cb13ce025c0f08a812a0a21f43d292ed057b09cc4ff42bb843e088c35841bd8dde46e20b7c9e704e205bc54281bd045e06bc4e589ff046228f413b944b150629fc3b485f70d660af454382bb06e2173499a88c30b1251b215ec277150617dc0b78a850ed206f411781f70ef257c43779211073228ac14282bd05ea083c34687250b120b4c2e2946d10011ace0de89ff046228f435986ef0ef24ab492987248d6706bc4e58a1506d609dc541816f150a2a1c34086b30b9a429c9f391fb0fb509769f391fa82df07dc3be96af04e2097454389e7037a08bc0fb89ff046228f48ec9211073205bc191829d0c2b14d4102425d84ba279a1bec7632b51097612e87fb0c2a0df23fdc5cd0ec628540d789cb06de0aec0de822f27264cd451e944b14fd1f8e3be86ab83ee461230ac5f71186225c71641bd93ce09c44ff8277150617dc3558a870ec60aec0de81f7035e272c1b885cd0fc646143be8a81150a07942c48615114621fc29047e386462a142c482b68d5709c40de81f70d560c8c1cc46ab950a09dc54189e7037a27fc2fb87690b1206bc4e581f707320c7c50a836b268a0ade12887e30c2906f60de825d84ee2a0a0dec8a5150e279c3bc8a2b03ee06bc4e5837f037a5abc50a836b05f21aac12e86890e761a4453e82b706fa083cb6d42b78a3223542be858b14be126c1e3875d0daa58dcb3f86570cee29d415b91d30ff6575c4ff46ab8ef207dcb578a1506fe0a141438a3d0dde4794908839903a60214138957f26861d7435c872484bb229454381bd14561de40fb96af142a0be412e837d84e227fa12ec5f7041e5b5c12e41bd950a2294543876914561a343bc827113fe17dc1078589060e56f412e81bd0fd2465c1be88b311321b8435586150cae171439248a5914a279a15dc1af0576272a452c277150617340d789cb06e228ac13889ff041e17dc12e87e70fba0942404c77d2d5d0aee27c8a68835f06bc6e88a82849f085c10a8539284906be15d8a852ca228541278a870c2229a40d785cb04e2279c2f4890f06da026c8e08f58900b0db493c472f8efa2cba15dc24f150e279c15d8a3d06b61cbc138890f04e62a0c540927909da29a215dc72f13ce093c54382bb10122cbc3bf8a830b9a1d04aa48a2b21e60a149a481f51c8609949a583070b1204e430b91a5100a2292404c8091ba309cc397480bab7e4932404c2bb13ce2a0c2c4824f150e173418f8a2b05ea1d8430b889d1166029a15dc9e7049e2a1c50a836d2a321a9434082bb062641aa15dc9e7049e2a1c50a836d2a321a9434081f50406470410282bb001e3d6c299855502d6090c3f5d0a70496407a3edc58921491cbe53481af835e279a12dc77d2d4d06be1278a870ba607d40d7918515021df43bf84ed150a56cc54141af849e2a1c2e989ff03ea0bd40d78a15063e59445158a85041e1a343b0872f147a05ac3ed880910021fac12d822f28960d042818e8e90134e04a3092368fb71a3410781bb01860b5c487880104ee225c54185f72d491cbe1ad86e5046220240dc81bb066e202c16b41af849e2a1c2e989ff06da374451e86e504621cbc1288a830fc21f6c13b87a7100e243c19b80c3013606bc0714dd1854607d40b582ba916f18c42f442bba24647040d1424f83ea0e6415d8a15049e243c138827713ce27fc54188b70bee29a42e7872f147a37442688a810ede522c30c81b325562262397c5f706a609443ed87dd232e201c44d825f04ba06e4107833714561cbc19186150b122a12127c2bb142a07d41cc80db2d0629fcb6c827313ce27fc53480c301364ce445b87e10fda093c12f825b26020d4c2f7820f14ea28f4515851b264a0b7436f533981861e9c42680e1260a018499c8a74adb32a0c53482bb142a) (q (ReplayFast.packedGroup 6 0x142ab81c4a723d55c0613b832ca5131dc494445e38a92178ab7fcee507ae424ab7ec76f25911a4609e8121271d050e3488142adf702f421c56f98ede49a2b7bc77d23095bd6b3e849f0db556e63ba95b8ade707148c25269818a49a2b78c20d04c15bbe34c82f086071a3418186acaddb1d2c39356eba19e3d9c20e90b6a177436485d841f1ed55ba63b5851c9c9b393484a56e783d2571a638c1ef08ba026c6384143889e050a51fc11d147d565e2c683072b2d4ffe0f893feadcb490429054cf86d6533a412c363061e2092ab7c1eb2add555e2fd9556adc71dfc59756e1851e0b2a90fc35d243d116e42b845aadbf0d041a181c30e824612acdd59b10f1556617c9558a4b7496c45156dd8886112c067c0cf08714b1e3b3929ca42f0174963416382c6485ab6dc0991c6d06360f1816303195b660e9875cadaf18c414151138d320bb2146c333051a444c8e256d582d60d02b67c00b10820efab57d0cb2166107c7b142bd851e0bb4175874b05795a9e3a587410db156de3ba95b6ad4b142c44f569b8d32564eac99184ac83326c866563da35e06aab1bc74b0e49584e04d80e0908f135442340e383de038aaebc0c32b5b07bc99ed33d0a3d56ae2fa85cf291556a624f942b093149ae3b4926aaaff1e9443e851ea4d703142fa858924d55596170821aaa3307bca4553938b9a4e4aa82c1c32309540e0fa8398a683025c9a054fd8ed21624a3854f18bea56ea291d3370a4617e23e3c1230cc61f1aa44c1cd038a069aa36c1c704dd42b61eb90ac8e5b035c3964fa7851e4e72255cfa51f5612ac7d3546182ce04ac0d3544d8c9e118aa12c5cb291550760f5913d26f65392a06c4f716254f5e19094fe897f1d7425f9310a6b71c7c38c875ca66b19ec36d52b5886250da955c509113d22c634688b0a50705842778359013e4a0a90bc1e509b2485a1edc58d07b548de27881e524cd453624f86dca28f16c42d9875ca1ef04ec1849364a1e30dbcad5504d8cc613a4a26503f959e27440918a1c8cab1d0432a4d5f8226450a527ca4f1abe0c0417d8c569fb71d4c3a286dc8ce319c433b85409c8752248724e338efa5b3a6afca1d05ee295a6aac6970d420caa61bc779283d293e61b8a31061a3292466c241047a16fc1a2488f8052019242fc14d07a520fe0b78a4e905b0ccca0682348faf1c84b544787827a53c4a6e44ad889e217c256863998c614722e4c5b71c31163ea6d887b10664d6a254c58b091b1dbcb20445d83de5412229c45300c2018c4804453927601744f043a58d4253f2035c4b32b31011616382c1229100268df806b25560e94022806b237e378c719842120aa107c8278055001241442599237021a11441fd843108261044043853d091a076a228c10d0966573472184850a7a1e1a004c01f237e0e9482b842120aa107c827844d073e002482d8451209a00f42298fdb235e3e4cb09845d201a07f4039878b00161f4c418863888bb170404482631c464d1499a4453a37e0e948784451a37e20fc0354009a37e01ac447863b237e0e9482b842120aa107c8278453001211c47c9914d08a240340449345266a098c1118fda88a300f42b1839f003e150c0fe80730b5622143ca87890f2211441bd4453807a158c1cf801f0a86107c8df904f095250d480681fd00e616ac44287950f121e44229837a801346fc1d290570ac618ec1cf8543083e413c0049427085644d480688cd08ab088c45d40098c760e7c2268543105a20bc445878f08ba0024b0987951f26172487b9123207d0e9603591bf1abd014e2a791a6808b10848df9055038601ac6f18e33083e413c07d8d55002a4d140298fdb008a0144768904d0b1e0e6c224905307ea415c2a1856308aa1f5c9eb9335050240340fa839703fa16ac8f48795074a1412029d1bf00d6223c1068d55237e071c0e2806b0766451c02952aba28e3b426aad1bf1aaa3b44035914787ee414a6aad1bf00d635546af90f18446415a6aad1bf083e413c07d8d55089210c4826803d085601ac1ea8fdb21e2085410d93d70aba1f5c41783bca1e346fc07d8d5508923f6c87881c504320a042bb839305dd43c68df841f209e10c4826842b00d64f5c3eb882f284e415c6afc3f520a5355603591bf0b1e223e826883f87c6414a2c7d1bf0c6a415c11191bf0842415431a90570a86107c827806b087644d480685630b5601541d983fb049618441ea883f111e22442c785d5044a1a9437e903f0a060e4c2599564907f1f443c28639a556509a035d1bf00d6414a22bd503127501ae8df841f209e20fc31c806b002a003c22b91471da118e62b285631fb64ce48264457893e46fc2109055107e150c20f904f00d6022480681fd0b56006400a847b1aaa41341cd837b10621e2411187d9110a3f6c31c93d71c86115a6aad1bf083e413c0358083010e378c719843109125074222406b907e46fc0358fdb24e6088c7684457a6d20852035d1bf083e413c99c904d041a108482a9345107e378c719806b0a7247a471184150c6e10d422580fb01f2076c8788ed108aa1f5c9eb8215044a0b7c81f406b907e46fc20f904f2672413410684570fae11540358ed08f0f388c0ed4455905e158c1cd8543084246fc82a841f209e007c01e942706f610ac45d91350826403425981fd00e6233482884550f21115e106841f237e) (ReplayFast.packedGroup 6 0x7642508de90a3212847458e170a2e0b2ca298e8108e2581441f41d983ae072c0298d7083af05043aa80530e8e1b5c36c85192e95072e0a080530e8e14643aa81cb093e128436b83f11c75072e02981d903ae072c0e98e40834b082c28c8517142a28642278a1682830504735884f237e39820a0c0530282088c1108dde80a7014c0d28d4b23de386c7358df1118e088c6f34d4b9ce606960299249034a352c7324e73805e37f43a787470e4a0694a338e649c3745d47398137058e014c0d28e650e9e1d1c0e581d30a2e068c70d939b8a9e18acb5f85e6a41f0fd42d151ef8396074c0d181a51cca1d3c3a385171c3539ce09b82c70a9e014c0d28e650e9e1d1c0e581d30a2e45cc0d18e73006e477c70d4e738da63982725c53b0d05082e10582a324a60a8c8e18e7284173a2410582b50546470c725519d8032090a744c2a3026d39f600682189cf348ac10d4e6f86220c2c5244de983b2075c0e581d31bd139662b7859e80a7014c0d04de99c8237a40a88e169bf70c649ef4df7801a5a12427c6c707ea483a0d2c1a5109d0b3eb648d2114960c5462541a589a2072c0e981a5059e37dc0d341a5909e13440e581d3026e47040d081a4859f0b3c28b8d8d9afa36346c54df789a21d3c3a387290e4e493c33c91ef1cc136366c984dd1afd35f66be84e909a636326fac13d271d361e6c38a6a89cb2c446c98d8b09ca2c4a588cbdf1632135c5884d7d9b0a135c6be4bdf89b213c46c6484f859e145c9cd884f09d6574a427cb1109a62c321d6c53d0a6a179a167cdf5075a10744278bdf109e37d41d6841d059e154c9e142cf859e37ea427c84f1beb513c6fa43ad9cb20eb428d844307d639e2427c3ad0a36213c6fb4e018aa6179a1d6c5170a360eb42088e6f0c6237dc73e8e0128fa39e2737c6310836146c28b83ad082239bc6fb947d1d110eb631883ac8eb300349fa43ad8eb21d3c6fa85c31bee0eb47378e01883639621d6c0310a660eb4220946a9bef37dc700841d1cf937de210841b1bed37d628b851b233a519473784211be94e6e28b939b164e2c4c26d8b32a737145c9cd95fb1afd5dae23486470dd21c9a304c4ed1bb518163a987450c12181433986d8a5a71d9496947118ec60dc42e68710aed34b1443288772a515bce18f885d297e0bbc3a096f2aecf1df4b79939caecb0c94af3518f801e463abb1c025243519ce33d86730a815d86a0591eaaebf18f42a387050b5619b445387d10fe220b2baec1770df2512c1a2974f22ca4a5299fc097267d5d6e2769214aeb314043915757812e563abaac76f0c355b6e27796daaccb4644b324eb98cba047c75c4e91809e3a422cbc5970b2615028e5c09923955d4e0bb86f92716119c1a2575189da46c2ba7c0890b820902b9dd549051e193cb9d574da79e105c2de8728ae970fd424f57498bea173c95257478636587292ec1f50ef205b4884850124b94fc61b29214a16b07bc85a47c78dca1f1a930c1ef24c10ef69f883bcae8b1bb4392569595a21654a5354df8ea61d1436b542582420c3409e94df07114dbe27694248aeb15c42ba46718d16134c227936f0a41004e0098670ad03004cb40567f80265a520bac01302e9399e0098e66a333004c8cc531380264c4aa75c01329d50f1e00983c6ac37004cb0d522d802648b2b2ac0132ca95976009965ca583004c9605379802659fa2c8c0130b210576009815c9c7b004c71e512f802644ba904c01326f1474e00991d2a217004c9044237802608da367c0130d9d232e00988ca835b004c0d640bb802602ea327c013221517b600985ec8037004c00d454180261502235c64f096a11aaba1c41f1fed5d062c482d2ae7f198c274870ea80703f431e9402a4f707a493d56d98b321a5c24d9444ab2f0744b6c483583ca20d29c9c35b27254a2618c9288a2ef1a34acb44a983d612a2144c1f122ed04fe09f8288ae7b07acb9e4fa786423e9aacec7732b395b3632796cca83307c4a0c560d8ee6583206ac01301a908260f58208906b1d9441a553b83be54eaa4fc2fd293d274e1c389d2a4331dac90c573d89ce0ec2aa8c36f2aa14fbe0fe93eea6e31dac9b855fb89ea57ea89ec1df22794e363b6938ca9430c54a50573b8e960bcab9cd0592e6f002479d5735835606a487d889f248e1caab99c1e523614bce37691b8a36f17dc3b792f3236d5cc60f7972f8ede4b9cb2247c782c21f1a987c1f5261d5cb63b28524ae57162430d526983de017493456f983ce0174b7c5729874a1282b30c7672cc15c9e062929cae4b07b4ae355f78bea57dab91c1d504dd593618b964cae4317d40f892a4ae3f0474b8ec05d02b15c6e2779214ae33017476c470d8ec61734386571783ce01740a957158c6a16729c9c76327255c4e303826eae231db494e52898b124a22a82c31f165d2a160098a84a927077c9c484f1101a21fc974485d8e961d0ca828344885f0ed4422885d085e1ceca49570f823e048456440a78ed6029ab86c481254d34ee1a283410b7e34ea944c1f10bea4a22b85c26304f55c2635b86c30eb95c1e3a987450da9588e34a857a9e07071cb114ed798c2376c6244ed38ee64a7237bc0130de61bdc2c846419da63b5c3208f02807f159c01f44df89be13dc2758dceae0b07940f181e1130d52e60f284ef013252e2388c4f10e21132626784c90dda))))) (q (q (q (ReplayFast.packedGroup 6 0x344a080d08d1ea2072ca2780230201027644f90bb2c221bf439286ed0a0a05ec04e97dd9f4a5f6e81697d9848e3da27d2c24d0ba30924798409da11a3d4484a809d0ba2107c8a28fa4afaf5f44a3b872b09a25ecc779922704465f5686a97d3849a092479a57d19ea23fcc1259018879b0f2c1e697cf8a624fa27f9cff31dda088c8515017a1f25ec2808d011049a091c80b5011a0d2092c80857c9af0e59ec125948eae031414ba2850aac3b587413b80f708825c0425397c8af9b081410197cb8a66003c20a53ad88224eb420957c9871a5f1e80a907d04963d22be2d787291e0934ab2561d887e44d48df827701f203dc220838d2e0243e4b0e8f471dc2093476c57c38e961d72b0ed7b100c629c4536961d14955f061c1814d0d42074c19f81d6af7f35346a98b0109e2353490a8d0895df0d341b38aeea8ef51dc66b835b1a455eee1b2837106b23382ab3c23f047a14e4ab34cd5af76344c1ad8cd4af7b1ddc39257bb86ce0d3467357b986be0dac1b68afeaf6f177c2f080bb2f215ed634b814eaf6735fc6ed8d16af63342494c8d4caf5f079c49553bd82764ef49bb57adae960bcabd5c08504855ea62a4979caf4f15242f357a58ed21ac255cc76b0ec237524dfcab9137e048c4fa57a3ac8205babd0c4ef13a15dfe3a987450db1357e6af914883b70e040eb81db2efd5e7eb2a86d4af3b32042f25199815a4662bcdca91023a2cda1a4c6f906915a7600a969caf33121c2525797a2924a9abcac64b23c140fe567903f1505385e3be8e16af27013410a4def9bde227abc8d74b03ad5e3e19086730dad5e3634c83212b715e2e3ba874ea92f080c102800d292d5e2628b821aaf0f3d747b383d71d3d5e1617081d6af070b7c0e95781807a158c9094d2b9a56345c26a8d2caeff1bcc2a0577d8a7a090abbdc4a7216b59f424f504d83d6413239bc1ef216a1cdca075677805e51aa651cca32cee34fabbcc5350bd55dde21d8536aeeb07ac484576989da5da2bb9c01329bd5dc6325976f821a47829aac5d326a9370e6dd8dc309e22caabb6cb4109d22ce2bb1cfbb1d5a0f5c7d8574b8d3e1a6c2a05709848614f415056ff8b7a075a88ad1150db554e6a9c94988d8b14cc70c46b98d721b140eb50d188e64342b79c5b70a815a7600c814ead0b1afc36881d6acb359640ec85b328f904067f4908b1f464244821803b00ea11bc080567786122952b38d3eb2a95123e027848eac67529c252563195f60d6466e5615a0c64264353909cac0b10c48cd4a5394a604a2a47d0d5291e3beaafdc5eb0dd21502ae9c77b0ce65736b2a86d6ab03027c04d8924aacb5bfc844497192e20d6c4c555458af602eaa9acc81143217aaa7bd42d0e9656e2058c07b016153ce3518c80a953054477654978a62086aa43c5772ac947be8f78f56a8fb4c442f24e6b9dda39ac8515467841a387c32682e719021502a32c07b2a69514e24284aa9f571a840a6884f241112ae264850483973eac25581cb1b15513e7748ef32d7150b633c93f58eea1c929efc21b2626193c0e953c38e961d0436b521ba786486c57853c386ce0d94584535b833e06640e953598dbe459c281534ba6960d9c1b28b2ca69734cc1b88af6a623595410552ef8e36191292bc439089148be3228540a4370dc468951f589120f328f7c6a71eb547a642780b4a38f01fc05a516ba88a1b6c2a89654a28f03cc07481d28fdf1fbc8a38903024623fa8a3c11f0242247a3f7c90f12ba04744944419acfe10623d8c5ed09311e6e04381d2800b008c3d8879b0009039e3f794f301cd32f66938301197944fe2d388849f6b1a347da513b8c9a0a7289cc4c5083316f420c44c38986565a89bc33f04851bde1c086f703ad123e24792ee8197032cab94fb5841e0c1c89d4e91869a4a6a2c7c1eb00c6163a1edc76b03de01841ed4e8d82420c343b983612a893a2e14796f29d0303541374e7384c65d3a735c22520d139961f1970c809b013402481d2876f0ab41db4e61803204d2720c19503a538ee7dc8fb508da3efa70dc76b299a44fc87b4e178d3253da706c589063a1aba6f8c1f5247535ae6b58bb11756172c5da4d6ba952353c2e98d6a9bdf105420985bd099537a634b849b0db9125e1f383f7092d014e0298e909bcf014c90d4ddf80a65d8a2bac0530ae92a160298a849ae3014cb844d4b80a659c2640c053228d12fe02984be9623014c9884a1980a64d6a50bc053226d02060298080914b014c452445180a61142505c0532d3923260299496918f014cae6488980a63a32440c0532c61213e02995808c97014c325464580a619123aec0532c651d5602996148e9f014cb3b40cb80a6032a3a3c053238d1b7e02986de8d9f014ca16464d80a6193235ec05326950436029810c8a37014c640451980a6220228bc05323d1113e02991f487e3014c35e420b80a61b3a0edc05322d507660299138825f014c097410580a604120ebc0530eb9074e02981da83974d6458841a5841e22ea029c1a500a6146c1f78e0c834b3984a438052834314ec29a859e8283031493040538396014c92b81a080a714640eb974b00a6072c0a0820b0e9e1d1c28c81d30eaa145c36c89631bd2285450c8a1b142e06944648e81141648bc1a241d783960504029820b0e8e1d5473586d71bde22244b141cb8282014c28c81cb03ae) (ReplayFast.packedGroup 6 0x2eaaaabc1eb2aae52645cf88772fee6012c04d29913d95fde106820f294e2dca5bdcb7b02ad5fbe4f984ed13c5568e10795a326ed4c6ebf794f6909309dc13a82f510920cb4197843f08825fdc98d5735a5325cd298dc27704ea027498d8ba713be2d1c5cd8b9717462e7c3b581eb2aad4c6e94c931a919f077c467580393e60d444ee550faa1e2f92bfbc4a705725492b9ac9ed30062f92ad8c12b025a006a98dc275013a2f8c5a989ed17ae4c6c3b681e90d160e4440e88191166465c15d926f087e2f12ad2d5b113794c6e5f189ed17ae1db40f4813d2635212617a97e704ee09d404e877b0882212421f863101ee189c07d8bbb175e2e8c5a989ed178a5fdc0f48063018e600c2178be517ae1a5c0eb86df0a321bb4ac88b8f17b65694b9a580386d21d9c1a88ab12d8e600c5c7580793e60da44de5803822a48ea424c44105ea09dc04e929917322e5c4ef97e3173a600c920973c87b34afc424883307b110be09e842eb00b465c937580385ea44cc0ac8b7302420c845af57ff83e21dcc4f489d72ffe2782c00cbb506d22a9abffd55713c910be0ad842f0f695ff61b18361156d5fde1c18e1f041e2df2bf3c63501f21104bf391bf04ee09d404e843f0c6203dc83097f72ff72e5c18b89e0afef5594bfb97f49d7b3af47758ff1843e3fc275ec22504423af2bfcc47121195f9e17a827704ea027421f84410c6203e407b86352fce5fd4bfb91bf2ac95fdea058ff3237e407c36e57f597764a6c5cc57f382422e72bf8d7f1174e0c5c4f857f186320c744ef55a3ab4649babf7d22d0d2a56e2bf6c5fd0bfe19cca6f57eb841a085c28bce1f0a2d5fa65b4929916bd5f9e5cb948d175d5f961d2940b26d105de5dd8b5316fa2f140bb8bdaafc7018c4ef57618972140aa92d761074950960f49424a9935494a644feb9fd6292418c8a62afc33b941118fe8afb73f841118eda95a75ee4562836715a55f5e1ac8ac4afa30d341b28ae2af87119cb205063867a043c1504ac3869a0d94561467f8aa219fa80ad0631e92091c80a57c188d24da2bdfc4f116055de6500820f145d592e0828130ac67083c93756278636592ab0ec53d2ef10276318809c9f4b3e946025571acd655c4185831314b155c6ab88962abf31a742bd5571863a0c6450655678702074aaa9c0130e492cd62698b34a82f1d0c179c2f105e60ae41974c95801a005464a8206a69714c429c9571040d3f461118fd0a557092c80e51f5ae0612928a6c64f065939f610282030a6239f2797cf2f04923d1280bc5310a7619fa7f5c31d062e34427d2c20f195133562df823e95df5eec5778adf06b62bfa1e7c03d00763faa1e6cec704963a7219fcc6d1bb6312a01fc39b007d072eafc8a54813b03dc0e582750c6a505c04e869907061dec220843f01f209dc313874f237e040410282030a6214cc2ac800d001e004436a86d7079e086420a82f52f925ec43ab96270dde22241d2849e82030c849e180450201072e31a809d282e1dec220827501da189c07d92012f82040634c83212299027607b827702020814101843f0882003c2998415013a46fc193833e82ef0ffc0d24101813a18d407c91bf282e1dec220843f02020bd4192912305720b1c0bb86bf2f620f3431380fb0396512c1a1923b2422588495541cb9f4a33540e585d321293e96a16872b0dda1d44b10849f0a0a51549af81cd162212642ca8e358eae3a5cbed47579fe61b76a278f50879b46fca0b877b087e44d444f82750c4e03ec9d7923b22ce1b7c284417782020b1c15c9123282e0c9404e8635237e1dec220843f0daa1d2c13a80fb285a05dc1a18cd5211d05de8df9135275e48ec1a2921b2f7e05dc9554101813a18d48df94170ef6110421f82770c4e040485a91af276219e4b08800f2c7a486cbdf889f082a378c2de8d70867f289480b4101a37e1b6c8d786792c222894b1e921b20c1027631a80f9237e505c3bd8441087e09d407682770c4e03ec36e833f2f920f3434b809d040a0c9c2ac86d6813b18d407c91bf087e1104a0b877b04ea03b413b862701f61b7419f97c9079a12042448697203e1654151875705ea448c15c82c7013a5f5ca2586df0d7a4d640808fa526963ff4779875d844658ba3abd1bf0dae56e48d796112c7a227cbe88fa50eae40447a34757a2c6401c74989c6867f46fc19f97c48dbb03e48df94170ef6110421f875d2f920f343ab86970ab238d436e475d84ea03e48df94170ef6110421f92010eba0b1c8478757291e0934bc3475da37e1b7434b83cd21551d5e3bd86d50eae554a19fd567070247d419f875d1ae25a14b3e51f580a647d40e955538ef61b54b4397c2a82f110421f80f704ea03e431a82770c4e18dc8df961d282e081410192010a6214cc006800f079e086420a97c92fc20cbcb19541781f603b407c80f7282e5f8caa984a72fc95f7e350814d2fbd5f968df97e1275a512cbf28add2136406c1258f52afcb466ca2a57e1ad5e5f82aa9d123235e00cc15f9149040e14c4aa9874b28360d0c66a8e6b094a58546a885d31ad95f8e8df91352f825f8425296aeafc35804bd85417a37e505c0a686a12f825f242ca97df85e20ae41d257c1af824ebaa0bd1bf079a5f1280fd417203e081a790cf791d4e088c7964e97849a0924be98e9704463c82a27c41f2115072e6738d691d22)) (q (ReplayFast.packedGroup 6 0x5ecc463964084f309e404e827ab12f4a645d24d0f9a221624687589599b60d5c6a04025804a03c47404027804e06740cb8de6ac6b126c8f5547d893658d22c9c5490b2651f2c49c1230242271a12ac09f04a95d7e0e6975eb12305d4267588f804a463c05a57b3ad725ecac31d86312c56056b6584a0ac630c741828b808217042cc0a55b5ab6a58c4af550c5b06217a285fc09d30a217a2804c10502693e1e7c390089c7742fc71d84732189623634c86d48df71bec3a3588b9c7a10e2c31c31d30c562265d985891761621e78d8fbd083e3ecac1bc55119021c542f257ffaffe60dac42c5b90821130e261810cb1072d7c18b89d8b10331b46378a1109522fb2c1bca11062e312a936d26d26d9559e087810b2ace0a6aaedd5db306d61fe2dc8416b0fb0c4418589deb0f70c4418582f9144561e63ba86d6b06b60d47dd587794be317c08e8b02afff0c441858a4aadff1de4bff45b98b725bfa364c6c90ef21c543a35875823a0562c39cc7d1bb6313a2dec5b90b7a5a12c38c4b308c955360ac81eb2a99608673798211891555618d9554b0df5e2c193586d8e9e5e22c35cbab17762ef44f184a9169561a61b8836518b5619e33b820ab0cb0c2c188883eb0c70c1c504586187061a64640585fa1fa3d1aba1d7431e4d61762778b08b0b716342c58d42b0b31ce496e58578eea5732adbd6552b6d6156c2397a6b00360045cb543f88624a5ca1f579187065e42c29d6a328695e7e3ba979eb0a34fac50c584fa3c259023aac7552f4d613618e83051985582eb0589e2b0970c5c4f756c3894245240359368a96752ccb61584995260c1466558478a7214cc2cf444188822dcc18289deb08b13ac2748b08b0871d2c3a086d4b08312a45bf57b9977e278c5cc97471775386ebdc8e1aa97b1a3409d94bc9c372efc4f18bbb1c362dda002c181000960fe935893cb07b1cb4224583b8392068a96ac5f725a960e6adc93e6b06f35442c48d4eb06b435c23990cea9df2c5468f8d8f29de365ac19cb150b122c5ac18c5510e3632042f34c8d8a62323242cc53d10b147c600891f0b01f16244d057b9977a16245df575f838a068a37bc77b0ded54ae27b952aae7f0aacbaf47c786ae1f1ab38c7652e7d52460f59490a92b557ca4a453f857e14fa561c4ef301d2a8e5618aa2aa6f5ee4a9b4ac386be2b0a702c09d2ce12f7e2778bde86071db418143c7a9d60f1a379c0331c090a5e379829695731da455c57678ed63ad2831c3232ecd194632890628a2f083428b56cf873a5b3a256c4d309591f3e18387cea6fb1da49be42098ed608229b6c76926d952c635094b08eab16c43aa582f97764a645cc582d865a463c01491fd229a0bcac15c4f3167560a69a8980f164d609e18e8988b027431c86684731f6d37ee6fd8ca1060e34c28b1d1633025608ec118a5506223152c12c30b0622296ac11c30b062e286ac10c317141d607e6a08d1d09e634b2ac6cd2309e22bca6a3d58d0eca351ac0ec64f05dd606e6bf8a69161a55446c243b5876a2b141898afc8a7f00cc29f50c588de4312c0cc539302f005410c4ca386320c5c53d41cb83960c5c18e8d3e8a1b14346514cab995629841808d0cb02b043c0e94297852e0d0ac09ca4b05fe289a515c31705fe28aac08c6492cc552363bd86d6a3c736448f1948d1a41603e27a84f91b79603655f80c71639602e395875bae8a1412122c245002a1d6ac03c4bd0a1160162748d22b00707ac525526589da4992869d74502f13f76b0d97bc9f0f3e1c1568fdca17f434c85f8e3aa6a34d44c01410d821a2c42c01d6b909d213ac58c57fd89da13bc57f52658eca4994a94559b8eca566c28f4d3389da139c69957fb89da139c6cf5511aa2227c4aaa8ba6afef27b45f1831b17455f9e98e90feaf9f52ec5ed427596de09d45af5409972a5022b9ad80313bd54debfe9537175120d61ae8834ab4b2a9c5da8baf29de2e5aa87d50f174544ae019912aaaaf085cbe78214a7f72ebc94c8b968827021c209531d815a02bc00d5199a9922f3a457cbe313da2df45f28baf115e2d4a425cb590eca212a6eec14b23312d1e5be820f16a5212e5a98b4513ae2d2403194e8909304ec98e4441862e0bfc4ed443f85ea4a62217c76b0cc2551c75a43d986ba2e121dac30b0632258a13bc34f27f509d61b48a9e813b18d404e41778dde5ef204ec09d04ee09d4424843f088218c407b863702ee277c5a38b9717362e645d180632aae0f643b58765076a2e9c5d48b9f263659f4bfb8b5f075222ec18883fd21f105de31b862701f2110421f88492fce027413b827510965cd4bfd842f2b4a0c5c0318ddd1dbe1634b4a869702ee5ffe37681d6ab4b27b4ad289e3137a1b7c27786972fe2376abfdd7fb175e2a9c5d584ef1d995cd6a879807175b0c5c94c484b8c6e189c07c8631088210fc424809d04ee09d4b9a9181175a10bc425831700c63b7c2c681772d2b4a645f14177a6361a5c36f9695253205da425c9d713da278c4f289eb0ee607c498284d5109510bebff831703d2018c94c8b53178a2f5c063842e975b5fec5d78bab175a135476657358c6e03ec31380f7088210fcbf3827704ea0274c02980d30165fc4b9a9808b0171a5cc07980b30055cd60319734b01f4d648eb580daffe602e03183172e695ffebff89ecb00b5fec5d78bb50c12) (q (ReplayFast.packedGroup 6 0x27bc4f2876f0bea186c451887f29ae567422497ef2eca277a819c21d2d7e40cc20a96af177e2ef483ecbbb176e40d6a4d927526d940ce4f689f113de2794944936d13be228c43f94d70892579cbf74869aca227b44f7934f2b82431c43486790a1540565df831d13c521a64f689ef1202278c0f794db0b9621dc43e89f310ca225ca8187792eaa5d1439589bd0e7227ac26888689e93130c0e94f298d2e529c36c877d08812176b1889f1060e276a337c6b52efe152479446698e8e150210ec21d10ba1acc33786690cde087442e8a7d0d661ad4b53977f1e9a1acc42e821d0cde29f435a977f0a92482c794c5e30b6e164a337c6b30cde606479986b3043a3ca4359866f303245d4799466f8cde3b02794d33522e519be7a48f2910ba0874b9d866e9e9341f48ba915e843b1acc81a9819043a3d249189015044a3dbe7b79099048e40ca84dd43d2a7e09ba81acf491d814006af385e8843b03dc42e821d050617a4765d503282108763598f49043a3b2a7f1d8191e653b2e7609819316e5f1c112934b20693b067608fe2843b21747a486b322e645442988ec1043a40d480082251d9609247735001a066092484c4ec1a13640047604f4990ba496c42e91750a9e3d248fc8f299e52454c1268f09043e400a8a9cee7043e3fb2794cea1043e3ca27a4cf4922a641f27d5c60d316921768df8fab0c6a1acc99a91c92fda1dec53e885d27d261b242ecfab0c6a511434c86970d2a1acc99a86db2eee081c006986307a242ac3188fe31e662894139885caeef18d47d5911f0db54d2e7b7824b20653eae3188faaa137088410f8f06a003089410f90009f573eac8df8f63219609348474fab8c6a46fc04e8a7d0d6649248b9802f0a624544c54981926965ddc13c8feb071a42ac10892a70d423eac90481f9033e01fc84d9600aeef02743bf8273165e4f3410c534b8d6662a4c0c917322a214cc9248635237e027453e98b32eee48ac91e843b269658048c4909b9c9a406c81ad0e5044a3c2280dc249204d3d4e04e80b69e673ccc7a99035048e426a7a9c24d0496406a799cf331ee209247a958b79e123a841258ecab16b035c13758b3813a1dfc59780b6b15f0034c31534b805e02dc0cf8faa9e574d2c42e4c95992a3a5674a8225043e3caa808d011063a62ae1828cb4a0234044538485da75e18dc3138559058221740ed58a9805e027431386372cee02dc05a8b2f00f262a2c0cc263049e09e4745823f303208f2bbbd77707f562a61378278a0230c1c5178905145228d480889c090bb4ebc42e8278b14301744ce57dbafb641d2c31c3fb08760f4abcec367069a291aa55c5cd06e23fcaa36c39903864762127c263049d15d60eb85750d45482e509877d0fc64614a36827ca023031499f4f4f849a3f7a35ac54b0d6a1b0433c979c8bc7168cc2395b70bc53d36911978b0bd13c8e53785cd14e532567a68e9b04463c8a10ed20b2e16098c7458c9504393cbe8088f2f1e9d49aea558d1e9d63042c1504a138506284c13c4d5fa8964d242824c7180ba079c9354a1381da09ba29bc283087a14da4fac307145d19be07b82828cd31b6c33c85e88a5319bc29486688d6762acc5486b3013a62acc5798a12ae2284c18982731206286c5088c7113e9284e3598eb13156628421d98af013a258c549891903de29c453d809b16da1e9443e83b109ce6192359d8ab315262ac7588d5f12c662bc50e8a1b0b1246fc1019253040a591c0088535314255c4c3197a323c25314afe91eb04e2284c1d986b3120562bec55966b3141357ec558d5f314259ac1898a969abf62ac75898a12ae259ac18982f9152628cc8df820324a6081409b9647001a004429885350aaa0fecbd198b1123262bc54d8d5f23c162c6138843d298a0f4ac57c36d265a6192c56d503050561ee2e78d7ea4b75afcbd34d5fa292357c61b829e9863496c30b4a09b0f630c450682ff141130c618b8305186162964ec805d1265626e40f889731453ac6c558eb112c66284c53858d31360274b3a98a4b137258cc53858d2ae2168c783989b2ce93ac692998ab1d626282c55d253026e1b6ac54d89f3141629eb358a630626283a248d143220a124424985770bb1629631a8f068e1b0db43868e2cb147173430b470d8e721c32b39d4c5042a502c10b814b2ce562868a88204b13b162c76f4eb1b13a3ac2785c5f72b753ac6b3583131d62298c03089189d633c2c15996471d61627eb3589f106262762c4ed66b013a168cab8831314c62a5c2c58f073137087c1388e7d200160b63be982cb13315b42cf587dad0e1df43a7987d31070c4417c89daa46b033491a587d93b20c145ad582d8ef60a0abefc10b053d5cee3f1872f016d5a1ec3e98829e0b3a8478284211e1148c67508ee7048e3b2a8a7d231035509ee93980f904f5453680e8f570496428a13dd687065a1e4c13c838522d20ae470e8533237e448c703802928a20bd48c791f1050647f4c16914d01aa10ecbef941b25d644d48a782432d465cec28481f904f55a1e3c991690572448c70382f506425a1cbd9c0ef311d5a1ea28916900524484c21942d23da387429991bf24e603e4c21970704f20e148c791f105060354b43843b04de105412196a3068a070ca19816b04f7227c13d4b35ab8e0e44aa08dd289bf137c2748b34918f310c1a88c8e84f7) (ReplayFast.packedGroup 6 0x8fc3bd81db22261a6416086d683b729f40ed467b878a0f2424f41db8c62178c31a823f0d26076c42786350cf6325275ecba925322f92747cd232532364a427c09d2fda1dec9e1967d109d37be84090870e0e41fa427c0b7282659dc9a488a5005e0b2c05a819b109d1a4e318869295fb5a8c281486982a23b241248efa8d27076c31a911f192a5f6c33dc4411d8a102e1268ebc83b718c431a823f0ef6076c20590b50341102e205823f0c6a594498d877b0a165cec21d86d70d2659f48c281c30cf63a3c43482cb224e479c6f78afc90d3119c8958e3a8cf73a5475e824d200e3bea205c23f0c6a594498d973b0a1641c47f28fdf10d251643828bc083b718d411f97ed2ca20684139931b0cf635c42f1840b03b6335475e91731d763c148bc830515420d745b85179937a0d744ee515f954e0d745c341db834208fc24f86b70cf618d404e97ed0ef6076cafc83c90889102e11f81a10cf618d4bf6965126360f8c21d973b0a16588cae9840b0b7e227c75d8afca02316e48bc4ff183de4ba257ecb77060a278a427d69d109d274e4e98ad513860c2457e4ebb9d2a3af41238eba9d8324e494c89448107020c20b423f8c6a08fc2538ec09d773aec112821f1fa93f9e49c89490636240211fc631047d3cae9f48f2b269e2952795c315061a34fa434d0851fce088c771475bacd628441898a708de706ac8d7872a89cb5ef4ba29620879b3d4480c824b212908fe2f184e5047e189cc54863504f25fc41c695711e56457c13786f30582073c0e381d503460bcc1e6874b2f7a2bba2f1c6352fb51396272823f0c6e62a431a809d165e5f6c2f18e9510d2026455a831d1379178e90583cd9cd60f341128ff08a6f3d4484a84212121139611f98a90c6a1394bdc8f332b4a3cba272c6270c6e10ec04e85e3230a2cbc1f181dd03860714aa68f2f20224764905853723721394395453789a21d6c29b520b9d2a3a5c12395b68a6f14dc4e38a3b121a5d5c536475ba35e1d6a808cf2f24164044b3582eb1d161bcc74a8537048e0934adbd0071d9d55364f18bbb177e2edc49e954580ba4d2e3b5840892e325c41b3934a9e570e3415e9570847f10ec89a98a92a8a5abc79586350c6e189c11f94a9071955167958635315210ec31b8627047e5802795c635315210ec31b8627047e44d487c94592f71139698485592a8908fe89a837f04e6178c8c28b2f03ba070c2728f2b113e142cadb823f0b7e553428c55b78dbe1bbcaa6c4a10a0a120c2674f2ba02a09cc04e9201275e3cac7458c372021139604e90f909ca2aa44f18bbb177e24f47ef8c9503021dac02e81872a9913961399201275e3cac61b850b0c3a13948328f4b049a41faad2d6092953529c25054599fbe3f941268c949f1f0aac15a8f8ea7d3258c62a831b14354d3e1878a92a697262c1a6897ea68351dca2c506da0da41da8afc38d22be09e291ec1e1122948c60f781e511fd482e4e38a73121a29b49a08a669a0f0d6468345378a6e482ca544aed86e20d6c576520b8a6e05441e651f98ba61b94932515fae460baa51bd79d14b60d6c51b515386da0d7c6915151802a4d127f2cee11fca088c841506da0e6106c8365071a0ee41cc2108f46a067581c41f831d1a61400632584629fb73f6c18b98269fb7242418c89189f5b328c5264f898b96523a7a6c58b17cd3ca649e805d13c53c164f9830517053a3e4f3830516f1386e39085e88d671acc04f809b12511ace5868097133119be1838a268b3f042c14e45379f123c641258fac891f123c21c423b842209e210ec23b04dd06862f186b303421b6c33c933523923f6c53e821d1d8246fc1039173058246bc006986d0efa14dc8388441273a01140e681c5254e068c8558e1b13c114de2f181a11d82472453e8fdb0d664cd4103800d30da1df436d91bf0b3e0fec91e80450a6d178e10e85e30cdd1ad6306872d01ae58b22f1c59f0342087476091bf1d1e41c435a8f051e0e114c13885e29e0b162cc444e8f834246fc760922b07f615e491e98b10b3e087430286b510d23a3c02e8ef49d1f27c42c490c890d3240418e89488d6b27bc18e8be68b3f068410e86b30b3e1dec7ed91c9266a51143a786950d2e21a435a844090d3027476e8453237e62bc10346b58342167ca2286950ef63f6c8e4874f04e6085c76045f98bf24cda2cfc21d0b3e19bebf88605a37e41c22cfc09d03420874139859f08a63b7476091bf0bc7502c85589e1063a2eca2cfc273034246fc1fd940b1d81164e1118fe483431814359859f14fa068435a977f2d4e19bc2c98f4d1425164e2c9859f200206822c9c6050d66167c53e81a10d6a5dfc13e85490bc6164c2da83e5307918162cf925b0341167e31581a1a37e21a431a81a1308e168c10e86b31d1e03dc07680fb206618148908e850a9e003c008859f2caa56dc2b7856d2dee10e450984170486459c91d86c10a1645449c58e1b23c2018c7948edc9c372e5c18b95a490d308742be86b3237e4484742800f0c6a0f94819843d050609f406b872d0c1a0ff470d915310d1386e2a78e8522ea46fc53e821d0d6647e42ce96bf04de15ac20b91d52dfe3a2c6f8850b22a2386c8388fb702a23c1270dc93d00ba386a8a8c9ed2fde431a819c6352242003c7429175237e15f410e86b3206645448a9d0711f6e054477a515193da)))) (q (q (ReplayFast.packedGroup 6 0x3f5e81b8fd704463b3a7abd3f31ead606e5588be506ba2e3a801cf092006088c8725805a05a01cc7b44fff84463ffabbacefb1de2107c74f555b816e067c8f4427f86fe09fa569d86915a54f66aad89da9a67607c6998d1727b2607abb9c1ef2ee94b761b392dca2775dcc89d568bad16278a7eccf81055a3f627bfc2ab056a3dfabdbd4c909e62f92b79d80513cd5a2e5df8b7710062eeab40c9551bb6257a364c6c9255953ce646821a8d9318c4364832505054fce74e82231e493aee1bf831f29e50e9e9f983a69cf3083c4014c878b663aec64046c9adae5edcb40863104fa0dfc364832b0aa21124a1e983105c23eaa364d68b2f6e5a0431886c90aa209f418f8675191a39e4b798c86af6f18c49f196808d930dfc364825cad1718c413e91d907c632341d6968b30792c3e23e8155161e047c6bd50a9873642a2727ce4f13855756aea8a4caf2711bc83756558a1e144c28a8da09417004cb2a8a0aaabb1d8438544e3af26315226ec4e309b952e6a5c81b92ab95e3e625922118d95d3671d981aad535aa463e8c8f09e631b2b54d6a918d213a463956a989ce13b464156818c6247628b5c62b22d5500e02e81548d874f8cb5486c30d6e32026dbc4d509da36da65ec3832805032e0658758993f327c65e4bdfa79a5a02271cbdf09c55cfe04e85e6a87f0f9ca1f527184925cfa670c76f24e12e566708b94adff18d40c9565f86fe5bfa10ec7672cbd0346068821ca273021c89c555389a2227a080c7410201514e0e69452877b0e6c1de54038eee5eda80fc431203d367634c978e9a6f01fcba64d2b855a500a592c7752aa5137e69b8d2a89bb2c9426f84dc94eb29d46cd97471b39327e18d8c9eb0c72f8c41a8b92969b3c2ca788b4cae3b0c74b8e4f179f36061c0c28f16b053625c5f0582786d60dbc5ea51efa3de3d12989d3130351604604b8acc95bf0dac551835315bd33861af835306da33827aac3711ea960266ed8a1a9f373e6c83281831e895346a688ba48207040c24c55d1a29212828e7d1cf2ba1476670791d8a4b7026449f41738b6e05cc96f5231b012277a8ecd25b23b24ab464683ad0bd260442aa91bf28a202ec141837f0ef20c7c91858118aaa179c2da83e328db1124396827ca33b46740eb54678e3e1c6475d8a18a3b34ab4165855523be0044141943d2a7e32342f4837f0ef251b41cc88a5038e476413e427f870a09fa918c3fb089210dc1e18574a3b3519c84d429d87c61cb214dc1eb2461043e14e829b021e4762c02cbcf16f2200c5e957d7954630ecbeb8b5eb003025c5b155cf8136247a26dc4db2b9e31f2bfec9d916d25d1c5af57d19ba64a646a14a8f89aa2a3abe3d37d0a395e7694c852526fa347abc9c1ef12a956fe22e85892b7d5dfe224957b87ca10e281ec60d08910a9e153903c8c271da4309412f806604ba92bc05d25a1138eabd84e2811705a404550e3a4ae112a2b9d1050e5a15ca86ec3df07d647aa7e3cfc721c611c486e525787be495a7a4c48509063d22bbbd44b082d5dce1c0829882eb05d4267576d9ab216246ad5681a7e65a02babc76325ed138e6c984e31b9d5ca638a871b11015bde09685ed032d5686b2e96b8a13b0a1c168505f8e72522a7cbcf97213a3f2c154905e86af0d5c1aa95a09f5307942924dc39b865db427584f71bad3e5e7cb82b5055a41127cbcf9705563ea2356c76b0d595bb60cb8df6ad7f30f4624834f158d5636bfe958c8fb71f6c22456b9839e071c0d1433d85b60b7419e959703a515cea0582150ae6012421c56a795721d943b78dd88c1f320430781d6ac630d2c570562d82162292b10c7432dd93c167118f04abf30e0c13482df032f06740cb81d2aacf0e94ab391429cc3003c7305227874a559c9b4456b8ad62862677ccef162e0d746cc475d9de61d7491351fb8e8e47eaae9c0bb0e4d34de69b84e709a6346a19ec1d3067a5f7aa26c6ed2899479e32591e6ab9f31ec26a8c689b3f10748454d018bea367a26dc4db18d6134c63648c7918e62541b1834b1a01263e52f805d131d231e4638c549a6f34dc68e55b78b12185aad2d29915e54f66273980496675ca419644dd96761374599537d8b124df2328d3d90ca15606c1496b89a971bbc6a54c879f56112226dc4e709b6321aab3d5672b31064e1fa8192aacf512c7594651842e5e4c328851689830444260554d813203821abcb3b06ae2ba2a87d5670539516618f827aa81b3eac882872c9f5b05343508f4926d1328e6518d27063a3eb29f4cefb08423a7a9a7c35906e2339a99fcefd21620f5c86b521b964e025c4d35137810a44da8cec5bf067646744524ec38442089476144cfacfe133a905d0f9305d3d8678d8f611ed5473ebe895cf15e545e65cc8ddb1775412e825950ea16b251404c8ab0a1035d3cb52504ba09635041b88af8a0970d9c1b28b3aa00f07bc99f4fafa6a250346c94f9184f2189c13742a79f5e0acc1538f909f5f3ebc152904a881b10342824fdf81761c9222bc457239d3aee24385748bc7486cc004457ab02115a11fc483097d076eaf18ef3043e489a0a2c23f0c6a178c34c91130ef61b5c0ed81448bc7178c0ed8635047e494c50491c12786537c139987d24023aea0a2d6ef028a51a4c0885fd8bfa1b7a782c43503a5213e8f095e28bfb17f42ff97728d2704ec96941db8c6a) (q (ReplayFast.packedGroup 6 0x74052486785a603dc4334e3585a603dca2a816d2ebe5ae40f9832d04e20e548af91bf2aae219c9f58725021a1d2c71a8f331d1f129caa784a09c6b1d7466fd5ff2de5305ebee86dc97173de48518247206d219ea2a9433035502962c4822924da02921a7c09d069e376c28e8cd71a3655ac43b4757ac0a466c21e98b2869f362c6c7981f19d61b9c257886711350b4e60b831f04f20ae4169875727d6305c07b80cd063e16ec39584d105ea02748df80fb171638d466f843d1d1e1b74ac8834f2b5656d2747d13508265e0c5094cdf8b76134404e84431d1e1b74ac88cdf2b6a0ec42e7937c9d1f10c4b8198b29c6b0c7c5c591bf239e0f34c0c8b331fd932de95590a29717479490886ef039a6064a0b872485a71d5c9f58c1701ee033418f872b09a20bd415c91bf01f65ee4169843d171609bc89a8b332d5d2e2e18f97b909a2027416f970b03a657c420986dd19be56d42c48b8a85a702747a68ecd246260a49aa82d300c65b9c7558aa4982f1d5c395832d0ef25c02457cff31eae092c425cfd120391d5e17a82b9237e1d5c18f82712aae03dc425843d1c6a22bc60b8ff31e425d3c9d79889113d305e04e937519b2174c2e7935d19a239e461748afaaae027460b8ff31e424ebcb5184dd0a1222bc7e69832982f555c04e937519b25f047478ec306e232dc6cc8e79182d3b0e7ab824b1fa24ebcb5184dd0a123ba2747c8af2d464ebc7eb8aef203938d6aab91bf116238d4bf088b1237e0274b5293ad2d46606c73f8beb156a4d74c314e7f813a16245bf89ef1cf22d5271ad0932102142c87598351e823dec79a92711ef122c65bb968b041e2d2a425d557237e02744258ec32e9e4ebcb518509115e227caed48af89ba14247b98ee9049a43a2425c09d11623d3445796a710963ea443d887d0f9a225c114917d041e2dfa3abd1bf05720bd404e832d0f0209e407b80ed01f639fc21e9139200a38d47478757226a3b0a747c09d30663a3ca5594ee9c6b02743c082f52b1a1d5c89a8f21203a3fcc577c24b1ead1d5e71a8757113e099c5778d070a11563604e958ca00b02748028ebd30524d542e5858921a944e613c809d0f020cb417a82df2632074c3709139300e227cbdc958d1d1e53bcc1985cd0b120dc491b8d909cff03ec07b8279013a1e0419682f50886343cac690c9094a0e94350814d263239fcc03889f0b723c3297ac09f25e916be84f90d921723ef482c902d073a16bc1998d2ab16702742528d0f219162c629984148cab1d0c32a58978ed6625ac57d1cf2b6a337c2c396eab15356d41a794f12b21625e3b78be6b1135a8c28454ad8e7652b2bfec41b2165352e3ba95431a964fd20a7c09f023a3c62027c04f029d5f5eb6094aeaf832c642e68b14af6f173c6a2515faebe457c040460996d22d7c5b1860916dd457ebaf86bc85b70b6c8af5695874a05348afd15f03a554f6bfe8962a6ab5a545d34f23a6ba36642e68d9499b302749aa809d1e452e1655984f517a12b7ea9e8ba4869f0d3c56f8ae5069a2bd256fc35906ca3362551caa315be2e14beb576f890a5dbabccd6852f313f367ba81811f990f661ec8ba8a44306047b44ed5973248845dd4e999d32002476a44c99432141424184c8af0b31b4b54921518952bf69928afcac0b05b40b390fb2c0a14f4be0577da1761b74bb6c2b5310d2d0685d8b41310d5afebd5826eac631d0c7ef5199af6e46627f7d6bf1fde0d84b185597a1d63dca786c433010f021c7869596a69f1b4435f84392d0a021c9a756cb897a1412230c461099157b6af6976caa2f5b2c8a452cf87d64b3aa2bd51728ae2dbab84c71d0e2e565a028c051003557ae2e795c0aa6f1554a1e4eeb9dd6093475254b78a86151c86b5289810e1052802cbbb177a2edc5df928917313c36262841697175644af594d70ede21f444b861b0bea0d3e5cd8aab069e2e2a761cf210799087e7618f0d043e4012725c5311c954d3e262987e9d8f4d3cab243399d3e3bb41258ec6810b021408583392e114d3eb3d82472f0d434e61b90d2a63309acbc2515f810a0ce4bbe97de8b3f042c2cf50a5855a429284fd09f21ae151c86a509f8a86151486c4eb79e260ad475b4fb59f6a3ef27f7d31915e10a5e89882969f6b0ad486c4275aa6e09d2569c5891f6909d6569827495c33fbc9a78b0906b62b827f7d15f1769167e2cf94b722753d36c44858d1e9922c654e8aa715622ad44588aa0882712ec2094ee9a13e3ba41118feeb12b44647b3987d883e42da5c2cb8506aa2a92307c48b0c1d5626953826f1f56562236ec6dd21293f467e88ec6ab1b53bc747987d20964a64ac695c124d62e62c3ed0a30b9a5fd2c2dcf6721d7435421090ce9f9f428c7e782b521d5029686a8f67014a42dac1bc74b0e8260da56fcadf2fad607e6c8936d1ae55f4668e8d8f071635ca687d7d12532343aae9c5e9191a574a14bc2970a81343ec2d8d0eafa34264c0f97d0a13316342c48d649fdb426477382231fd961a6a43909a84ab174c12a58318ea21c92c0fc58b1acd5dce1b5927eae475064bb953f3a8324fcc0f38986a47b077c91e4d07a2ce0b74b514b41855a5ce2576caed1a0e2d029f9d4192ee629529c2c53904264e141219722a58b599c14d8b129faf0d641b88cf097432e145cd92c5174117462e88f689e433a5c7eb82471e41) (ReplayFast.packedGroup 6 0x46fc82d549dad6609ea409c3d524e51b1e75983a48d272d6c5b08b6f16d224cc34989d88cd3152c36386692d3d1f569d183330faa204c1b95041b0fe00645884fa1854e3e3e7c790411f4150ee1f19516a82f0f8c25353a58f2605123edc7db08954e16a819570a60f0844150402794fa009a977ca4b253229b23a4c72b032e1d24c1852eba8320e42629c7432c6d228662a8c3b09c6314c4508c50a5a70744c1d48bd866622f2334c71d0e2e1914334522f9c96156491752abab121cb2698c955293a242252cc9631a62048452c529d9f7a3ee420d8fb2a51b3a0413e525baede074a919c72b0e52392c2ac80baa27300cc9894135806604d270fd3c30e4537766ee90fe9c074e9444a96ba9837140437687790e4d16462c89842891f07542474af9a4b62ee20c4c1e1012e062255bc5f50bee306a55acba31a3a027c57c412f86fe04ba559c0f903412ac60f79106955f073c0b596be867b0cf4a874aad8a6a14c47014aa98eca13b4919461f8eee152c38a85df0c3e4bbc3344aa7841a387cc334aa59c4a0682550c6292f4d2a763a797b4937b12d4086491d813a01b230dc61b13791aa62c486a88c372ac430d8ab70eca07ac9558aa515662ac430d8ab7123a44e4554491d84e24a7455a877d251a2a9c5528ab31562186c55b876503d62a74969857d155a24749838aa125d604ec107938f29b621ec3ff80ab27020c946f48aaea60f0c8c3f14aad954a2acc30d8ab715624c1c55652d3954a2acc55881eb091a2a7294ec61b156e2a945598589156207ac18e8eab15594a365528ab31562186c55b876503d652644418823251a12a46fa929d15394a36552926d87aa112a569c76515a64b4a552c09d123a2ac430d8ab70eca07ac292887d0f4a01745d68aa504e649b2728c87d03764a32555d78b2c36385a529c63d01fa294a30dcab10c362eb45524a9f82760beca48461b95562474558861b00ba4e1455a8a9f154e112c7288aa1027644cc18287b529d21ff439882d7041e09cc54e4e518ef20c8c34c874f1d861b7cb0d93c3093e5e3433b94a71ca22b4254fcaab270a2ad448e805d0ef22ac40f5861b153e2acc3b7964510f621f43dc87a5188a06ec9688155060a02ac550874f29d65e3254fcaab270a2ad448e805d15622ab40f58599153e126c557943b0f7221eca0b83b0a87704f455881eb02aa4ac405582f526352a7e9c28ab50b322ac455696d11c662a7c0558aa106225474a0bc4e715514e1618e8aab123a0174558937d8ed64b269a68ad383764b22555cab1155a0274559876f15562a9ca4c887b11664df49c28ab5094e161c56994cd155e2a848f583b30b1d4e165558aa715624df40fb809d15661dbc4048a9f0156018c188930a95572aac9becab103d60274559876f255714944418823154a37d618b839095572ac404e8ab30ede07dc5558ab510122a7c055831104e24e3c6fa813b155e2a8424d92aa955710f45558ab1013a40d45594ad395620274559876f03d6558454f82712bce0c7c54e8ad315414bae1828aa0a5570c8ca62529d84e22a92936d107153949ae0f3805f0eda0c6cb29929c8c3726f4558926b0c362ad2935cab124da2acc300926b155549b60f585ef28fe2a9c975891d24da4aaa975c1eb013a186c5598ab524fa10f4555527d8ede49f49b6461b8c362ab2955c9bd03ce2aac3068a9d0c022acc3b492e7293549b60f7926d22fe01744de526d8f4a21f4a4d89bc8c37186c9368ab28c3707ac2f7876f2556247455484e726de2adc9f58a9f01560c44985951d2c7237d402a8aa1154a186c19181a0a55707ac3b7964510fa1e9402e92e722fe2a743068aaaa4db2ac40f5809d0c02247455580c500ba03943d2887d2e7a2aa2935c09d2a8a247230dc1eb155e17bc3b794db10fa225c30d926b0b122ad2935c5ef0ede07aca6d887d112e186c24d858b154d44e648e84ed0eca07bc28f887d112e172c9b786170e7215f4acd86572b6e2ad470b89bd1542017418294e8a1eb1ce4a8c50eb8ed61d945f55081806607dc1bf9081201143a604e986aa1470274c408c5ca10343d4099507d83d65b940ab501d806607dc1bf9008a00b027473f95c128f227ba7e6c09d1f993f7e04e8bbf177a41f44f14c0da2fa30327ebd4eb27e908d62d582349f9b27645b08b4316d612a45b44fa986224d927bdcf7b1a3a07a45364f7b83e2600a7b9cd1d14da0c3463647b18d2e1ec2790cf21218d3d06180830d18653cd62bf86669e43548c8654ee9a21a0382761c06d03413aae32e954729e911164ca8097160d110e221809d088938d631a920e96670ab4a1d486784c66064900434f870a4ab4a9b809d069d013e244804e84ff0d3c318827e869f0d3c2a888b70e361c543ab86c92b3e44740eb800d290e18c413e844901ae426a3abc631089519562aa95d288a30fac364434f8c62112cb6b832523b1085e170821685e762bc84742d383c202640c540a5a4d6174cbdb401d85ea0b4c0f980f728aa06ac91d96b92ebe05a471a831f04f2219c9f582b9237e4e1400e80a530325eac17985332c6102960d593eb09a251540b6816902be5d7cb5c81f324764bac3ab821127be08047ef80bb0ebe170c2a08655089a029421e8c17069d02962538f32803b13440f982f5013a036cae1982926aa1624864962f16661144106821127be))) (q (ReplayFast.packedGroup 6 0x2f345a28c1700c63c04783969723e92f3626884e709de135430d930f17991f2e3e780f704e21f8c17a8323064a08ac5a284d109de4204ac4422b813a2f845a989ed16fa162c031822b0f961f348cb87fd113a45ba5a2c09d182e07ac1d8887b0f7244ccc208b44982f02744f789d729ae49d46704c0587525dea32ace3f22465f1400e858e8aeb15d430780cf0b6a1554b9f460f813a57a22bad1bf086e07dc04e85e9073215d43bc8c8d2bba0dfc3078c05182e1952307c09d0aaa432410283251e9915d604e85e90ef20eb464695dd275203dc07c827103ee0dfc1cc91bf1d8e502c21b92ad0ac215547758e3f063e1504ad58575190e183c7b7875d2bd9305e04e98372f324312602c7192f3228623e7c09d180a17a43bc87cf075a3234aee93a904e243a407b80f903ee0dfc1cc91bf255a15547758e3f1d8e0c7c70295db2ba6519c7b74c0584e243a407b80f9013a46fc60b8d4d14ba353c60285f71aaa1f8c191832524723e94900813703d63c2c74b8fe89aab29746a681eb013a353caed945c982f09c487480f701f207dc04e8eeb1aaa018c53689fb14de29c467085f728fe228c44c81b3182e21fc8cb825f2dd208c426891d714753bae8df80f701f209c43f19123064a163c90081371d8d355685395db1dd63c4260bc09d14da27ec53789c70bee162c0f2945c8b1f07dc1ca80ed06fe10dc19e843101f209c4a0583b305ea38fc8e192ad026e080c102800d0a620f446aa83a503ae0cacc2184810912074c60b977d0b1e602cc03974c982f38fc95691c304e23e049008c172145163e1ca82712efa549ca2a816d03ee02741bf810d02de35fc2c78d809f033f34bbe90e899b707dc91d935f0c2a0a7a621c0ad032a193c8a34ae995d256446218a4103be0bd404e8cfd19b6571c40d87dd24fe33aa621d591064a0c8c5208ae91886047464b827117fa083caab91231f015646574836b2b221f8c1928c42ab1b04ec10780c300ba1a1c3d1879f0ffe465c16b873b04c108ae182820f045552de3b4972aa2df45bc398917ca1b702746d285cf1789415e3bb980a8177150405d8c810e513db67b6841b20ae46fc867412781fa18f409350579eda107c8df8f6720ae3eec832c0f70255415e7b6841f1ece447c7b6841f1ece424c86d958d20ea0abcb3b902b049200bc6f190d7296e1c141469057016e556ca0981d52e3e3be40789064ae3f02dc0bd9075004205448a290c113e65c0e2809598ab1b00bc6fe90932cee40ac12490d7051a563482b428d856a03f431e828ca1b7107c07b8f669edb436c7b691bf30f9590e2158442a853189c22553f38d4a129a86dd0db216d4d5ea14850b0e3a1c5ca1581d6a1b74b3c86d52e9833e5dbc9ad52ab816a556c03c976e8987336404e935683a307442614df583d237d26dbc0d7255509561b88254954b139c6db47fb89d24ba216ec75305b9123e71f8aa4809301243fd426d8ea6123a122c26d0489034e0699642a77b5c8c9f9523d83ca48f2854c39d21514ea604e95369c83066c9d48e40966b45c459a423f847e5e52272c77709c9130e0e184c2a69b0c44b8f51f986124ef2898c35b23f1179604e9537226248442f252b986a64ae2009c0132c7d4ba60f592e89f97129c7614f9f9ca24d327cdcfcb16c10d3e1a791de9e2f3c5c7cd8f4b03023e7ab79d5e704f11d5653e8754a1db5ffcb00978d22c5354638a8a0a821b5ae4086875c995308c41ac90ec8f9f02742f48271180a579c6a792ad2eca0c7c6a895db19521da43e751a381ca468cbaa56e5adca1dac3b68d0cadcb359c3b98d109f5f3ebcac04fcb92ae025c5634fbf9f963efab4bc3e3203d597601780f7238d3f2e0fd83eb1f9545860179160aa671b24c56551f8b6a12cc95d91cd003211a458885350e3e18b49d953d3807a4f4c1bd46cf8c021b3a21cd51f285e10e43a596968b37166c27c84ed1609166ec2e8d688ad71524a99859b0ad64f9aac4c1ab0c35012e9538fab009656221d3d4ff254e0bb2095c3a723820b149d48195033604ac6ef81a0825745d48e082c502565974b71827cacbb04ac13c540982920baa83cc14504f941be83c907308da41ba095c02d025602d251bca372e6904ae03e91c103364ea40ca965d03a60afc16291af025609bc8b985310bb245241748d87050659442504d87a91a1282095c07d2382597409582c5005a09ac8324a8f9b0e13b4547528d94fa377a832cf91165e5b8c3a2928c9f233e441414def9bde41ac832870320d1311e2a8861f2e5130ee2a493e72dca166a5cace192f56068a1a6cb951876316c5b7834d188d30ee37e940906b60d9c61d56e58d9a1aecbd456bfa18643642388fbca443521c509421785c2085c138832c8f3748847de433d8c9a0cf2085c5b51c01006e08582e50f36006ab4fc21b0a763ac28e9c4e7290533fe6658e8b19fd03462a091d301a15a2e38287d4a51f153c72c42178e961d0c28b821685bb1d0c16e913aa3170ffc947918b26d9594e45994ccac6f19e47eb94f6ac6359344e356058cf23f72affc6792bf71dd4c0555f1a4fa3452ad5c5b32bf5563615c91c0aad70ae416c9496aa9f060430d554787c61652aa2c69930f1548e1fa81a0aa1f153cc4c54efa37e0512a62d557028952ae70782ca869f003c1a79342a88712cca1a43e98a9e15b41f49442a0b7) (q (ReplayFast.packedGroup 6 0x122c9a9851d10ee21f440388972b6e27445018a9925c6290a245c0cf0b02336404e85e90b1e1a9407680f701f209c40fb837f0f960e5424583f507da3a1471f854f2f4606ac0d1859d096e1bea245c0f909151f2e0d083f5275e3cbc5c582250d4e353c1648f128b1f1604067843d04e207dc04e858f182e29c45028a7b15262a5c2e780c70ede4bdc5198e8b063e0e6452288b515351aae04e8a41152a280445a8a908b1f1604067843d01ee09c404e86ab059a3a2c18f95e70f962024b5381eb1096147c43b887d232e225c2c78c2d1b565724681458f956e163c7168d989013374c6158dd7116a33fa3e5c31f0fc51aae067843d04e2027435587cb26ea305c6e98c2b1996369c6eb80c72ead1f2e3558581019e10f413881f7013a2024af38d911ba630ac6658da705ea173c09d820f018e49bc97b87e90e62534a355c0f70d561f2c42595e709a222149018d8309de2caa442c0f72af9212e2688dc3261e1f3e5528d7c8f975944bb293508d571604067843d04e2027460b81eb0d56163c6168ccf1b5604ec182820f24de1fa43f687ff10fe0b5c398851e8d57365460a8d77196a46c4063929122f5163e2e78ab729151606067843d04e2027460b8fdf0b02579c18f858f17c62f9c5ab89f117922e040f5876f1096031c949917a8b1f1604af3831f019e10f460b8fdf04e20274355858f0f9e1da42c487cb1097139c66f47cf96aa2f8473c8b7e8b1f09c4067843d0b02579c18f86ab013a1f3c5f0876b0b1d1f3e13880cf087a1604af3831f0d561da42c785890f972d4c5be863f22f91aae04e89ef13ca275c4ed936d0c7f195444c4581819e10f460b8fdf013a46642c089f113da27bc26195b28b03033c21e8c1704e2027431f858117c62f9c0f58b4c8b0318fc07b80cf087a305c7ef9199013a17a407c82710b020c7c0d083e307d60c7483f96c321f1160604e8ab910ba16040d9809d0b1e2f845a992f716f919568cb87fd117d18fe067809d0bd210f460b8fdf01ee03e4138935d26ea2ae418e949b10f621dc45988450c7e0c7c73f858f2c3e53343818b828c7f06841fa83eb20ea43e42c483fd178e4c0c5aa458fa93621f444b887b11660c7404e8e7f28f2533439d94b716fd16062c08b4d16a62f145f28b7d17c6031c3b092f68b0302745f3809d0b022f845e28b7d0bea51ba2c0c09d200a2d343468b7e85a30c1416845618ac215d41158e97109515d67e78ff304463ada2b0c5611f0d0b4609d80c7041e06948bd839d0fd21fb43e687ff109a08a411382d705a24e0495f85810e6218fc0ff837b25ee1e242d488848ac308ac74b8fd11fa912365b1836f178109b6123861a819f033c221422b84922bba067c26d094e09c4115809d019e35ac13685e90f9e03dc07c877d0fc61afcb7f8325237e448c73e8203040a3fcc00785332c22227c0d58433082e459c570426d813a033c2f487cf04e209b404e822b019e35ac1388574891738fc891801c84db03dc799974f237e5aba067c22b01ee09c40fb837f0ef2163c32a80cf09161f2c1368f32891702745d789e117622d247a681eb0919033e32a90a70b1e07dc1cc8779045603dc138809d06fe32341d685550a8238f464085b5019e1aac2458e3f2752171404e8575237e3dbc2b096412bd91aae2aa809d075a32342a0865503ee0e643bc8ebb255919560fb8399064a4ab42c781f707321f3c07b837f0caa4de41d486b90e2e3c8232ac1f707320c942c7877918a604dc36a458f86fe07dc3bc86550732129c36595430e560c9407680f72e02448c0d1858f269d195625381f707320c949564575813a2ebc4f08bb125aa2d22115c6ab045615d407b80f903ee0dfc5178399237e3bac32a47cb83ee0e6471f8c368d571f3c11587cb0d561bcc2ba80f701f209c404e8ac1190e174c261806303d60ec443d87b922663344517825b168a16346ec4c878f9e15d411587cb0d562b0437980f9013a321c03181eb1e120ec443d87b9226632dc8988ce119a132de0fb80f701da018c3e581eb0d560ec443d87b9196e44cc07c85751e121f3c11586f3013a338464c4d4f9d4e457c77682471d9d338612d84a6996f37c496b86bc990f1f3c2ba822b0f961aac56086f301ee03e4138809d153244c45218df1145e00d484a97c506da502c50e90032ca2129a560c6f301ee03e404e8ac11532274426192f49583018c0f583b110f621e43dc919122662b0404f94cf29c63a9c2e98cd119263a2c6824ac1967e174c2858f0e8de7162caf546ab8f961f3c138809d09da13bc37986ab26a62cfc2548ac08d5713442ba87790d562f3671f872a8de713443e5822b0aea1f3c07b827125fe1bcc273809d2d8213b4273809d1b821dbcaf288a3113221fc8cb94db293206cc52392a1140d28be04e8bcd0b4509b6ba7808119aa558c13681d68f9708ac2ba87cf01da03dc13881f7013a0dfc3e58a911402162c2e795e5113a22643ff9197179a429c5498f7921ca22fc04f84a5145e273c0a686bd148202041189036982f0c943f14bcd9dd608aa3e5c09d04e203e407b87cf0aea08ac7758063214e1f2c6e99099168b3c447808ea52e9e093465b47cb8b16173c788422b8aea1f3c07b80f904e202743e590a71e9a2d145f189ed063a018c1158f011e0e10c48fa4b45813a1f2c7a690a70aea1f3c07b80f904e2) (ReplayFast.packedGroup 6 0x6940a781b106463f7c07b80ed014e0e5480e80cf087a03e413881f7013a0dfc9008205021a561419e41b1829e38fc053814f034a06c4067843d04e2027484f81db18de319c5f68a1105a230ca0edc27106fe07dc1ca80a7013a033c21e80ed0b3e03dc80e80f9240204345de89e3176e2d2c1688b76834b029c09b81a48363029c09b41a581ee03b4053901d018e033c21e80f904e248049298e7d040608140078533082a1b74aa99775312a5df411181a503d60ec443b91972fba2d0c9378b64834b027450e89d90b9e3ff20a7c0a7019e10f407b80f903420fd41018205001e14cc20a814f21f25dd41129894829f029c1028535040600441388e7d2c8e494c06780f903420fd40a781a5093605bc8f081da834b1d6cbed414f814e081429a82030022033c07c81a107ea494c84f82711cfa591c063843d013a07ac0d2814f036208a4a548cb3195a49f465a4229a942365460a82d11aed06c624d8e17109e36046578d6f05a2303a0a7c1eb18de319c5f6927d05a2053c4b141a58eb60c44182814f9c2e30ca097d0f92eea0544c4340c7819e03e406381a107d60fd4053843d01da03dc13881f706fe0e643f19647013a4dd42f48e6b025e48ec0d581a322be1a04209814f1a9e1aac7978151310e1d6a0a7cb692efa2eea097c09d029e04bc5f089ed03662f8a0a7c09d12c6322c0d98a1a825f0db41b58b3a818f03dc07680a7203a09c40fb80c7140230445f88b53025e053c55f80f701da029c80e80f904e207dc1bf8cdb22be4ab4086412f86d60d4c55f923b17f9031e07b80ed014e407417a80cf087a03e4138809d018e36946b98c7721b62f142fb812f0646369ca5b87690b12227444c87cd1166465c114964f041a08ac6d082b704be0e941b58cdb301904be067843d018e2f140538c7701ee03b41ca901d01f209c40fb809d06fe167c9569201021b04dc9298e7d0ac1031e07b80ed014e0e5480e80cf087a03e413881f7013a0dfc086820d041e031c09781b1064638fc2cf8c35026e4ab49008560825f07dc04e8d8f034a04bcb15923b19f906c62fd822b260258643f687e7232e0ff442687dd11324db4c0f8e2d03624c146eb94bb1b9908ae106813704560d5c95692530b1215d44b14357845e08ac9568b8a818f043410680c70bf60bd40538271013a2f845a3832317c652dc3b48589113a228c44c88b3109a465cb2792bf04be2f5c1d9822f244d04362fd82f5014e03b407b827124de22ec3f487e7232e1ffc3ee8899034a4db40868b6917762f8c4f683ff06462f6cbae8b7d213a2e3a086c0f701da033c05381a526da10f4716842d021a06c428292ad06ae06f46c983ff1b9d0d5e0678ae904e20dfc0fb8395014e027421e80ed0646167c5e68356821b03b41bf827101ee029c1ca901d03ee457c66d80cf087a03e404e92ad237e04dc9298e7d040a1584ac2810d18f910b607b80ed014e40740fb842d02da068a216c0a7019e10f40d892ad019e09c405383232eba2ba41bf81f7072a027421e80ed0b3e0d5c71f974486af4dd46668c8f06ae0a1c82441b192c6607cbb98b38834b07dc04e8be11b1e0ffc6e5812f02da40740d1412f813a322c0fb8b37025e5e6c1b5809f1e31029e067843d04e202742c780a7034a36946148a9103620c7cad18cc88363163c05380cf013a0694548831d1b1e09c4614843d1b4a03dc07c81a12bce0fd41f585e926ea420c87c8ee107fa11520d2c0a70b1e160406780f904e202740d28e8b063e0684af383f50bd24dd40d986aa834b163c3b480a70b02033c21e8271034a06c20d9c31d26e506c65368a7714025de42e787e4834b029c2c786a50b02033c21e8271034a06c42e78c110c7e607a0d8c58f04e2033c21e8581014e06942c487692b6e594c44e41a5996232e45fb85f526da031c4518899109a465c982825f198a08bc118944b192d029e2c78581019e10f4138848b2bce0c7c0d280a703d6526c43e8897109656dc93e85cf1959029e13880cf087a16042c7848b2bce0c7c0d282f50ed606c4a6d81b303ca19542fa936d113a228c459884d085a0ff40538a2713ee270498294bb1459029e2c480a68cab27f45338a290b9e4bda0d8c87710fa225c9b689fd0caa28a20d2c2f50ed6027445f8809140629bc51886fb0bf61a3410781a5148649bc1fe83ff04621fb454695bd10fe52ec0d897a10a3d202645f949b10ee465c40448bf813a29e44258cba901302744048a032c6628c2404c8bf24de4c04118820f1012326245fc84b17f1122e2c78581019e10f407b80f904e202742f4848b03d6526c43e8897140a22fc5198a2f18262ffc8988c2e945f526c43b8845232e0c744258a2e946735d46d6913119e528be980930304620ff46768c99063e06841f590f8917f1dac45f4a05a93621f444b81eb0ed63a2c40488bfab6e162493e85cf181920264258bf9101232ca425d49b10f6200e459876b10061a3415d93609013526c43b8845232e21ec3ff88091cf232ec9828cc69013512cb51822f050a4c04a728cba8917163c2c080cf087a09c466c848b1d161becadb88a3113221fc426880913f619545134809901254a45034809a32e19545149305260228b43e5c22f28951bee04e8a0314de29e45188307041e069493783ff0fd22a343ff96a3050a5712245c58119b2163c3b58271013a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5cdc054400585720b1c82d85e50e0a00dc1518529115622b440a800501ee0dd2002cf3b2e6e093400243759bc60ae4163905b0bca1c141d582a3005e59dc8b9955b201a504429881d5049205ec2ee8375070e3e422f2c2b9237e410a1d5c2b90756410c15c855b20890eae15c82970c7e0eac82982b9052e417400485e48757156c82c855b0756106cb9b965d209d0eae0048f3f005e0eac82a463f857218fc8df90548c7f0ae4163905b052e1cac01b84730e0e36122f2d3d51e791656c3880192d211596a008b32815309342d48075235a2254054400b81fa07fc3fc800b076e00f416691052111049614b9095058e425c15c90430c7a07fc0468047024a0f3443397e0824b16a41ce911b22b215942b1842b1fd2165484440578f661e74092800b00ae028a001c1ff14a618f400180210cda3bec7788ef9111649c42d48ec90a5e15944338ebe8bb718f492245c79ec20604bfc90968b3f5b34b20458f83ea068a2c0c76f2b5915d62a390948ac3517439d9478898f42bc810968b1eb911be7e3847308de437a22ac1e327f90e960c281811eed0dfe0c0802301fa18f419991ab02510906938828d2171019682990cd21660a3481340478f265ecc13d80470052081c29982b900ca0ffc07c918f04821cb4139844882fb603c4cf406580ca0a5c799406584f60c9401482070a6a14cc8df945923da0a5c16382c524e603e4032875902fa09ec07c918f06fe09cc21d84152d5e22c21bfc0f900ca010c8f8827d1f563a043a98497309e05bc5e18bd117a631c449f417d84f60e4c192837f008e0d3c01482070a6646fc02a8297006e0ae41ff80f9231e0904121872d1bce09cc0b5861b02fa5abc5db8bbd307e2efa1a7d1bf211d011e014804722a90bce80d90ca852f0a5c2aa82c504fe02749d48e05237e477c924945114fa031c0068a13290e42fc0d58e931d923b9430d82471d3d0a5e13f92490aaa38149d4809d052e0b140d592d323be42fc063800d24410a5e8df82f30d9249241a7809d0bd2155421e80c723be00342f385b5191a0ae414b8e050b8a0bd453e8a13290e42fc640820b0b7662a404e85bb0ebe17147a883a523c65e74be843a59b3e4242179c3a52492477c00682b90aaa0d3c22a84c7237e09fc2f385b530aa32342f4953f14fa031c5099487217e082c25382f2898f49248df8555069e131c8ef800d04fe179c2da9855191a17a4a9f82f514fa031c5099487217e082c68796eb2f61131e1a79249237e155415c809d08aa115c7a8842d08a60d6403743a5813a09fa037d66f124900de01b806f069e15548ef800d064a09e4190827f0c6203b470294f304dd0dce2aa83578b6a50e2037d1bf058a01ba114c4b3239a410210bd1730a6a504407b819f2555029ea3291472ab500de8df82c5006e01be0378fbc806f15548ef8037042e1b2470282b90bca027453e834f249201bc162843d014e284c19682e1217e06ac2dd98a91f45085e53e834f2492155416282290356085c13f4229858a0ae411483570aaa49248ef800d001e004401b834f06e60e9214bd21127ce0a5a10bc09d1c0a42fc10b848b818e284a22ad21127da0a5a216d66d12e50e9613f80a70bca2b747d1437394fa0f54bb1827f0c6203ec07680a721de4ad42f2832d142615e42ee82e103a617a485f81ab05e605e473284c686af1e4c03782c528a23f2215bc6c522e508a6114939b045218ac2a78325064246fc1a782b724461b247028a12856f18acaef928f142508a6b7f806f058a3f2203ec4b31d0501be162806f00fa46fc78d406f80de156c16283571f760ae47c9806f06e60adc1638fbf0452151c3c98ead074a3ec41cd8563085a0ffc7c5442d83fe16ac92c93a2874b10c41f1859504463e0a1abd6ff00df0d5c8df82b7045201bc16382c51f7e0ae415183a507ff50d4b5191d4874b1c141ff8f8b08421f549388fb902f64ee464d4357858a0ae41ab4373858e0b147df82b90c7a0d5e8df8f92856f0b1c1628fbf057246fc15b863d1f250ade16285c500fa46fcc43822900de0b1c7df82b905460adc7ca83571f1a3f04b7f8fc30f263abc43382231f090ade162807d237e01bc1638fbf04520ae47c982a30a8e1c142e298870b52176c449888b0cce1a941ce81ff06ae45642ae8f8b10ce0adc7dd85651f050ade2a7971480fb4f548ba965d005e0b1c1628fbf04521c14037854705720a8c15b8f6d1f2607fc31e83a500fa59dc8b980b9013a14cc0bd8e1906624c941b988e717d220442e38e54874b18f4382854705463ecc7c5885506660b449f78891114e3cd4b0b42b7856e0b1c1628fbf04521c1403782b905460e941ffcf8b06ae3e4a1d2c02f057245cca328bc10a66479470c43578e0a151c2d596bb11220b463e887f10c7a20b215bc2c72cba0b14114806f27aa17143958fbf0e0a4a745e0425f805e4a12115c5c130a63862114c2c5036101be162806f036346fc7d1406f83620b1412691bf14fa219c7c18f1b22ea45cc7dd85331c3201bc1118eac83ef088c75441db81f2463a037c2c501de01bc0b5949d033e377a0d8c2c5237e06c41248fa283630b148df8f8a834b3b941248ec8829f06dc43c919118f104361b7861a819f534c3f440c7814e4ab48df814f018e029c067843d013a06940d88323021a31bc6338a11206a258a086c0cf087a) (ReplayFast.packedGroup 6 0x88cba180a91fed00fe8df800310ce088c793401d858e00fc14b801d0ab6436201fc03f2cba0ae401f83ff237e00740058037000600141638f6b2d2e011c01080fd03fe40bc85883330b5601cc8e8839b007a4c7a023c249049a3cda01fd1bf007e002c01b8003052e0ae416382c505ea013c3958047005e59dc05a80b700f65b54b598a37205e092402e8ec0809f0074b7f91bf007e002c01b80030042001407e81ff05720b1c02b802f2cee45cc2988a7d28ca02d4a09955b068201c403c85dd1f220c9418f804f21520244b4e847b01010246124833316e224dc4ee8b8f29f62e4a040d03927a640c202bc297058e46fc85d8f6b007e002c001824d1e5100fe8df80f7058e00fc06d800b006e000c002802121ae3dac0c088bd205e219c7ff40478e560e940d580470e122c642108f6a808f3ddc126861a807f02740c9801d858e46fc866400ba37e002c16390968017011c8df801d00160204ab2400b803a0f5401b8005000602cc8df82970aea067c31e802101fa07fc1a783e921265a5c221908b08560e742d48075080e4c8c420800b1fd100768df8091212604948df908f006e001400180b3237e0a5c2ba819f2112007404890930a9e18f401080fd05721b4c1ff90190b5601cc01f8fe907ea483200ec2a3006e001400180b3237e0a5c2ba819f0122424c2a7801d0c7a008407e81ff289e422c1ce85a900ea015c3df855d0e7e423a092c3e9211d024600e8037000a000c05991bf052e067c31e80fd03fe0ae4847857500420a8c048944f21160e742d480752646015c7f488410f7e101c2b1842b2a8e4222048c57500420244b4b908881230e6c01e856307fe565480c401d806e001400180b3237e0a5c2ba819f0c7a008407e81ff05720074a278091024a424c847969721120e6c01e85630f221e541ff86aa824b46fc040d6ff211d00768df804700060a5c6f182c7058a423c00e90930da60eda00ec3e5052e46fc2ba80050c7a0a8c01b801d023e19b4453908f0f0a00dc0028003016646fc01080fd0102422cb4b9089073600f4a1396b7085644d480c4081800a02cc8df82970aea067c31e81ff073a16a409287c907c6158c844401d87ca46fc1518037008e001400180b3052e15d40cf8183212205ec6f1808d00420ae416382c5024e423c2e383cf2e021d043a286d10a161414bde801d2d4612cc224908b0fb610ac88d81c703aa035c04083cc879f0b1c01b91bf01660a5c8478183212205ec36283cf2e010f9637e91bf006e02cc0c193dd21210ede1fa81a51319067e8df8297212902ce14b80b31eb24f5414b90950167067c2a6856d02f6001431e803700060a5c16382a308b61b141f287f1076e0b342a6802101fa07fc7a8863f01651b16369908e8c7f0274907908e88b7229c454908f21225c0436983cf8c66483a059c02f01664f34038807f2cd242a41e78782833f46fc2b6817b0a8e001431e8297006e0b1c22d8473211e42440cf8f510c7e5c0428580f70eee112a22dc56d02f6151c002863d08b63d44362908f0c7f16ac84980370006008400280fd03fe59741f1908b2152422403b978088b7011c00280030ada05ec37d8f510d8a423c2d590930a8e001431e80370006008407e81ff2cba422c1ce80770c7e3fa4b8692a70016423423d845a8df7151c31e81ff2aca1bec8499089007a158cb2183bc8df716ac362cf510caa4062355c5ab203115b62b6854d22ea3d422b6d1bf0a8e15b42d580050c7a00dc001802101fa07fc1518de31ea2424c017965d21160e7403b863f1fd2002c45687bf1152157484885dd014d18fe1ce8077264515b601b80030042001407e82a3033e04a43d587f116660cc48df8f51056e40620cfc03708e611c48df9091211e378c7a89019211a45ccb3b86550a6614d40cf41a5813a168c00e419fa46a4ba2001c297008e000c8df8efa800746fc0238ee5000a011c14b8037054615b431f85470e0a000c8df8e9f030209341d587d508e63b2477b94432eea02a47784003806e18fc0028047000605ec8df86551d920694146825f1de1000e31f87050ada0014023803705464f546f18003033e3b240d2822b866615920cfc02f057245ccb3b82b70caa14cca328345033e43cc91a874d1379000e3828547000a011c14b803705720a8c77b847324e23b248ba822b000518fe02382c70c7d195601794228adb011c163856d0c7f46fc77e456d858a0b1c02385e5000a00dc15185470e0a0eac2b645e5a37e3bca2b6c7050a8e0b1c02382b90c82001401b82a324e219b445387f116660cc42b691bf1d3d15b602382b727aa3b221d5c0230302294a002c047057200148df8ed0800b46fc01b80210756001415c82c720b6410c8ba863f03023cea1f2c54f0ada0f942d043ab800a0ae414b905d276e4162002c2b9052e00148df9058800b46fc15c80471da20ae41638047052e00dc16280211bc60014352801d20a60ae4163905b0bca1c142a38037054619548289397228a3cec1bac17b2821001615c8037058e416c1d585e50042011c14b82c520a60014238905106ea19562f283ab05720b1c82d8297006e1954b8085050c6e0e54259844b08920a7414046559bc605ec31f802f22e6067c29a92aa8c7f1c142a38f3b2e6e093470180a9201a0ffc8274375a0b6378c00e86d10d7e08a482780f71e76)) (q (ReplayFast.packedGroup 6 0xf6653e8a18879f29f450b43c994fa22921dbca7d11110eae53e8880874b29f4325439d94fa19121c2ca7d0e8d0e0e53e864c819329f4064438194fa14621baca7d07e1082e53e820a83b329f40ec410594fa04120ebca7d03ad074e53e81d286ab29f4bb8434f80064ab21a0ca7d24b50c561428657060704540c242f7ac8e000c8c242f388a63d34c4f8ede85a30d540d842cd83ce4b62163c21304f10b160f48a7e84ef09dc1ec42b985520aac7df42b780ba292a14bc1df29b10a360f581df162509b6a3f85872959097e099824586d6090608e81b0846b5394181822b850a195c0c242178cea19f42a041ff94220bdc51341fd9e825b120e4c17b0266067ca9086811f7d067e0bd819f14d2624c508419f823a047c6344193a94232720c8c6471c5d061600182ca83070fd4225412994fa18a4b2c412784f2031c13e4047808e40ec1238f7c81bf07840c887c10f861ee43d280df02a9049618a94a481ff44bca6f40f38d662be430d40b980064702054c6032079029e53e87210d85028653e8aa72ec235c202bc4812d2e015c9e198792861020698a8e5c80fb327caea8a7a80ef5c14ac58e4e80e31a34356406580060c9a02bc3e3093e0f8c22184372d2e120424383c9009e129c02b8d710e2e140c2ac84ce80af129c2558385070607241c0875128621c849e58b25274e170c9d088cd1cc2068a027d709286500ee2a8916b221635c201bc0032385007601d801d02d600dcb6a91230006470410296b91be251545568f90803b00dc8169095000647047b48247006e40b484a8003224600ec027805720b23acc01f90d921863ef40bd81fd00e6008ca03801d0f5a00e43cc80a101b6223c02c8efa80af013c01b902d212a000c19991c12fb22d7201fc003007d013e8918fbd212a000c1548fb520b200fe6fe801128d100ee0019095006e40b489191c11ed21e6c1364037800e43540108efb10ce0242010c00322d1007686196bf00170e7c07f93f6800f000c09b4005931a0184031890c800746fc0028003052e5bfc8654005a37e000c15182c5058e00dc002800b003a45d4b7f854700ad000e002801d001600dc0018021054600fc01d85470e0a01c4003804f06ea294a003c7050a8e18f412483330b562ccc16887f31122229c3e985d50cce08d42bf80071a55013e03e804f006e00741518003000a002c01d8071004201dc814806502f6378c01f802f28ca02dc8b982230a623f4c2ee914680cb01f401b801d08e2019402782a300060014005803b1bc6008403b803f005e02048129029014e519405b80b900f245cc29a914701e65dba053c07d009e00dc00e8471204a378c01f802f0152075405340a9807e01940278de3005e4ba429a820681031c14124822a80fb00dc00e847100ca013c00180711bc600fc15c82c50caa59dc15b917303e605aca3d8d3b0a624cac066822326b64ba42ee8ff880cb013c151803700060074002800b00761c140108077007e0a5c15c82c7218e01940bd807d15fa0ada03ed02705e608aa032c65504be0bcc0324071854600dc00280030042002c00e803b00ee013c03890c880ef1c142a38473030a294a038c04f0016007401d803f005e001401b8de3219e01c459987f1114e452c10b90c080e3013c01f800b000a0cc419982b72055013e9ea803e807700fc9ea8297058e427c01f8005003a18f40ff8037058a435486580a916661fdc3fa807d21a25afc038803b00fe013c95d90af0b4e158c1cd852e807700dc0018021000a03f40ff829721720e743c8803b007a3ff473290ae80e30b1416382972d7e007401b90d1000a02a459987f7105e000c865800700e202cc0cc8077215e158ca138d2b0b4e10049e290b880ef0a5c15c804f090242e4b668077068a0202059c02f017101f601b801d000a00fc0548b330fe20a5c163909f0016000c151807c8153002c002829706620ccc040c2b7205901f6017863d004203f43d588a7025219b40bd83710caa40b49428240807f001400e863d001600dc001802101fa07fc14b82c7054646fc84f803f1ed2060486a808106fe04a481687ab0f0a01f4857839b007a158ca1393f70f9210ac20091352171020614b803f006e0014001800b003a46fc16390cb05720b14b5f80a9215e120404040a99ed24344b5f80a921aa432c01080fd03fe0e6c9e9847b010102a6c028075288642e2040d6bf21a25b3425090d5010242bc2b18de306421b4435f96852e0208a457e85af048a02461118ffc810312041f1849e80fb00dc0058181003a000c010800501fa07fc14b82a306fe176c094902d059a1ebc9e4910521723ff41ce807500761e3201fc297058e46fc84f8005003a002c01b82c5054600fc02bcf630e0a060412683ab0faa0204c0996412166510c813403f801600743828297058e46fc84f8005006e0b14151803f1ece060412683ab0faa020490e98352056510c85b403f801600743828297058e46fc84f8005000600dc16282a3007e015c79885d1012249c41998f5f08e63d842b2807d1ec9024679885d10519015e382802101fa0604126939707561f5423990252052015c8118081883e02a202bc63d03fe12cc02784c700ae11ecc388463003214f420b40578ac60e6c9e9837b00e21e2489f8416809f12042ca403fa37e00fc01b801d0016000c15c83ff10ce) (q (ReplayFast.packedGroup 6 0x126c8b183d1233601340e9821b2d3a4a5a045c0572446027417a81a103e603dc06383f5308e022c742912124761bfa045d5ef1425015e06382f5034203dc02b83eb087a0fd404597ff0406081495697cb07a1022e0f980f7105a09e4108808b227206aa045c1f301ee0bd40d0805707d60fd4416827904d603b404e970b0116582c87685e92866140c28d83492682028219cd37525360292050c339044a4532045c4d105ea06841f183eb087a0fd41098259013a022c34c978d2c6a165410e94330a360f4446480a130e21b5c84f875f090e089474f86411df63bbc764839b2891121e04e962f0abe44649ba84c30a3a0c5c43e80a5112e2e6c93b8ba487a35dd4112830a811752ccbf88ca30396173c8924057905a09e4109821103e603dc07682f503420274b85882f2672528c1e8808b0d7a121c8a4928f0a7e06ac268805729665804bf88feb0de6072a417c0ed05ea06840f9849f2a2e4da422f816d068120b604e827901da20b42aa909a905b03dc04e82f5105a20bca5996010b9e5fc2417d6ef222644acbaf482d85ea06847628e851c6a5d7cb774809a92a2dac63785d319251b3e53283171a250f6e199800886173db486a415393fe054c185815313fe0f6c367880930ca0c145f78bf510231a64215978c9013087413e46cf87b61df40a982f5165e309c4ff83db157a61941828bef17ea3a2c5fd8c2129260a14831430b862e300a0a9cc210616300c10e894f13fe079c1ed8153180e017c5698c270fe60ec4b2284d1184601b43678edd0c620c945a781bd17de3b9c1a98bfa8d9f054c10e83db180e30844a789ff00be2b4c613830b18061fccb228c2329321cc40f3849f285620245fa813b268e1ed43dd87fd0f4a0b548bf8c190c021b3c36f961b17f659241438bee90130c8ca53940b0c4e1fe6b2f95168fe7017c0f3887b10fa1ee43d2815b03760b320a9cc2107b60c2c601821d129e27fc0f38153093630743f983b1194e21ea3f9c7f3157a303c26a84ed183e497461347f389de303a0a9c153181d1fc61b581b082a730841ed830b180627fc10e894f0fe22af4b2881f517de054c613950306465a0c5fa8c1f00ba04ec26a8b4f0136443c07087310f461ffc16a8285050e4c945fd4153984208744a789ff03ce0f6c3b284ed0a3e21ec43e87b90f4a0174888944122fe03940468c1d183206ec2ab8153022a5d7a3f8cc210616300c4ff83db043a253c27780990fe22fbc3f98c270eca44423f9d6d10b3209f23f8c21d129e30844ff87f100ba55323f8c9ff09de1e848c894cf169d0f6e10e894f07b607bc61043db8fe6300c3f883db184a08744a78c21169e1dac21d8631181e306404d8b6d0f4a21f428f84d109aa13b460f92f3184d1fce61089ff2e8e30923f8cc23184a27fc18e8c21043a253cb22887d112e21ec4598c250fd31624a5b87d58e765e921edcc07184a308410e894f07b60ecc8bb8bf50b1a01840f7876b13fe129c18e914123d63072185d299184108763f487d5043a1fe43f8830b0fe636f41b385cd087a58946cd47f386161f543f4821d0ff220243f8843d10220d9c68087f290234854b9097fb1add202604e88088fe702741b38a87062e2024940430b90221f543f4821d0ff220b42e7830b087a20ba185c2f5061628ac18b8a810fe62852417c7f10ee2571c94088210bea21fc2928d9a905b1f5440acd7f175a29a2408c7d50fd208743fc87f1013a0e1c8198b35103e225c21e8a750bea4db4ac38d829013173ca5747f9813a1fde3f687d4843b02743ea821d0fdb2a0c5d68db8843b1f543f887e90fda0bd41858a2b2c0e0c5c50a8a8114be162c3f98a87313608723f9c6992aee3a4451e47f183e207a454047ed8faa1fb494c8d568fdb1f54ae3881f112e208443f87e92b3a61ecaf247e98faa02745e8877113ce37d4410887f2b3a2f3a3f3c5bf08011f960cf8b0c8aff075c376857e8cbf197c84247d5818e1f543f28d25107e02746978d2d03d617d4ae58d168fcb20fc69681eb013a34bc68b85cf29b621f444b843d2bca342a3eac0c717391f262e6948a8f871a5c306918707861cb40a383e92d611f061c295dc8f7f5e4489d446f88de3f1c7df846d1f89116e0e6845a845329f411447b394fa310a3d7ca7d26ad069653e81a4817729f405d403b94fa00ea3d6ca7d1d611eae53e969e8f3729f4a8f46cf94fa1b3a3ccca7d20111e5653e964a803729f400d479194fa30ea3c1ca7d188d15ae53e856a8ea729f4917475194fa26f2334ca7d0cd1187e53e861e8e8f29f46ee473f94fa352a16dca7d05b50cf653e833c8e0f29f4b4a46fb94fa4d3a264ca7d0991021653e80848d8b29f4bb746c394fa4c6235cca7d2ab51ace53e919c8d5b29f47a446ab94fa47ea336ca7d2ded199e53e91e68c9b29f4b76464b94fa3eb20cbca7d032d191653e962c847f29f411f463f94fa3c1231eca7d2001176e53e90108bab29f49ad45c794fa47a22e1ca7d2fbd16f653e987e8b7329f42de45af94fa16e22caca7d217d161e53e98508aff29f4c42457594fa61b22b6ca7d2189159653e97888ac729f435c451994fa5a12267ca7d2621013653e804c898f29f4a9a40cb94fa032a25fca7d27bd11ee53e914680a729f4029445b94fa379a215ca7d1509100653e8d7087e329f464043e994fa12fa1f2ca7d1621) (ReplayFast.packedGroup 6 0x10c7048035160a07660c08e48828f010c8df8e090a1e355c72f84a70012143c3658a611c7204846309651008a32aa084c4d1035501ae20e840480cf144428781870e1213fa021d1af001101061fa8e86807b0dfc0eb40398b6a1e0c46a4035801237cc1d483eb1bf100268df800905d200d403580391be6398c239812b1c1100e60358035001200e417485110a1e37cc7368e630e06010c72b807f007a21ac020403d801237cc17480391cda00d473180431cae01fc381806b0a22143c01e804189fa05ecb46403d90e222ac1748785007239b401a8e630086395c02085150a1e00f472984311b3500f628a8513007a509c1dd83c11cd20f542ae852b0cca1a94644404180d600d4004803905d214442878df31cda398c6f287030082010c72b807f287e2f7c729817b09fa21ac3c283ed23fa3882021c41b080501066f280351cc600246f9806b05d211cc2368e5f1c12396c033969900860104720406b801203dc6f94035807239b401a82e900d6392438280f702120924b3b8e26821314442878bdb0a022f92035d411006b37cc004c10900d6002417483b90a8e0e9428885130a1e395c0a38e5b073e18ec22c885710a21e3c3ec8789088610c472983ed1c4200d4a1a88fd1b8a389c9b485ab25e214bc12c93e4806b01ac72b83a505d20ee40a38e5b088610c47298433086a002422c885310da0ebc73188510f1200e4289850f0976103c01a91091b5e4da40ec81c50f5e124a0ecc3ed1c42144c02681d32cd217b4734802906f6379201ac50f0069051e00483b9028e398c21081d8828f01ac72b80090a22143c2598db280d700241dc841f03b100d66de87051c91002600483a503f6397a004c2e90772151c1d280390a2a04241df80350012396c2388e0900d6051c72b911b049a39220a3c4430a22143c2198d931b1644243d7406b87720ba42a383a50886002401c83cb2d2e10cc24f84a728561ebc24c814700d60224199406b9c924da41e585110a1e389c0358dcf06eb103c199c0330f6101ae288850f0eea140498683c907b633ea004c5110a1e0dd41e584b300d6510c281850500124c947138cfb066639221bac51508160dd42408e571ca6101c88d883904961e2471383ed10ce3882205c5130a1e36221f6c5150a264f4201ac109006a398a1e5c41f1cad0efe17483b90e0a3924084c3a503f500d617483a508da11cc01a81091cb6492c70840359c2a00d472f41098772108417483a5021207ec289850f1ca612046c4410988421c0c28a85110a1e07ec704848709fe21ac3c288270212101c72b410982120efc3c98de4877f00f428a8513284e0f0473485671c424a3c3128633047d0ee61d2803903f639b21d7c42109f50e961ea803907360fac1fa83e307ee39b47298e691bca4f1c11288311c721f6400182231c42219c73e93bb1c4d009e01391f2873746fc72f43758a22143c2598d8a83b3143c6bf403980720762198c4b706810ace28a850f013a0e6c21d8d730136269201cc03907d6154c01c82b306ae39da159c3ed07be0f5473a8553075e145428982b3278e0eec01e8dec856720ac41d968906ea38aa0ecce5f00720fd41fb8e691bca08941a78e38807318c401c4129874a199c8fb8483096a075a01cd2b308be0ba41b98331081637cc0ec8e090072144428783bf089639245ed93a9048e389a01cce63083a101441e88390f1e21bc3c480391cb611b422c40398aaa0acc72985150a2600e49e383b91cd2157441440398566394c73183cb0072042423482b31ca61504b3f85b1099a04a4b4c8e6907ae379201cc5150a2615741e08039007a47746f243cb8a22143c1e58de52d3205ec27f86fd2c390f2e29a85150a260f5c01e8e69078218a42b38e591c410ace9cf8481056614ec29e8535079610dc267849c877f0efc2f4844b245204cca158594890f061c724445fa566397a1dfc62d0e3e17a21bfc6212a7d0cc695983731cad0aceb0e939e83b34acc1b98e5705d2102c1b992b31be6076472f844308e2396c08a85110a26143c72481810aaa0acc71382470c362f6c5eb96b90902117cc4541d983b220f4b4483751c4d07666f981d900ea1454288888b066221041df852d1c92151415a866b27e6397a198c33106eb1554318943c86631f6471385110f1e5ad472d8e4903020ad41bf82470c3638c48e28555090e0cc42f485eb276a18b41f886a119f10ace9d4875683b30acc6ff85490c522a84646953f0b6607646fc42b386ea0acc73d86290a922a84646953f0b66076473b437588e639a47318e5f0a9218a42b587910d763234a9f820a856701d473486290a92145428893bf154254fc37e85a70b665af41df86a506ea20f471c888b056614a2245c0fb0681102e07b840a890f144428797ce881718c4205808d0b8a50442f4873d0a2206d40df87350a1e52ec6e591b31361102e31893cf0bd202dc60d828287371454287843b17890ba68df8e7085c70ba4171814486935ff486540cf819e21d2127c3f90895028617a960122c61a6441b408b81160c74337408bb15629c202bc0f900ae03dc04580a11d2a093c76280c708161102127c09d27524ab42aa8e05091502860458057013a0bd40638a09071a0284127821b001a477a127c5773071028602b824f220a022c17a81a101ee07cc220838d01da46fcbe48a25087a)))) (q (q (ReplayFast.packedGroup 6 0xc1492b428d962e09843be86992b2609841ed8b1304622c544e3828d29b621f43d2887b0f72098458b86990ede01749738c4522fe2aec0dd8b0b0c1a084c7d48ac90c360f5c58c96490a9e082a130caf3138e2eb4589423184622c2c21d8b1708361074130823116161804589809d124e07bc21085252e5a0ec43998b1909a209cc30d8ec31576103c061910700761e7c0de9197253e2b8a210c261013a249c43e87a5086e0392118c23104c30274493805d138d08c64e38b170836107404e8927162607bc8bf879f232e108456b86990f461ee406282730c362aec2fd82612602083411882f115c604e47458fa91591108604e89272cb6108220ec41b162e0c8c56b89c702760274493805d05ea2c4c9b287bb0f4a107458082cd086f030c210c2731575107604e892708362c5c4e3805d06462b5c09d82f516264d943dd87a503de45fc20e441b96262bcc21f841b161618045798b13162e4a6494d91cf08421bdc34c82ff15ad10865898af325362c5c30d836706be2c6498d8ac8883b10ec585403ba45a177c2f0853b0076615a20dc09d124e03145898af30ee658c2207d61b079d102eb878b0c880f173496e4405962e0c7430898330fa9100e716836d236a4daa1f6c137292e3fca1edc0c7124d0f5e58a8b132c8a21f444188971046628cb308af307b60f5c4e343db962a1d8cc1982f50646271c56b805d29d10f5e58a8b132c8a220c411966115e621f444b98a30afa1e9443d88610f7217340f395bb0e7660cc2c5805d188a1df458081bb1bd205545878b0d08e21bf49a890f52b350f2e3b696c68783391c6ed8acc877f4cbc0d0410982120eee3be977a87731dbc2c081b911810ebe08f8123141d097608f8121158d06fe352861101b60ebc12e85a3037e47621d7c6a50c22036c1d783b90aaa09f41ab83bb03420f9cc1e43bb8d9209fc70092e123b10ee606d83af069e3b0a1d7c61101b6112c2c480db075e017418e845107ee3b7a1d7c61101b609f41d783e306e61cb21d7c5c52b7e27b430880db05061da453b80c50bea4c9c4e784512a061a9430880db27c604221d4cbe125362e921d2c485093d0e7e2b4809d2b5d0e6e50889d90b9e28721bdcee908b900c68e08635000600c4bf6911f013a1d643bd806b311e0512018c031222e4b3c88a4349863e52c21a1c7f307610cce31381d685d3075cb3f85bc80d3252449a806912890b76377834304ce075a163c76b00ba0c7496442bb8d6a09f2029c0f907f603ec076843d00a6217c0e942b393c60264480419b8ab2070432482c10d05065616382f081d34434b22403d8e361c542a8803d005b00b4390963c805b18c4321872103820acc0cd8195005a0aec074847b0f661d1c64686a285770acc92386312a66112a159c0f70c6215443908f030e360a0c3ac81f5230a61a413e423584ce558a0ecc3270426284a0e0c6790cee08120dfc7150e36187c35540018002221a0dac001038106b633a867d1c79051e232939908c5041e08382dc809b013410d4109a3b2129a051cb6313c62eec5cc830d253101ae9e1857480d31dac48081eb02760c24035880310f61484034894b0146186c921893e814707d4b41894309a624fa034c68d00d101d615d82d680d71dac0f5893900d624e440e963a80d70c2409d87b90ffe22cca4f81571266045411a4069a81e24fa02dc05b1ad22c1427b8d5680b76114bdf8d5c80870d24863403b8e2a00ea01cc74b013a504c05b853127da131c36f85c91d0209bc0168f02801316d4b9f91c6800300248b98000801315640044035a16a2eea00fd3692a8e450a000c001008600241ea83a88003010c1ea80350012016c731801f1cd2152c31a8e591c42000472b806b10721e241f6950f1ca50006731863500120f5439e81b5037e1cd47248187007239b421080008073152c2da803927661b0446587150709019e31495dc803f016c7318043006a1cf40da81bf0e6a007c73684211c92061c000c709049a019c439886f0f3a224c0008c390a4d007e02d8e6300860f5401a80090aa201a46f2801f07ae394c80f8e57083a1014420883d0c621e7443780752722389c7058e4880eb144428786fd090e13fa034c8130085016e004805b1cda1544390807510b21f5caa585b300d2397a03ac05b0c6239b2034c721080219fa02dc0350086016c03a809d07aa00240518de51c0e01a471c8e210c6a088473440a380120f540518e690c4a18cc1ce8e5f0cd214e494540a387ae397cb4b8e5280eb184428a8e570796101c2d48827112218d473485431c9209342eb405b8086016c1ea844280b7010c01a80090a2a1444287810901b6051c72b83cb00ea101c2d488f714da21043ce80f91bca007c02d80a32d9e045c8d78e08828f0f5400484331cbe129c20087172ec104269368043806a002402191bf028e04240ec82b307360fdc24d83f51bca39a41128e390ab2000c0c8975f25c206b4ad342b3806a051c17482b308910ba601a8043237e051c0ec85110a1e14546d1816d28a9076670485150a1e0ba40ec8b1c85d3143c17481d916250ba621e850f03b224ac124c09b0c3504260a380350a26143c0848b312caa10f46c48099135d04260a391bf02121444289850f1b8a5954280843b1b1237242f496931b8d04268df80430212398a0a3c5130a1e35840a3850f237e) (ReplayFast.packedGroup 6 0x1c7c03e80e70012579c39080bb0b0e4fac959809d015a4ea41c68a252cfa1a542208279019a012c137844f043655cc763403d8c1e0f6438c871f00fa00f4073809d0562128a073c09d0f8100f603e809d0e3e1c64390803d0f821b6a01ec03d0b6a027403e871f07e216c429c80092bce0e3435096dd2782068201ec55500fa027400495e70e3e1c641d580e72bce0024390803c81cf5d2c1c6407d813a093c00495e727521c7c38c872107c60fd421e8d5f00fa537caa280bb1c1e477c0c28011079101f604e8009015a579c2dd84a100fa1a842c38ad080fb039c15085f500f9019e72381b0807b161c05d403582660a4c097987680131814004803501ee106a004c0092a065b5a004d1bf006a3d1c31883ad016e505400491e108d212dc242847a801318c464695730a0a1554017800902e900d607f8721007a18c438f8067006a59f4087842b2bce171428285bb02fe0a4c10e83eb2bc61e6c24184b70992161c2f783a1250240fa0bfc7190a0a1c7c0998df7224e4fac21e8129286e00ccc48410f8e421c7c03380352cfa023431883ad02fe043a159d5e3043905febbd821d07d6383caf1811128a9043e318872123b2112a01ac0350e421404a818631237e0a0c1d68463043a383caf1403580ce1c8425095450c620eb42688035026605fc7d09537021d05fe099829302fe06041e087e3083905fe8df906081ff019c38f87212ef500d621b924f20c21c8403384a1086e0454aa2863109a203fc079843f0c3600d40bf83b110f61ee45bd82b2887f10fc118809b12562484a8e88fe887f025c04f899b133e24344ce813d20f503fe92793a901fe091c80944378e4206148df84672bc60874079442ba3b2115a210c09b2d01107611895cf0c35106e8df8f4680cf18ac03343a18266391c149406780ce0fd412740678e3e1c641c28066807b18141ea84a707aa00f41ea871907420f3c30243a1873e50a201ec721007a1b6a07fc41b0e4202741d680ff07b21a5c3ba87190e9e32349d496f3019a09bc10e85750bb2003400b864d0742213a20dc721013a0eb407f87750e321d3caf38440881f54bc0998292856317a434c856d2a890abe15882af1f7d00260178008880b4f0c37a86f10b2d0f86bc99072875f15bc2a7859c86ff2b3c09981b085df1b3435d82e885db03bc94642eb879e1682171d891285e4f3205dc0bb2ae10446088952c8543582428693ab2b96039a13fc3950f01044e1f081fa82170f9c0d040d5b0be0352015c3df021651b4089802b1c0216cc2f4959f018e61bc1974113805609fc063953707be567c2aa824f1426042c927911d043a003408994870ad900ae01581a0849f093c07c834f0341093e2248e1b054215542f3837f0b6a093c36490e301ae09f2127c6db049e0682150ce1b23b1044e0c2846f0226566432984670c3a47ac15042cb89da13cc54042c383de468a149d1bf1f39097678b81ab046108ee0fa932a833304cc7df4195836a1c020a4c20f10ea1cec16b412f84ba0ebc4e240d59e2e08c2068cbc913ca0c6c5cd402581a20bd4b718635004a45a48e1814505ce55c4929948c804b46fc17a93a505ea5b8c13c80d1057e009414982c10c6a02748fe82e70426523417a96e304f2180c0d580d50c5e155426340d585ea5b8cb00802d01aa1b740978a3681ab0bd4b7182790c0603542a086370b5d03560d5802d0c6e075c25c91bc804b034414882c1057e0bd4b718635005a00bc8df917304f2477c299860301aa3864137802505ce0b941089209291a175403f97f12c02393494e8869146d034617a80d1013a04ac8e0911f0595034617a91490c6a0344baf8033235e071404e91bf08b60b8c6c340d185ea45249ce84a081971dcc6a3402d85ea540c01680ad015e032c21586991411032e17a802d038202b4057950301775514504403b817661e401d8c52817718ac7ee40afa63618acb0240ad85ea540c02b8282807b1dd4bbd403983821caa016c02d05ea140420284d12a0600f49de96012fe23f6c0e5809b076221f43d280e100aa0684253943b094100b6056803d080a0bd4a81802d04f20a0c3bb860303ae1ba401c872b033619f41768213017500e601687770c06075ca818cbd032a084c01c90fe805b4c240169620815b0bd49c2403d85ea540cab8840505ea02b401e80af0196161c17394aa819707cca8194612c42102c98e81ab025a4c4a057c09d015a0bd4a8193eb2752284a056c40505ea540c0a480cb22921284056823b05da5024175869f0d36506cbaf95b101a209e2056c199015e02b4327847a84770bd4a8182ee81970bd420281492a065c0c14880cb04760b0c1728e8f05df3f8cbf842c3880a0bd40a48291019608ec17882bf2ebd08ee1608c528197066405780ad263a193c065414983e6540ca30872b261255dc0a482f105de0b0c0d5823b263905260a497e68817003400a823b2581101617a950307190f6e1e180d70c1a192a1ebc4e914d10a363db87bb23221e9491f4261863a1a3487b813b041e5352118c9c71626098449382c704610986118809d162a271c35282611626526c43d88b3080a52da130c9c70462228c43f949b162508c64e3826105ea2c4cad28231162a2c4c1308b1706462b5c09d82f5064a1dbc205938e84c3098458b87e3124e2c4c1188b15138e0a3456b813b0ede)) (q (ReplayFast.packedGroup 6 0x107406e82d284570c4430d8be117a23a345d282a302660474207822b06462dfc09d829724861ed41bf87310ffa0b5471f82b884570a8c2078bd117ce198471f817483c7186c5f484f7174a1d9c56f81e317221b9490f87c727121c3c08a822b16d514465bf8b6b297e2e42287d32926f6148217fcba509062dacada8adf05fe07344f7831b06022f9c7d38b7e85ff539c17f8b7e88b359445b58a9f04b62dfa21fc31113dd1076025809717790b5e112822305ad0abe20e843f08b10a9e15782a683ff4d440ff8fae88574d7421540df80ba037a27fd1c322d239f40a244fd937e054a0d3c1f502da4c3c83281a6831f13c42fc8097031d13ee340905a899f113488444cd80123b8443385928993000c19744c7a7d23bda261c05d01c112e6134940a896b1124afe844a89674d8c251d2070a41127615c82ad03610aa61548fbf03620aac7cc42a98552411c15a905a85530aa485244938ef24602243ce430c09106eae8955685cb00948df82251d3d03c6126954e804b02748e080031ea65b8c0129249005e02d403c946b0eb204ac88f91731f221cac0c2853104360b9435c4025a49246fc04e802f016a01e403f8f530eb251ac8e080032dc604ac88f91731f2214c4078821b2dc200940c282e50d7241b46f7934108365c644d14025a382000c04e812b005e02d403c8f532dc651ac7c880f10342447c3ac91730a62086cb70802489070d841af861a87571dd41d54385870a4b82240c30929790b763bc82dc84ef5eec13b446f8e8211ba157c2af1f1d021e2d7808681df03bc8ca41d1839e0742056c09d015911ee00383be810b073c042446383aa118a175c3f505d511ce3bc90d288c32a740eb417182e21182238c1cf0df50e9e04c94b8851f0a3c1d3446f8e9a1d42236c7751c3d11962d78f0c86ab1ab41aa408583860212231c1c50d89117e71d821c88b71eb40c24459b002256221fc43f083911460258949013e24ba21fc04b013e24ca215cf23177d0f5ec2c92a48783401c99b81b92cca21e2121c26704861bac0eb418b8eca55b20abc87b10f21ee48c88157036e062a0a7c4eb20ce053c1d841bfacea59e20b9c7652705041e0838a7302e6292c21583c102e606fc52543c1820e29cc1eb8a6c82e729b40838a7302e629bc4f180c7121a0f0451d835b265a29a21e0ca6d020e29cc1eb89e314da041c539817314de031c48692bd04620f04b518285087e27ec0fa81ef0b9a4934402880b0f9221ec50887390bea1ffcb288e8b2b36299c5388a2701ae1a9c8d281390d790f064f18a6d020e29cc0b98a6f018e243495e823103de17345358a8f0dc62014acd8a112ca20f04538443f93c629b40838a7302e629bc063890d0b9a17dc8db88b52a3208bc51d944b151d10de1b881e509e217343e48739246d041e4f18107149605cc5378a6914da595c912802d046106fe90a8a6c820f041c00181bf0cae29b40b98a6f2bce243408386790d5229c20dfd5030ef205cc53795e7301624340df80e701fe5bd453843cdac8a21ec43e88b3112e1fa2083c107255a494c3954107a38210fc21b87791422278c268845107260f341b58353046228ec37793252476041c0eb43cd886e278c8e091c3255a494c101800f089e0f32228c77902e629bc59795e714da08c4486836b0d1d113e3bc8c37190a1c9221fd2ad24a6550a21bc9e31422292c1af929b14d905ce21b841b04e6278c0b986312386470421f41738836278c139844f086e28443bf835306d628ec11886ef269205dc31185e10bbe05ca227ca73086e284420d827313c60db48e191c1255a10fe90083cc825f0db4097443794d229b420d809d121a10dc5389651064a08c4b9d84eb13c6025c0578a730a163d5221bca6d083602744868437063e289c8bb8a5d08ba21dc8cb8273087627ecb2d8a6682ef05dc0cd9324886f29b43b5841b0efe02744868b2f13c608c413984eb012e575c4fd441b94da292c534841b14e613a490a842b86ce278a20dd2ef0c6a43b20b9d2df268605cc37780190f7d033e10780ce87b352d4aaa8a1d061e2a5a1e0c65d14d107fe561982b2b0107f6b6281fd03fd0eb6bcb9112875719dc505438583821a121abc13303e61e62158cd691bb6344a150c6030bfe1804c0b958284bb003c00a8e611ccd020e71185bd01065a740e9424f8a9e0e142ce419f846204cc0cf81b0849329b418b8d1c80574f0c39340099e5e002470782928013106c7978631005600241b990fd022a0972004cf2f001222da015c1fb0ab600aa0acc76502b20c44aa8861b0492031c0cc81eb049e0c8c4a4858d1d5624fa127c3d508a61d940cc8605290a529c10696e3128e52642c5932110f509260ac80c706221d940cc8935027651cc49f417f813a049a0acc76505460564b43819882b30a8cb43817f03d6536c43d87b92cae5fccbf1815882ff05fc5d2809d127105fea8a817e83331fcc9c1417f927e02745e84175aa5e0662097d201247247049568007115d043e39d86128217515ca4040e78732071c073827d021e47642a885e70c1a16d439687db0215043e13e80e70ef2043c2db85b530c25032087c27d0ef2043c2a88d50821f03fc3bc85552b9903fe073844b0732071c2a4827d0c1a0d5cabd40e7818e1122066c1ab1d2608c205dc1c503aa43fc3ca404b8132092201ec03d0e32) (q (ReplayFast.packedGroup 6 0xea06dc0af1a92205468b80db05ea098404e8273237e26640a98d7f00c2030c558879f0f4a465c43e810700da52640a287332de109866c080af1a9235fc3b7858b01b6205468b8bb9020e619421f81eb293231a4a2e88792ca2107439c888d04621c446c240db820e205468b80db018e266206dc0af102a345c6a4806301b6079c13082730c4e054c88387a30f4a1ee443e8d7f15a611748998d851b0632bc0e08aaa84c302bc22541e9862e041a057c455004207a422a80af17720984083828d1332017415191c1237e448c6f88ce906a63b9222ac0af30ca07a45dc8261020e0a344cc805d1afe0a8ca818d850eca51046bd91690342126c92995211dc50a3606381e884c30a8c11887e502661fc2057c0af03d308741418107043a266402e8d17062e07a46bf917110421e9c21d8454815f2ee4634810708b21de420e809d04e626640a98d7f04c232bc18f8e8b2a0a02bc7658ce9046203cc6c18359063a3d12130c05d04c20a34259441d883a35fc08380db058e360c251d65105fe57fa22ccbb918d2041c6c284591b0235fc2518999058e4af4259cd832ca208c2251cc171b02041c6bf81eb1b0649f421e8d6e88b309cc0a9809d1332030c083805d0efe18446c28c6911e623d46bf84591b0609846578e8b2a0a33a40c7823088b3594411881ff0d0e44347f84455933245fc6b7443f9afe360c08382c7083b08744cc43bb931e018c030890e839f073c97d40478776011c7ad440fa01e091c7a143d186da2cea0bac10b02e90f061e890f88777011c3f5431b8ab20b04a31431587260cf2180c0c50bea0b0a17fc3250cf203fc07383bb2da1063e0f093372326063a169c4f1078103260a6951701924822156c9ab121e0c6c4c2428d860a5632138c05d06d64d3408e828c828709c44cb80c7028509c61638d688457448c6f841439ad22994ba38d1281ab128c35740a78b7e44da015c34f013a00ac21e8ab3014e17a42b695e70d6e035203ec49b0db500ae04e85e9069e01f40a1822b0eea00aa115c43d013a17a41a795e700fa035604e85c50aaa49242af91bf0bce06ac2da85bb01aa52cc0e594f1194503560d580d48287050c04e8754836b031c197414387ea2aca092c09d14ae2bec08e8c56807b588401e8c5281bb050c5de812517a213d40bd80dd17b227bc09e8be105fe06d41158b6b0622524420787b506461ff41388b7f2ab22d52115c1b5177a04945e884f502f62f8417f8c17028506d65f08bbd024a2f4427a89ef023e077c0bd8947083a0ec443c887d23221e948c182d282872ef40928bd109ea27bc08f81df01ba2f6409e8be72c4e2e945f098970a42490cab0887905ea0c245b5919116fe3a2c5c88161243e0b4c5f495e7128d04964f780dd17b2186c0928be704562e94b288b6b036a2fa401681c11836540c5f08bdd06462dfc5e8813d2922456c0a141b58c3604945f3822b174a59445b589ef062227bc30d812517ce08ac5d2965116d62f4409081b501ba2f64a3a8be0836b06d45de422bb0962ef45f083011bb506d62798bd0824b186c5f080dd17b21a2c4f7813d03d61dac0928be9036a2dfc1158ba50ef254145b593e117a108ae0928be9005a2ef44f780dd17b258ec6ed881d09aa21845ee84cf26fd06d64f781b5174a58ec40e87b90ffe22cc11541b5824a2fa4016876b13de07ac5de80dd17b204f492e8bdd09aa41f4259850f022a195c14282ad030a2daa092c76b13de07ac06e8bd9177a04f4ab784ed10f622cc0928b6b036a2dfc184850f20fa0c5425941b593de2ef4ab78883104658ec5d280dd17b21dac43d88b3024a2dac43094dd076621dc43284ed03d604f4745950517221d141bc843f17ba5da495b8165178e0ff4b7d81b4887f03745ec89ef0ed62ef4ab7887b116604945b58883104658ec5d295050e820c7c43094dd07664dfc22686a5234250bcb61831d0c090bfe5d2921505fe376a1d4c4f92395037606e89ee83c755fcaa640dd81ba251c0f18be7058e2f8206ec0dd018e2e92180c4e717a108ae9c682c504464dda06ec387045603720f1c0dd03c6031c115cba517c2015c94c41e397c2078c5d881eb01ba251c5d68ba52ca22dac0ac843f17d21fcc0e08c1b07622f742698bd083c7078c24d847a83c72f4434b8be103c61d043ba877d17d22e941d4929906c60d4417a83010a21078e5f0849b0d2e07ac06e8de90daa0bd40e0929917d22e9422c92412e59037630d80dd17d208ac5d281e316fe0c041bb8bd083c711545f380dd17d2186c1158ba5255e206c4468819100e20843e28adf17a2078c9eb837e88ab03745f4861b04562e94ab48bd084572f845e8861b01ba2fa427881df0ff6047c43d88790f72216c8c8921f172208ac5b590f102b22a7ca958be717622dfc226849b228508ae30d811f1d162dfc182829681bb186c0ef822b16d6037422a87750cf2144c5d283252eca1b645f0894709362f4422984eb2a7639441d8451396d62f845e88dd1217a0bd41808b9129fe2dfa22acbe117ce08ac5b5861b17a2047cbb3887b11061ee4411963b174a083c5bf831f2bce5c744a3420f86120a5a06ec61b0d421a5c5bf8be702760c2406e8ba508aa20743dc88cf17a103763508b7f0d2e2f9c184813b0c36077c5de8bd1170a047c46791f90f6e1eec10791910f4a2d54138894700ba) (ReplayFast.packedGroup 6 0x407087a711461e848c88b27064a042494384d101e636f433c80ff0e5503ce2e695e48157057c005921b004e00040558dbd0b9a02dc04940ab864a0c22049c1ff0a1617a47ba400b804e0c94005809300aa0eec24d81a0812700040c7964510fa1e940af80f301c1002e0c78387107e057c084800100165cbc0a9400b831e00043b7802705460e1c41f815f02121df412c800b0c362f2c13f88e511c604f4b229441081221ec43b887d060a2f0c3dc88070f4a2de4306815501ca0384745874f0236045c0dc80bf018206045c686e10f1a1e2c19a83370fea1f4c145852d0465002e013818f00021dbc1518387107e057c084877d0156235c46c8b2300ba04f4b229441081221ec43b887d060a2c6c3dc8861100e1e9456c860d02aa03940708e8b0e9e06e405f80c101262b9c370800b27ee11f407e873b066a03c4add40ab831e0e1c41f800101d24942013c18f070e20fc0af8001004e02ac0ca8acb164604f4b22887b0f7201747d4419582be0e1c41f8109031e02ac00081952c8a21f43d292512a5d06560008387107e591443d887d0f721e94095cc450376500a055c133070e02ac41f402782be04cc1c3883f004e02ae5938c7d023a06c41b58bce804f063c1c3883f02be04243be80010ede009c565805d30ca0664581849b0156054c3e18b1b018a0c04930857d09a237a41a79351078e1ca2055c77d0156030c2fb805d09520b0c581857d1bd102ae191921715b1009e013818f00021dbc0af8387107e017409582f5069e066498580ab023a025c62f8cd3078e4b92095c387107e063c0af802700ba00043b7812b0156047404b92cb19a6317c26883c701ce46e2095c387107e0174000876f0255009e0af8133031e0e1c41f8001032a4af40138c83304e06c20cacb67039e2f520c7c93f02be24a44d3818f135a10dc000418f831e1bbc0ca82ff285906560af892902661fbc4ae81b106d624fa0c7c15f125225e425181330fde0b444ae415f831e0004b28895d127e1df4397825b069e06544d6836d0b9a057c02a83ec832b25a44ae81c1283e1cfc0ca8978831f0e1c41f8001031e1cbc17a834f041613440d380390f9d082e02e876f24c206ec968419581b60d4c14385cf2091063eb288c7d070e20fc3be8001179e01740c781c12a060d3ca0f8cf501b60d4c2e7815e831f594463e8bcf00020e1c41f805d1b7a17341b6872f02bf0d3c0108eec804f2cb408e8c828003009c594800118fe2a0c1bf836b01b9000654187f7051a34bc4d4805d0002057c6e0820b1b7e009c5948db9031e195c240400182be37041058dbf004e2ca43fb89a911f23304541828d1a5e0c7c7458cf706ba058437280011b6245241428335101a21fc89e8db8800305841bc831d00ba1d840f0868b027a4ac4a388787298606543da858d0b06161432c80c1018a201c00083bd0b5a32420afc20b0fee2a0c1468d2f02be330409d87f71b7e0c744d4805d004e2ca40f080db259a55320afc31f02bd082e3fb89a9004e2ca40f08db90fda34bc19283811b8219e41058a8302be0bfc6ac8cc10e560c142688342870336e43fb89a9004e2ca41698bd0861319e41054027804e1fb46974027804e2f42181c0bd2b59063e1518a831b7e1fdc4d488f911f636e40c7913d19ee21ec74587b9198250741848297050a0c0a171c2d30a4504ae0f794991ca254e205ac4ed221d01fe3b284ed2679009e06d80272a060d3c3fb89a91b7207bc3bc809b230236d426a8a8300ba20040704027804e31fc3fb89a901b6026c6e097d706da095c3f087a70fee26a42618a82804f01fc2f4802680ff59446df87792a0a36e4541884b1981009e3fb89a901b6026c6e097d700fe3d641ad8cf71be24bfc0138a8300ba3a9a03fd7d72ca236fc0fa87f7025645d488f802f22e6000c24385c7016a14d4597948908c601fc3a082e30a050a364d4828d298e36e2146c9a900ba0c5c0dd8ed31b71057e10e828301ba08744d495031d162ca467b815f012e0d646dc95e101b5057e0af816129ce33da13fcde113cd09f6368827e84c317742ea424196922ebc4f0893b176a030c0f5925f2e5907e61c981f884532a8c377827484171f8c07393f51fae4f0a0e7c36f0481042691e829b2f5d03fe08480ff050504263ba827d021216dc1f885b50d2e36dc2234109850609f40e781090db5073e38a83aa833b112c002c1c10c6200143954113aeea621c85d86dd056a3b5c0309680800b18d40e087750886098400285310a721a54bcf8113038a0e4c13c849f0cf61cb41148498822718d40e0844304c2001429885392f3e189c01881130af211c48d381a28227070429885392f3e19ecb1140058c6a07043ba86310886098428080310c4e0a341c086d503ae01b4374800504f259441c9832304ba10fc9a2912326be068c23481cf02261d7406d83bb2ee900163ba86270c62110c14681d70dd218d40e0941f04c21b54036820b07021404018827301ae10740ce800504de090c007800304050016a10818505ea13448df8203001e00449a284690009107622180d70c6209cc03682f509a200c4313846f083a10fc2ee9421064257e40e9863f039e044c002c45508b20eec0028f611682108222cc5e52eea036a22ac4530bca570a21fc5730bb218fa20ec0d70d6a2abca5181d2851b070462942618382))))) (q (q (q (ReplayFast.packedGroup 6 0x31c01e91bf013a05c4052907682e3040c049809d02e253846ea417181260d7c0818053007a173c8344103818e6094063802b3046040c049836d0ba6413410e410381260db42e980c7013a040c52a8a5702e21ce4932417194aa13b42018663107d040e049836d018e00ac075d75b3045029e3898a808127031c015968700a6031c01e91bf0122024c84380f720e2134475e86632b850246015925280a7027404880dd05ea031c01e91bf01f2029c075844302060c2c02984311f123af2081c02b026d03ae01583d5026e014e053803d237e014c18540a7818e00ac04882f50c1203dc04e80dd007a46fc2be858b00a6448c929977c80a7029c063802b01220bd402985b927f610f420a800f0405014e07b803d237e3c84063802b064e027409382f5237e03e42688ecd087a0fec89a841300a615c40ec4091a37e00f404e809126ea0072048c0eb013a031c05280f5018e0274b068d330a3a21e4421888501ee50cc0f980a7018e00f401591bf01f203b40e981032d5e5dd4369832706160b7c048410387fa108a07ac09d018e029401e802b04ea03dc7ac809f05162bfa075c2f52c720872053c02b0369024e04e80dd018e172c75e403da55a00ae07c8093007a029c1a7802b27960682053c00301d6024c01e86790cfa029c8df80f92bce0684250917305820114124838d1e5e0a4c1ff90f901b6041c08f823081d70b2401e40c9a37e03dc08d91d5001100f6001809301f2068418484a7014e024c01e80f903420c241f1802b0e56040c0c2843d2bce602c2828741019200bc12480eb096e194c076848a81d712841f18e8f26d2514c1c69135001103260538505087a03e40d082070a6614d406480eb01ea55cca0a918905b26242064c0f90342024c18484a107c6579c124817100120e3407d840b019105c604980f903420c2421e85350a66029c28284a1226a48d4a2981711d1e03ec16c41038066040a124c09d01f2068490791bf01ba5fc419841a5a37e03dcaa941358b9e30c205dc5cb020d024e053809d0176024c06e8dd5166e2a441b881df018e34f43b391031042206c3e287dd026a10f46d293751b1e12c427c82550f2e372c117944b19f904d604e809301ba02ec6ea80a7166e0dc454881df018e34f43b39103103a1ee418b80f91aca018c09a82c519920c8476c4135813a2a446b28063062e029c59b81df01f2374c2d19099280a0f2c76f8657022a0d3c0d240938176029c04980c7209616ec07c809d0bd24dd409a8a55156a343403180f71d4d04d63b89103254a207c39c88972bca0c02049c0bb014e027421e9375018e03dc2dd904b066e024c12481350461024e825833926ea0d0c55a809286870f5cba484f916390ce66a08da92e92364a19bcba313da2f1418b838a826b3474afb8d728177031c09a8337014e02742dd828b086e0dc499b84f1066a21e49f88cdd0fba02ec68f936704aa1f2c69c428b8b7602741458afb0b9a08c49b797510bea21f457a8897087a5794578428b86ce0a2c90a4135814e031c09a833913aa2eb457f4135813a04d46a24339814e031c2dd8337013a5834292887d1106225c41192a90672344c05295e48673027421e8d29014a53c219bc0a70c360cdc19c80c717510ce64f983171bb613bc5e04337814e186c99b888310464abc0638b990c364cdc4418823255e21f444b81e5013a03749b785a50b9617d4af28b9b087a178a19ac835266e21e48c884f129c6092c40743019a9a2ebc6b4859b080d04d604e80dd026a0d9c90a84f1051713b41184135813a2cfc145971b1b2d02ee04e80a4814f03dc02b8003018e0cd4180833701f2068405383f5026a0274b858f4f1929029e00180f7018e015c19a8301066e03e48df809d014e04d4b858c95049a4182053c0f900060684253830100ae07cc8df809d0082611c1cf86cd246a0f3c1aa80a703a602ec159433781f2015c8df833705fe3b6a19bc0f9034246fc21e83f5305e44d41e0430180ae000c07b80c7066a03e40d091bf013a002406e8edb05fe0fd4c1790750b124d541808ebd0b9641da19ac0f90342027401593a9094e002418080dd05fe4fec3c8989c866357d49aa4287813a0a1a184c00306031dd49f58679013a00f4adc81d707ea1bbc24f80ed01f60c0494794a6860319147428184826b03e402b84cd210504c607d80ed020a04d205dc12d01da03dc221813101750bfe918806327f50a1e19c80dd050e5fd216cc33108d10b46891845e832f09fcc2d8225098d04c625381310a0607043ba91231d0a5dea098c197093e12241d284a706ea10e2081c1312252040c25042c385b20e4c1ca8650851b537cb3e86668517027406e8b3f06ca3512143d1a90b964a6c5d4427fa0e20dccc2f4267aefe112a119d32f000e060ca9185a28307001c13382330fc63b0c139818284cf1df40039185038a099cb77856f043200348904267800e08cc93987e30a9a44b483c4233800e0fd41df420b84ce1aca0d3c5c12e25065618682fb15a9063e151989e8303296c4ef84371385057eabc811f02422b3208dc0f721f1045e93981a081fb035cabd40f38e3a1a02055c3e10525009e18f845a80170e1c41f815f031e009c0058bcf243602ac6ab805f01c21e8c3dc80f319ea3a2c65f8305268d03ce1c3883f031e002c0138bcf0156355c02f815f2436) (ReplayFast.packedGroup 6 0x32c20440ed81e603269708752818f07ac0f7890a815b3bdc85690ce8127024c0d040a592ce58249d5850d0196443a049c09d2dc647ca048c01305010206b2082730f2604dc73e875c80c7004c2ea80b680af0e541c9835480a7417cacd403d9d1e1252015c4eb01b5004e063802b0026024402b8063007a0cbcbdc805318da36441af906b0cc2036a029c057012500f602b80132532014c048803d01021344395408180ae004c0318107013a363cb738819100e208440b802b18da2eec1af80530eea024401e91bf0102507c07b80ed19d60294b1f86ed1b164ae4a98822f089a0b4400440a58a02036c6c58121284a45b46c48cb1029a0292040c0570026018c083809d1b1e5b9c41087c5005631b45dd835f00a61dd4048803d046204740c697451b15015e048801300a6031c01e802b005a015c39584d101024854c11408184524fd2031c053018e00f401591bf0126087407b808101f2057c031821d0056024c07c815f010205fc8df803d00a6024407d80ed01ee031c3ba941f01920c9c34c80ad03a605a40b682430b7a1b742e8824d003902b60158093015a087407c815f01ee5d7a07cd1bf005600f40298091015a03ec07680f7018e0a4c7db9887064e0cbc2dc87750d3203e40e9814d093e10f4ba2841081f311949444081a37e00ac04980ad043a004c063809d01ba2da44f687712dce0484ba096c701023edc5f182ff027204f41f1947d17ad02b6015813081274a64009406789ce272a031c32f20e20024722811a80af004c02980c7005600b479596c9076a5c6c24183b506ca54f201cc4a50c09004e0768013018e34b45d1802b007200cc1ab4039813a031c69e8d1d0b9e00ac62a8a55024200f48df8fbc8027004c0838013018e277c04e8a570b9e20fc273948329ae17d443e8a4d112e10f4af28a488027031c01e802b013a004c62b8b5f00722b140998e4701ee3c7c6254039818e00ac0098c4f0072139c6254039818e00ac0098053015a2d7c0f5833f013a031c0158c570b9e04d4a788c4d087a162c624401383d6014c01e802b237e0274009805700c61dd434c809300ce07cc05681c101ee03b4a0f803909a246c443d87b9043a0484a48813903a6059c0b49543076e07443a481b105721a643ba8f61024e090c07ac24d081d019e03180530eea00ac01e80c700ce13440998e470e5208a40d840678126018c00981eb00a6031c01e802b236221ec42d806704520dac9fa8af70cae391c23c4067818e00ac0998066812707ac063809d012634e407a94d115f628fc26c919110f20ec207ac05300c61dd400980c7007a027405681c101da507c66e83530072134400081212a0204e4052c749036100e601e80530072018a049c05300c61dd401e86ed01260704bac4093813a031c01594d106fd018e02b8053018e00ac04e806307b2350ca4d887b10c2024c69c80a529a22bec90c8000814b031c04e81f3221205b4076844d03a64dfc0a68d348127031c04e80631a86526c43d88b300560f6402b8013012634d410480008127031c04e8d432a82024c07681f300560f6401e814d0d7a347c19780c88127031c015809d29a22bec092816280c7004c0f58053018e00aca6d88792322024c052806303d61dbc063802b04da296498540a583d6536c43c91910026014c063802b012603d421e80a52be23482052c0c70056029207ac0c700563424052c32f01e9024e01682cf2a1a0ed202bc01303d6031c015809d00ae0ca488080a5012603d6a6d887d112e00f48df80f90b9e3b8430b822301ee046c7f08e73001102966a194a11949024e0c98d2080af031c01583270026014c063803d0056027402b8605005a293c0998e471f92173c0fe4057802607ac02980c70056027402b802d05f606545278ca129b613ac43c9191299e07f202bc0530eea031c01e802b237e0e840f981c1283e03dc0768009046a0d5415981c10eea507c11a81050e9239849ed8c5308c2090c97c4013818e027406e876f00262dcc17d813b2fe64e3a009c09d024e031c0159687018e004c5cb809d01ba07aca6d887b0f9a5f8c1164013813a03740f594db10ee219402b869900a61dd43b780c7007a10f45cd8b990bea51742be80132f1615fc37686ef034a2e82009c74d0c0e182c1d580131bd6134424d8b9f0d22570a02bc09d01ba07ac063802b2a222e9c1368b97087a49f45cd40538126015c02980c7014a2e64052802b012603d45b4830d13d90296063802b0126608c05280f58056031c13a929a814b031c015809300a63dcc063802b04ea0274052837f14ad029605280c70056024c21b81810622316a052c0530461024e063802b012609d4029819e8127014c063809d01263dec07a817109a2040c6ed80a51a46347c82f9266820734740818d9282e303dc063809301f6014c01e8287035242840b68d8c8207376c6c7937507ad03d60498053018e2eeca648ed4812703ec07b809300a6031c015834d23ae13448a9917881d7041c5e081591775024e0758053018e00acb54809281d7031c015860881275e3c625836718e5014e01e802b237e02740298093101241dc0158093018e03ac62d8317144103ae081802b018e03d41b380ea81eb024c01580c70206315402b80f4820700ac06396868127014c01e8093020605c42e9836d20d105c6081809300a6)) (q (ReplayFast.packedGroup 6 0x131c06640418082123c02081a1014a18c482b4041808203e425383eb00ee60640a240778c6205746298005004a1ddc013980b005a3cbc90540418eee01040028025237e46bc71293b1028a003403b85650e2e06ac049861b27563c5a049c631237e0514c0c8005004a0274797896713a6025c037407785825742014c02908a101be31882e51ef25f4c06840298096027c18c8922800b00140148273237e13fc712848f028a19e4160841a80db1a843fc40299c7e001631a8004804f1ddc21d857e800b18c461b8777013a01b4002815d030a314c013806f034200a48f8918f1c264b041e4406f80060012013c0050c62314cb248c370eee0574036818507065d14acc806f0726009c0ea8e8e80df18c400287772e8a01b40c2959918a659241cc81c51d1d015e02e8162800b09cc27f800500ae18c4395806f2f7a46fc0368025040600442358081093e10ec05784e52ef9015e31897bd00de1ddcba2872b237e01b461b800504e65b3424f80810876054c63e8c4118f602bc4238c74800b015c318872b00de550c04e849b000a1eba02bc63100de314caa187772e8a09cc04e832b094205342538e8f08760f9406c805680df46fc03682730c6230dc012877700de550cbde86e90dd633542c884ff06560d242cf820300220edc7cb8f3316cd01be318872a80db1ddc318806d2c8e05743958c530252592474781c505ed01b6891809280c703bc0d0405b89b60cfa01ccea5049a3c4201ac6f92a9100c601c8035002600c44c08d0d00ee2e5c524802d00ba04da018c03905ea5b8c01c8611002600c402d893b0c362ebc4f088dd11b60c441718b611d162e1a02dc0310026016c582892500de1d9405a823080b700c401c801300b6264c4858335062225cc745895680b700c401c82d314c20c449288c610f3e3a2c139880719c64b8c6044031802600e417a8ec30c6200c448589c513c2299404b805b1d164f2c51c83990e5618d41ac806d038a071c03191ee80b70bd413984fe806300e417a831100623a2cc538c650d3218d42fe403180720c4418e8031187a339c4088ce4806300e4188831d002600c402d8bb510222eca02dc01300720c44018831d05ea3b0c0368b091ad2265c5708161012e016c50f406d8efe0bd431893cb2e8a09cc01d8d63181603ec5838445195100c603698a716c22b1c0df8f9b00620d6474e4039807200d400980b7130234345cb8131149201740b18d11000a04de6898765016a342205bc0b70072004cb7181370286129c8a1877f04e6189c1a495251a0e56620a1c06d0efe541431884a502be06fc0b3836d06a6050c0bb842c828735b40a18a6482cf1dfca8282730c6a39f47f6415f82be3b9a09bc137175d057e3188f09049a009475040b780720c8cb71403980ee00e419180310efe004c05b8453001209cc313874f19aa0cec83140b780ee00e4191801300da00c422b8e9a8073057c009807714c2264c02e8b0500721e8c3dc806d175e025c0b3831f016d059e009899314c2017458296ab18c25c5c1b581b7031102de05b8e9a82bf057c5838013124a07bc03789c502c73e7ca4d415f802601dc09b815f12162654a4d876b10f61ee43e6816302ce255c1b592190775059e009831f1f95058e00998752882255c4c896d3041a089a0afc137012e079403b815f00ba298c22e887d0f4a4bb413989f882bf025c0f2837b14c6053c6ad4137802624ec4f08bb308a64df203bc013006a2bc44c08a4900ba01dcaa68d0880ef00d45248af11a1a004c4c087a30f4a1ee443e93372936344c68886352f1a4d34624403580260e1c0b1803505ea04dc03b899314c22c1402e80390f4a207c1c4839106c25b941908c60826f058c6a681630026264c530805d283200d417a838702be0cbc63080051ad204dc9ca415f82c6004c4c98a6100ba506401a82f50642359c9fe813790421e9c070809b175d00d60b18387006a1a943b68feb0026264ca0c8a6125d6017409b964c80732c14aa68d4c806b058c009899302c6004c0f680351ace2984002831700ba35a4963876702bd00d60b18d670072058c1c380350c6a29845828c61062e56e46ab805b06ee0ac201ac2a3070e39bc01a4039870e1a647f586a10071058e94c8163070e004c17a8feb000a18d434c95b90bfa3fbc94d4163870e058c7f5929882c7004c3b98163070e1a6494c82f5304218d4a22929b093e0d44a7f83171471058e4cb81ed070e2994367805d2c9a057e1c8813783764b0a098c1e7149104960ce84a6823b3c747a581511d45046e992819b0e550416bb0840081f7298418e8d6681ef004c22540f387aa4ce4ab240d1a37e424a052c0f301f2029431a86270c6e5b8cab88a0923921d3a052c0a501f65b8c0688be317461db404e8055123a5fdc21d80f681a3029407d96e3013a034448e8fe70195034648e83f70876029407d96e300aa181401680d121d61022081c1ef18b245fa052c0f32dc6384c05294a701f60e32079c91d01970fdc30240a581f61284302802d123a03ec70996e3013a015421d80a5057a028404e93bd00aa072c065852501e621f415687a52c2503ce065852509ce21e4441910f111a208c4b8910301e6532c4c540a58a1a58246fd84e7014903ee48e859907ee4cd470e40f987ee2472079c9891a7e03cc69340f797462514b938bc481e7) (q (ReplayFast.packedGroup 6 0x3aac06d402b863e028c0b0820901f2540c0838231069a009c01581fd02fa0c742b040a3829a028c6c98d9701ee02fc6bc96f9020d02fe2ab8d99058e041a051c31f2a0608c405180f700db1de418f950307860f5c0d6806c8147041c02e80270146363c6ca934b1ae9028e02e8027014636446bb802b0281028e1638c711ae5020e77f8ea1083e3c2203ec1c10db500d63d1879f0ffe465c0a44023820e04c468e81ef056e008c0518d212c02058a011c2b7020e04c468e81ef004634548bf87a510fa526c69081311a3a07bca6d972d0762347c69184d103820f8437684de8047057468e8131020e10ec68f82c71a4201f460082b703de1cb41fe94db2dfa21ec43e8883037206ec06080bf0f721e94041815b02aa038468c97ff22c6008c0988d1d11de23c401380db1a4612b408c953b1a3608c4a2d803528ee4cb20aec2b707c60f9c1ef8ef481470adc08381311a3a07bc9398d09004e348c3b283d502e6102417a97ff22c621dc43e8d15237e1a6440387a501ca06e40618c0101ee051410980a30e5a0eb4147828519ae4d049c340a38ef61a642d786351b39020e0838131010606ec0628d15020e347468f876f056e4b448b1814d0aae03da041c7a9188a04c203ecd1d02625cc468f405f941a017c0518c5705f631c44b1808305f6028c62b805f141a031462287a7114617d43b186190b96312a02fcc4d02ba312c041834918aa13b40518c570b96014c32b82fb101615142be975110fa1e9443d88610f724dbc2f985f10e7628343b7805f11d223ac02e9111188a023c04a81bb01820674628849b00fa57f4193419d82aa517c23e405f9892028c62b858b141a0bec624805f1896028c62b802718b6172c30b889d10660f720aec963141a315416382fa81470574626843b0145057662582fb141a079c62a815d18b6062c43e87a5018a2fca0aec027141a0bec02e8c55141a258ca4d887d0f4a0bec0f3917e8147028c62440ff804e258a051cc5501460bec506938310fa1e9462582cd01460bec506805f01fe4e0c43d87b903764cec0168c5b016a2d7a07fc2fb158a391c1d340e38d1611fc0dd80e281471dac3b289630107009c62d403b83821dd439194eb08d9009e0e08027010600ec1f280ff29ee060c04e40838006009e013819d0382039c9fa83ed27860e4c70b83c718a61bac39587752e8a020c8e081c101ce57ec0e0819d01ce0fb4013800518a637acaa196472d720dca02dc05d038d009e0ce81c101ce4fd41e3944d07da4f0c17a8c531bd61cac26886ef2a861dd4ba2835d04f60274012802707d6016c051815d076221ec3dc834b01b60adc140434b8dba42ec15a9647310d0a067799775022a041c92a8d1882bb29540ae8d1d00ba5dd2051cddb06a20a04049977506be028a140c05d07160d2c1404351820e29041a5c34b0db9016e02d987306a20ddcbba805d301106760e0819d0eea0f5a1dcc09707710fc627f8126816b1d9405a43ed81ce3f5a1f2c0e72c6d03f630680fc869f195c24e401d869e00721f0c63122b90f6607391b88237039c08d42f381ce124a0efd27305e5055e0ef8156829f07940a743d781ce602a15bc2b702610f5602f8ad2866718dc19943d38fce19ca0f0c5cb14ad03a60f281e10561038e07480e285070374575809705050a3614684ca879f002c5ce43cb84fe41bc06d438d871a08c45df809703f9039e31880f70c6217a4318834f01ce02721dec5d304110eee083805d02510ed68da95b6875709ac04843a58d8615921d0c031065500a67b690e48027004c0144069802601a2092c0130249031e00980c6873f004cc5242678026099a0dfc013037d090600982408017004c0054109802604220fcc01303f1044e009811281ff004c07f419d802606721c8c01309690e36009845081cf004c07342af80260aba15dc01305750e2e00998a08707004cc16438180260eea1bfc013285102a600980a885e7004c179417d802605f21bcc0131f210dde00988a086eb004c698437380261f6a1b0c0130d250d7600993bc86af004c91e435180265a021a6c01325890d2600984e28687004c871429b80260a6a19fc0130eb10cee0098ec08673004c7ed40b1802602c219bc01308a50cd600996668663004caba43298026481218bc01323fd0c36009890e8613004c48b43018026254a17fc01312c90bee009895485cb004c4a842e38026257a168c01312050b26009893e858b004c4a542b3802624ca158c01312890ab600989008517004c4a44287802624d2141c01312f90a06009897a84eb004c49b426d802625fa12ac013120d0926009894c8487004c4bb42358026246a116c013136908a6009893a844f004c494421d802625a2106c01313650826009899c83fb004c4d041f38026256a0f6c01312c10766009896a83ab004c4d341cb802625020e3c01312b106de009891e836b004c48a41a5802624420cdc0131209065600989188327004c496418d802623fa0c4c013125d0606009892a82ff004c4b74177802626e20b8c01312d9059e00989ba82c3004c4cf415f802624220aec013130d054e00989308287004c2244137802625d2098c013130504a6009893c81f7004c4db40f98026268a077c01312250366ab383d2816f03441128092815f374406d409f8546494a04ec0130505024e8df8ee480ef) (ReplayFast.packedGroup 6 0x24a011c2730012001408380550776017407c812f038d004e083800905ea008c088802306ba041c00482f500260cbc94c815b18da0d8c0138d928027008c083800905ea0194190929900263644104843b24d600c2032c00900460d7408382f5065a009c94c8cb11092364a01dc10700120bd419a803b00ca008c039929902b6009c1b48d9280e70194011810700120bd4057838a80cb00ec0bd8009000a0c940cf848d06e20dac639403b801200ec00280030391011601286311e66000c900403b8992002201acd53087635e2004c03b000a002401a94ef004a184431a8273008a08c4aab886707e23a2c04080a2808b5b8c01d40418582418a01dc009006a008c083803b0222034a01dc03503d2008a01ac019004a18c401a90f90c6e00ec2a683eb180900ee3028035806a0894318803b003201042a683eb0051010631880408077006431881fb0076010631a830a8077089401ac00900320094318977503f60064318802500125dd41f580250c62020a009cd73041236440628319026d002693983f707de0064012863100265abc01a927308760fdc02a802501420022009c03504f2098c009927307ee0fbc00c8044802700d4939843b07ee0fe40528055004a008c118801300760d947a2815d091e58541c6401382ba0294118803524e60fe401286112c120b3c15e804104ee028c068801304423c92022c0250c625aba004c009007500d6139927307ee0094318803502ba032c0ed808b0eb64054745823d1e6500d6002927307de029400c80250c625a9200cc635006a006421d81fa806b006401a843b24e618040328145018e18dc06780f3008a18c4a4780252f0e42ac0a2861104f239cc12c967b0b5601cc96d87d11122585c99f91af27625d8c00880f1047e5d7cad44045806a006421d9273028a031c012978700ca0114b71861b030e02b2067c01908760194067800504e60cdc12040cf803210ec03293fb003210ec0814045806a006421d877f04e601140a440c78862006201ac003003218040aa84350ef60bd421d927300ca0094318816102c600141398393066e0d84ba7833d0126031c0758e9901ca033c1588b5316fa079c01a40cf82b2033c16240e5a7b227ccb6a810c819f0f540cc8b5917061cc4399813b019d031e5d7822916ea27845a480c7006b04ec061803501c9058e032801908760554193816185ea0c8c01883370676009c91897e91d7a0f545d192c706c606ec93d415b871220843d3929924f6476c10441558006006421d81fb0c6a49cc1d084312be5040e0188a2480772eec011812902062eda00cc01900065f3200cd1bf00324cbc890854f08f6051400782a10ade10641754019888646fc0b0814505424eb400c81a102aa5f34032802502b64e2c01d81632dc64684b1e84052fe20f2a0b1d1bf004a18c4308861b032e028a01dc631007601020add1bf02c2051415086372f9a01948c6815b0a16009c020415badc6056cbf8874f0881056e069833b00ba48c20aac637047d006600880193162081a032c06502aa056c0aed27307ee18d471286da82b705540ae408182b60022037c56f2242153c00782ee80cb01940408155004a0024318863500de49cc1fb8f3280df0094037960101360ce20aac08100ca009431891bf0042000c0038205040614cc0078415087610c421a97c90062525c1bc408180ca0094318877f0c4e18d4139815507260bdc8df8021000638fc1028e7d040614cc0078011082a10ec21897c9074200c479982730efe009431886bf0a320fa49a2952701020e04263415584e646fc0aa843b02ba058670e853303b610520aec065004a002431a815b804a18c403780b7048e09347678225206d0556939804529890196ba78273226a10ec8ea94350df2583c31b86351ce60ccc0aa815b0992158cc46806482b71afc2534155a4e653ba009c0132c060e320a4d7eb22a208520a0c4ef03c504de6c897110411030606080e481472384051413187920c7c1db412d874a09ba08cc6c72285045e33082b920b5044694c838a8203034c065c0cb24e5034e8df8eda819b0a8cb2340bfa866163a022c04501ed028e5dd8bc10252237c2918b88808b1dfc0368005022e011434c86d7093e0c6c8a4406d8c6a03da028c31f22920a44b69814d0d4207d4096804903a605a40b68051302a0e8a022c4a7022d00ae0159273017e03dc02286350ab60332015c045063e0534a8496d30d42125c86e80bf07c60fd49b480cd028600ac03680d303ea028a069c0e703fe142ca089596819b0c7c00296e303fe142c86740bf863e0682022c14d063e5424b6986a1008a5b8cb2881f507223a3c051c111068209a4093404581464374350814d092e011418f80e7017e050c036850b2822131c112827e817f028c86e86a1029a125c022857d063e452414880e70efe5b64a0881a11d1e0f0431383e8814715f418f86a101ee49cc1bf877f0342075c08084a6808b0c7c8a496d3020e00ac00282732dc65044b3987930462036c285811f057e0a4c11280cc8057041c0a6831f0d4200ac051814301ee01742ab83c32b4e125ca8b80db029a0c7ca8491491d16011415f8093017e07d459781110e8a068c0699160817f1bf41188eb919dd028e015831f22920a147458209026e041c0f580a32ca2036c9998230814707ac0fe817d063a)))) (q (q (ReplayFast.packedGroup 6 0x1dac0d7851c80bf450ca0b936880af048c27594c10d4a0a8c330817b02663efc34081e52ece21e48c8887b2376216c23b844d00ae16240bd80e7026e02740de8031252a141202bc66109d6079418980d480470bf4038401d803a008c5b3401d80ae008c00e80bf0566493444188230132017cb4397248133008c00e82b30132258c16389d881330264011861b003a015c3b7872f04b627641cf82f529d22d6a05fc01d09a2139c26980c1017e5aa2060c01d09ce0264118801d00be5674441882303e25aa402f802712c600b49fe40bf87b21bb46354099817e030400e81e500ae13ac8d888791086008c5b18b6f0132172c21440438292010a060c023056502fe05f80fe80b3016406040bf803a02fc02f8dd1017e1a94ab840bf817e00740f2805709d646c443d88b302f6008c3bc83d713b2195c70640bf804605ec00e84eb0d4a142c34082af2822042c7bb40818d1a0c1c2c497a480af0374011c02301ee0074040805712c6009c05f8aa901e1015e01180f7003a1a9407881ef2cd6015a011c15b0046173c0e3415b830e009c4b18023003a0b1c0ad4187aabe008e0c396a90045061e0db8617114621fc44e88b301ce008c268872b0cae009c4b18187003906de013858912c5061e35794db2b3a0bd40ee839900bd008e00e8187249a21f444b81b7004631cc01395b712c5061e00e8023030d06de00e80230272061e17f80272b66258a09cd24d013603b643c88430851008e00e876f086e173407681ef030e06dc92692792a32202c029887b10f221f497e835b0e7617d42f985f10a8a1ee43ff8843112e008c04d8428804708c44768bed187e008c0fa80d70d7a56dc09c89630e5e096c08382f518665c5c69582d4836f1bf4b544187803a1bf402f83672eb65e12076c01d038e13b421b81b70b9a54a489894832b8221ec43e888306021cec2fa85f70ffe225c41181f304920e3c06b805f03ea1af409c95b712c61cbc12d82d105ea0b9416b9512803b00ec5b4801d05ea03b417181e1191e077c3978a1b159a061c928837103c5077e0ef801c83c717343d087dd04ad078600e802703bf59ac50d401d83be03b407391c123862da401d9253000e080c00781e312c61624068801d0b9a0784be941e396d2470c01080ed05c6039c0138c8f1436173402e8efa83c3113c64741df8196034c171805d1435076e12c80648393385c1e44021804249ca0dfd4110a6d06e60cc94ba835b162432f41a7863a27d2050c0a1060a044a0cec195060a05fa067c083012e033a010c3f700424cbc98b80551c26040486482211ff5066601d8199006206720ccd5030ef207d40738c532a860664043c0872246068a0cfc0dd13e20f344f6419d81ce4c24aec82f30ef207d469b808703510666073877905e6314c2ed41978006525a0c9c2350b9a050a0c3d81105c505f6039812100010016002828282ef00141e74173800a0eaa0b8c005046505a6002826682cf001413e400b800a002a000c0050001058e002842a82c300141c840dd800a03720aec005049d056e002839a82b300141d74155800a077a0a4c00506e505160028342828700141844137800a290a097c0051405049e0028a788227001454b4111800a2cda086c0051991040e0028a9081f3001410640f7800a07b2079c005032503c60028a1c81db001464540eb800a2a22072c0051461036e00289d0819f00140bb40c9800a05c2063c00502cd02fe0028c92815f001467e40ad800a2c7a052c0051519028e0028dd281430014667409d800a295a048c005167d020e0028b3c810300146374073800a2a6202dc0051ba900d60028d048063001402d8143086200d40188717038203b4b5682ba80b70014018871d0286388c01a8435034e0704064805b00062cbc0484065800a049a01ac71d006a01940028003165e0272032c0350e3a1c5c28b821700b700142068142808b574410d403b800a027201ac71d03820324018c0050866050a012c00501ed006600281e114b5004e002814280130e7406480272cc5001601880092246132401286310032004c01a889f000a02fc2854031806200ec1f5801300320094318889f008a009ca194045803200c401d80250c62004c44f80090d7e0ccc24d96cd008a1dec02d839305ee163a02dc6310032004c0128009113e00c435f86270ef64d6436e802700061b2c17a88c706964a6402f4045ad9612aa01dc0450012004c018803b000600943188019006e1b2c85d9553037e49cc17a86dd02260aac8959738808b0064318802524e6004c01a97748077002493986cb003200943188325007600dcbba403b801200640128631037e00d436e90bb22465db201ac037001100c600980090032009431880372d5d008e5db836d18cd004e083800905ea004c0028023006a00c401d838b00ba07f499880da8077041c0098005004600d401880930042002201ac00905ea364c6cc80f90ed601742048199006900c60048107006200ec001805a8077002401881070006071c0328c6c8063041c151836d07762eec03281288047004c004803b0462041c1918325004600c4022807300ca31b41b68bba80e70024002802518e62f041a9822b19e1019600482f507aa1d94204806506da319c21d8c5c80cb2eac21d8bb6808b0084049403184e6002400280f90252071c022836d0f26) (q (ReplayFast.packedGroup 6 0x525c10d81850a7215dc1e49167082d01460108057034200ec0fa872f00be591c2af85310a66128487d80510099017e02b803b03ea540c8a74059808e1a9cbea80d080af00ec0fa806504d602e41ca819705c2021a02ac77d29f20722025d06522e600bc8e085311d16012cab98655016602c410d834700f21d34029c26f00c9012e8e0911f030a0a5405c8e8b22e614d4299802f009608ecb288b2f0e8201948ab82370baa052c250404b809605aca08404b8172068402581f505d9012e05c806280872fac1638be4805b3a2c00e40298d0205d200cc107005203740218073004e008c081800109ce026c01680db27e202740f780e702261dac2908019250621ec00e813711663a2c61b80e50cae0c1c038402d8002008c08181ef005a376c04e8779004e044c3b5852100320decad6887b003a06ec3ff88b32a0a039434680748087008c014810303de039c06e809b03160b4c27680b50ba601fc43c80db00aa02f406180c5108604bc09384270c1a0ff4396814902d200941e281a120063dc413090e08053010c02589ed00a6008c0148a93139e015c3b184f906e20ea445188c52545012e02580538086173c4f6404b8d4a008c014804b2822039c2c48f791c6a11ea014c03b00ca010c02f8a9505e62a2c073805900a6173c011809b0b1256dc8c588a314ee1e9c30680d701c20184530819901fa0524014405f80b2014c2e780230136010c02f95b711361f74446806714820d6c165837c80cf512c117825280bf016402985cf00be1384371816f0cba0ed4aae405f80862a2a02cc0431526010c029803b00b21d8c2e780230136594400e836d04ae1f7c46180a680b32a4c02bc0271529014e4f680438046010c04d88d111a60254047805f03de015c4f997ef0b96062c029936f101621ec43e85450e7617cc2f887ff0f4a00ec2c4805913e2594412d801d13b6620c32d813f2425015e02f802d0046010c04d8027033d010e03280130046015c02f806709a213b4273804303322a1a021c0d70c1a039c0a2804280cf173c0464057804607bc02b89f32fde172c076818a80af017c01181ef002600940dc819913d6135471b89d70e5a009c1d983c300ae27c202fc0230096019c2e585cf13e6186cb6d84ef2e66275c43c884300bd019e011804b00ce186c27780ed2e65019e011806709de04e2033c06700460236076924c80bf009c4f8805f07fa109202fc5cf0046012c012801303de1cb41d983c300af038c4f44023855a008c0c68143036a0d5c18684eb00ae041c09a80270b12065202bc023031a06d41568143086e08d2011c057004e08d40da802310f254a40834023911a1f7402b805f004e0ab40c98235004600741b681b504a208bca2582550dca59c4186405f80ae017c013823480bf017c37e81930559017e0778023003a017c331830c80bf06d426b86e302861dbc38588c510fe147202bc023003a06d40ca80190619008e0a18107036a1dbc15685cf061a139c02b82350046057cb2881950cba474c28e873910f22234aae405782861dbc013802d2f8e0652011c3672eb5006633086a5013200640118057089a119c02f808d014a03acb22887b116602a2052c6610032008c02b844d0d4a0264233805f26e102369b881a480bf0a8c152802d09f5015e011876b00ae017c0f780f12c8a147c88484d30149017e00c8661034a017c9ff815e80bf00640d2814300ae008c35284a101ce1dac33082a306264d8c45c88630ce202fc34080bb0469015e01186a50032026433082a310f622cc046805f034a0fcc17a80570661023600c866101d60c4c1f9405f80461a9400c84a10132045415180c100be294434580f70d0246fcb20405f8046006404c86610d4a035402bc4a1022a0a8ca818681237e5e8a011c01900ae198414d89cd0626498a00cc0570cc21a940468019031a036cb22887b10ee22cc422802313821a840a6936922860ecc2538e292b4e272200cc08d0d4a017c3528099022a0064046802d253203dc344868d007a288cbaf80b92a0503de0169447020d023600c808d01ee046cb81932481ef0064046802d089a026433082a301ee042c35480ff06e9042e016809d01ff58e408340f785e603fc0f780f7014a04dc269953118c6148207fc76b04aa03bc0b284d30dce18e425740f78cc2591443d885b017e134c23a408d8032026402b86610546063406d9645018221ec72388b300462704350808d1d66452406ac2f501531624357408d8ef21bbc0eb9731015213f200cc0570cc203fc078887910fa223444b801913aa036c386861a8033004c352866101320a8c07b80ff01e221ec459802301aa042c08b8eb3029a220c41181ef022a1dac1e1815b02da041c2738123104a023404e801900a502360b681f51be2074c0468302824705f40608a5b03ea074cb9880d7140d045e33080ff01e221ec45986a505461a0404c811520b6045c152812282b7198407f80f110f622cc01180d501ee1a94151868101320454acc9517022e0bd4091c7370d5e16240be410b894e058207fc23501fe21e444681072a0e0ab207fc23509d25ba207bc6a50ed6198402f80d505fa01c445c887f01e208d4274851c81e307bcb2294f500e503560cd80e5146a13a440289da817702ec87340c1861e0a2204cc09909ce041a05fc2f301de1aa405240998cc2) (ReplayFast.packedGroup 6 0x1b0c25082192fca005c32382d880a71b2c195405183f20a8c0b98279064e09a413182df0422074c264802702ce141c25e812c809f000c151813300060a8cab592531f2d013671f803b00060a8ca4b8323002a1cac0144005858609a413580048097099416d4047aca20072022c0372c81010e06e89ed13e249f44f24041804e142a01cc9ed05620c4402e80d2806b03740b78bd3179653f4164401b93e6010c162400380060072009c1ef0281001e000803a800b0e5418a40018002128401380130a16001c002800b0002004cba9801b064a04cc0a380371c75006e00280012ea6001c0c1877d29be18f43be91850386060c9e18345001644ac8df8e3a800f060c002802700161df40008013002a0fdc36586b7230a070c0e296ef000e141c26e962906365b7c1a2874d003604cc1e983e30af5006e00a91bf043e02aa003d44b2d465a84105974e800b00140138044800b001c000801309420a6c005806500ae006ca7a84e90eca21e48c8888d006a006400280f3015a00e4204400586e2001201ac5cd272653c412192bd15c9006e14d80350ede536c43e87a50082006c1ac8a4724a209b2020c15313aa49a459040358122031c01a84eb012e0d64ac7401b8ede13ac75a868f003221e4136811f2a350016a85811f243e0012003c01b008e001c05180f90016025c025801909ee0dc408f80de800f0fdc02585cd000e0fd4020404b808e006c03283f70096025c027801d00aa0132027c06507ee0dac00a805502e23d5a026c015000605c464a404b845a009c07d40478d4a011600084a08073006402e80f28037004c4e78013030204440008b3107ee0174a7e8b39003604040498325004e0f4400e401b8efa004c00a82f5060a5a6c56d40018026005424d801b0032000408881811672076c55f804518e2017458e81011f56035c02840018026126c00d80190072000404180f30ed608c404d84e7222100e6009849b003600640848039044e0624118858909ce04d201cc0130036039c00a964510fa1e94118941107ea026c2e78f2d1ef2088c070401b80320d5c24d80130036011c01c804b058e212c10e404b8ed6047c275852110f621f43dc88b3112e083c025831d0b1248640ab86b1049a043a025d71d019100e601c80a10002033c0a74047802a5b4c12f801c80731dbc01c8cc306526134a7440398ede047c2758eb510f61ee41dc819d052e05fa00dc49b07ee011c08f801b002a0dac00e96d300720c5cc248003020100e6032801506d60074b69837106b2039c0d3803902760a5c3da87bd0ffa22e48d28285010202bc02d82dd047230dc34e82168073076464b810d199a01742c4804b0dde1de40ae8038808f0d5c00a80011b7607543b4827100ba162400e94ed2da632fa00dc11f0036004c0238293224e419407390691e5e3d1404b91af089e013a023c39507260bdc0d8401b8936005417a94a7034e6122009c04700062cbc3a080592ca207d4009804d00a6006c0d481a303a612843368485011250c200dc04700062cbc3a19651002600540e6816b2f560bc429980850abe4fe400d4053809a011c0018b2f0e8a0054029404d808e0164ad08064808f016401ec01d03ea039c92982052c8e14cc29a804d2d722e542e1803d008d016602a8064802704940cc801300c9015e01280151f56475414e4055804a0154b2e8013853a004a02ac0b9006101460018393002a1c1c195404f877a03ea01cc0e70071006e153801a809b012c6f8400781ce00540038003003a0db47f9404181ce00547628fe4807b0d3c01e80f52092092c805403d869e3ce415a8f14806300840d0402f8082385a00ac02f01ce00f401885790092467c00a81491e6500f6b478031802a004c3968064805f00ec01781f5282100be03282690076012c8b985350a62447c8e0802f20ca00f4018807b016251840c29307097d00c683291c100ca09a413591730a62447c4338031009901164e7831d167100f6032826904d645cc298911f238200bc8328867067e519410d80318a36061200dc1850039005600a8e3f00a2006c032826b0076005407391af24a6447c9d882c1001a00440278031008a1de41cc84a12612597cbb581c50079011680b8044806300c4285404f965e06ac2c78743009d01462478014803700ec00a81c100ca09ac0738e730042123c8d79253223e38fc8df81052ca23cbc03b801903fe05447de811d049a06c200ac06504d6005423d806f02b1005601080570406000c10385332cba0144032826b0076039c7398f2f003646140e18059004e4f0c0358347002a005c02a8417030a142c1464059803202dc18e83d7071a039c57681631b86512c2848f74803700ec02b82030006597473980e71e5e011c10385330a62014403282690e860e5c02c821100366074893818480b300ec3bc8383072e59748df80e71ce6086c02680151c46105ca25808b037e616c3538aec80af5974028806504d209ac01d91bf004239cc006800f002200cc02b8395072e0e0c02c94970436061429c97770f5501660738f2f00ca00ec00c966b030a3a2c28d84c102f212ec02c80771c760ca202bc0330022003c006965d00ca09a4135803b01ce39cc00c80570426017c102853300c20b7c3618417072613140e9406180ca09ac797806b2cd5017e019800f030a080417382e880af))) (q (ReplayFast.packedGroup 5 0xec00381db0562000c3be8011030637a45a88023001604f41889472800f039c0018015000e00ec00480e70006060c002800d034201f471980cb05f22e0a006c03b001a060c07380050012037400183f7001600e40f7964510f621f43dc87a5001e0484095400d8012039c00180170026429c006401780da0012009c003066e0404188800f804e27ca004c0e7000600240078013002b3a240024013800606840c780ca801f039c0078007001300ec073800303060014397861b06de033400481b0802300ec00180e703060014397861b06de0cdc9398092800f000c0c7810100ba067a001c003000d003eb7f8004800f003c01280070061003e00783bf001e38d401d8183001f00c401d8011002a009ca81861b0026003c0344013803203743b7805d058e004c5df4015802a005c16280dd0516039c01181b30b9604a200bc021003200ec02e80d3001e217200ac011002a0b1401d80470c364cdc43c919109e203a401180250936002c0e5811f243e51d413a8305005a0a1a00ac0110076011c30d80e90032005401d80dd2c8a21f43d2887b0f72011c30d812b023e05da008c9ed00760084158805d01a60c1418e8b7d00222f8a00ac3870075003e00784a0802300bc00e400f80560072006c2a302a90026151952e800b009401080030546001401d800d2c8e02e46f8975f0012003c3658559070a00fcbd6832a801f002400280030546591c01d80b907265ae46f880150c2a170a004c00500060a8c0069647007602e42c781ab2d720e541c9949704b6128400781910012467c9b4400f801e09ac1ed8355003d003ea05864b2a8650ca006c0b9007600140018e3f05460e4c01b9647007a0fec12e800d072a0e4c1518df126be0054098829902325f0cb838034801b00dc1ca83930546525c915919f0af212e425f825b05be0b840e9803303a201142488034800b38fc01b803b00060a8cb238005002a0034191800b22ca1d72006c003000a00ec151800d2c8e0054003806505460e4c19582050406186c025853500220d5c7d5829f008630dc0e7801a801b448c00780411c7e000c002801500ca000c151803b07260cac01b83fb000a0814101804b0a6200347d580d8802b0aa400a82b920b60ad40fb8f7e802b024c1118fd91fe9003e00182a32c8e00dc00182a30076003c92998130015003e001803b072a0a8c01b92330546494c014981302de09145938227058e2caa002c00305460134027964700a2001400b82a905460144b23801703f2525c16f832300ca0054151826903a6080c06e861b001e00442c4847313e2073c5f54017800a0e540fc86cb0d02392c38b804900a6) (q (ReplayFast.packedGroup 1 0x5401d8007056203740018009058a540c30d800b05160c4c2c4842f0591002e0038009004e0b12004c00701ba000c004828b06263a2404f81ac8013) (ReplayFast.packedGroup 0 0xe7000200147448002800300ec0038025000200c2003c00301ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35479 : (runProg 6 (evenMask 217) (s35479,get4 s35479 0) p35479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h34 h44 h76 h82 h84 h86 h88 h94 h102 h104 h106 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35479 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3577,(R Z7389 u44 44),(R u1 Z4 1)⟩,⟨(R u82 Z910 82),(R (R Z4962 u76 76) u112 112),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1887,(R Z5455 u102 102),Z1887,Z1887⟩,⟨(R u127 Z2840 127),Z6096,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,Z7684,(R u65 Z232 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5038 u76 76) u106 106) u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2217,(R Z5570 u106 106),Z2217,Z2217⟩,⟨(R Z3014 u106 106),(R Z6656 u44 44),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4735 u76 76) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1400,(R Z5148 u102 102),Z1400,Z1400⟩,⟨Z2384,(R Z5704 u112 112),Z2384,Z2384⟩,⟨Z3189,Z6860,Z3189,Z3189⟩⟩,⟨⟨Z688,Z4849,Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5350 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u20 Z2654 20),(R (R Z5799 u102 102) u106 106),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨(R Z3316 u112 112),(R Z7057 u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,(R Z7444 u34 34),(R u1 Z37 1)⟩,⟨(R u20 Z979 20),(R Z4978 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1944,(R (R Z5490 u106 106) u112 112),Z1944,Z1944⟩,⟨(R u104 Z2888 104),(R Z6255 u34 34),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z268,Z3830,(R Z7728 u94 94),Z268⟩,⟨(R Z1287 u81 81),(R Z5075 u86 86),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5601 u106 106),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3063 127),(R Z6726 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z475,Z4755,Z475,Z475⟩,⟨Z1424,Z5171,Z1424,Z1424⟩,⟨(R Z2477 u44 44),(R Z5723 u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3220,Z6917,Z3220,Z3220⟩⟩,⟨⟨Z715,(R Z4874 u102 102),Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5368 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2697 u84 84),(R Z5824 u112 112),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3393,Z7117,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,Z7577,(R u65 Z115 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z4998 u76 76) u112 112),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u104 Z2075 104),(R Z5525 u106 106),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u49 Z2932 49),(R Z6474 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3875,(R Z7756 u34 34),(R u15 Z305 15)⟩,⟨(R u82 Z1323 82),Z5101,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2339,(R Z5635 u106 106),Z2339,Z2339⟩,⟨Z3108,(R Z6774 u44 44),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z525 15),(R Z4793 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1494 u94 94),Z5192,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z5749 u112 112),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3248 127),Z6968,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4908 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1791,(R (R Z5389 u86 86) u102 102),Z1791,Z1791⟩,⟨(R u113 Z2745 113),(R Z5851 u106 106),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3454,(R Z7147 u44 44),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3719,(R (R Z7633 u34 34) u94 94),(R u20 Z160 20)⟩,⟨(R Z1154 u24 24),(R (R Z5017 u76 76) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2122,(R Z5547 u112 112),Z2122,Z2122⟩,⟨Z2981,(R (R Z6552 u34 34) u44 44),Z2981,Z2981⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4279 u86 86) u102 102),(R Z7844 u44 44),(R (R Z376 u24 24) u40 40)⟩,⟨Z1376,Z5128,Z1376,Z1376⟩,⟨Z2356,Z5662,Z2356,Z2356⟩,⟨Z3124,Z6827,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),Z4823,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1512,(R Z5330 u86 86),Z1512,Z1512⟩,⟨(R u49 Z2596 49),(R Z5775 u112 112),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3265 63),(R Z6995 u34 34),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4942 u76 76) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1846,(R (R Z5412 u86 86) u112 112),Z1846,Z1846⟩,⟨Z2790,(R Z5988 u94 94),Z2790,Z2790⟩,⟨Z3533,(R Z7333 u34 34),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,Z7397,(R u1 Z15 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4966 u76 76),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1896,(R Z5469 u112 112),Z1896,Z1896⟩,⟨(R u127 Z2849 127),(R Z6131 u34 34),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,(R (R Z7688 u34 34) u94 94),(R u65 Z239 65)⟩,⟨Z1238,(R Z5044 u76 76),Z1238,Z1238⟩,⟨Z2224,Z5579,Z2224,Z2224⟩,⟨Z3018,(R Z6684 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),(R Z4740 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,Z5156,Z1404,Z1404⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5708 u102 102),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3197,(R Z6876 u44 44),Z3197,Z3197⟩⟩,⟨⟨Z692,Z4857,Z692,Z692⟩,⟨(R Z1627 u24 24),(R (R Z5354 u86 86) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u20 Z2665 20),(R (R Z5803 u102 102) u112 112),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3320,(R Z7071 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3644,(R Z7449 u34 34),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R Z4983 u76 76),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R (R Z1950 u34 34) u40 40),(R Z5503 u112 112),(R (R Z1950 u34 34) u40 40),(R (R Z1950 u34 34) u40 40)⟩,⟨(R u104 Z2897 104),(R Z6312 u34 34),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z272,Z3847,(R Z7733 u34 34),Z272⟩,⟨Z1294,(R (R Z5079 u86 86) u102 102),Z1294,Z1294⟩,⟨Z2295,(R Z5608 u102 102),Z2295,Z2295⟩,⟨(R Z3092 u44 44),Z6735,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z484,(R Z4761 u106 106),Z484,Z484⟩,⟨(R Z1443 u76 76),(R Z5175 u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2511 49),Z5731,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3227 u94 94),(R Z6927 u44 44),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4886 u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5372 u86 86),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2706 49),(R Z5834 u112 112),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3399,(R (R Z7123 u44 44) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R Z7586 u94 94),(R u65 Z126 65)⟩,⟨Z1085,(R Z5002 u76 76),Z1085,Z1085⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z5532,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u113 Z2947 113),(R (R Z6495 u34 34) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3880,(R (R Z7760 u34 34) u44 44),(R u79 Z328 79)⟩,⟨(R u82 Z1334 82),(R Z5106 u102 102),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2343,(R Z5647 u112 112),Z2343,Z2343⟩,⟨Z3112,(R Z6783 u34 34),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z555 79),(R Z4797 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R Z5317 u86 86),Z1499,Z1499⟩,⟨(R u113 Z2568 113),(R (R Z5754 u102 102) u106 106),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3252 127),(R Z6977 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4913 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,(R Z5395 u86 86),Z1808,Z1808⟩,⟨Z2761,(R Z5859 u112 112),Z2761,Z2761⟩,⟨Z3460,(R Z7165 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3739,(R Z7641 u94 94),(R Z190 u84 84)⟩,⟨(R u88 Z1161 88),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2134 u106 106),(R (R Z5552 u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2988,(R Z6559 u34 34),Z2988,Z2988⟩⟩,⟨⟨(R u88 Z382 88),Z4377,Z7849,(R u88 Z382 88)⟩,⟨Z1387,(R Z5134 u112 112),Z1387,Z1387⟩,⟨Z2360,(R (R Z5673 u102 102) u106 106),Z2360,Z2360⟩,⟨(R u127 Z3151 127),(R Z6835 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4831 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,(R (R Z5336 u86 86) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2621 113),(R Z5785 u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3269 63),(R Z6999 u34 34),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4946 u76 76) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1852,(R Z5416 u86 86),Z1852,Z1852⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6012 u44 44),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3539,(R (R Z7343 u34 34) u94 94),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3598,(R Z7423 u94 94),(R u65 Z21 65)⟩,⟨Z960,(R (R Z4970 u76 76) u102 102),Z960,Z960⟩,⟨(R Z1918 u102 102),(R (R Z5477 u102 102) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,Z6147,Z2859,Z2859⟩⟩,⟨⟨Z256,Z3810,(R (R Z7693 u34 34) u94 94),Z256⟩,⟨Z1264,(R (R Z5051 u76 76) u112 112),Z1264,Z1264⟩,⟨Z2236,Z5584,Z2236,Z2236⟩,⟨(R u63 Z3037 63),Z6712,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4745 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u20 Z1408 20),(R Z5160 u102 102),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5715,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3201,Z6881,Z3201,Z3201⟩⟩,⟨⟨Z696,Z4862,Z696,Z696⟩,⟨(R Z1631 u24 24),(R Z5360 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2678,(R (R Z5812 u102 102) u112 112),Z2678,Z2678⟩,⟨Z3325,(R Z7096 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,Z7460,(R u65 Z68 65)⟩,⟨Z1025,(R Z4988 u76 76),Z1025,Z1025⟩,⟨(R u104 Z2004 104),Z5510,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6411 u34 34),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z294 u86 86),Z3858,(R Z7740 u34 34),(R Z294 u86 86)⟩,⟨Z1301,(R (R Z5084 u86 86) u112 112),Z1301,Z1301⟩,⟨Z2319,(R (R Z5621 u102 102) u112 112),Z2319,Z2319⟩,⟨(R Z3096 u44 44),(R Z6743 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4767,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1447,(R Z5179 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z5736 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3233 63),(R Z6936 u34 34),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4894 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5379 u86 86),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2727 113),(R Z5840 u106 106),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3418,(R Z7128 u34 34),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3699,(R Z7591 u34 34),(R u65 Z130 65)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5006 u76 76),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2087,Z5536,Z2087,Z2087⟩,⟨(R u113 Z2956 113),(R Z6532 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4057 u76 76) u86 86),(R Z7764 u34 34),(R u79 Z340 79)⟩,⟨Z1362,Z5113,Z1362,Z1362⟩,⟨Z2348,Z5651,Z2348,Z2348⟩,⟨Z3116,(R Z6808 u34 34),Z3116,Z3116⟩⟩,⟨⟨Z579,Z4813,Z579,Z579⟩,⟨Z1504,(R Z5321 u86 86),Z1504,Z1504⟩,⟨(R u113 Z2572 113),(R Z5759 u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3256 127),(R (R Z6982 u34 34) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4918 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1815,(R (R Z5400 u86 86) u106 106),Z1815,Z1815⟩,⟨Z2772,Z5868,Z2772,Z2772⟩,⟨Z3517,(R Z7296 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z194,Z3747,(R (R Z7647 u34 34) u44 44),Z194⟩,⟨(R u88 Z1216 88),(R (R Z5027 u76 76) u102 102),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2146,(R Z5557 u102 102),Z2146,Z2146⟩,⟨Z2992,(R Z6567 u34 34),Z2992,Z2992⟩⟩,⟨⟨(R u104 Z392 104),(R Z4519 u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1392,Z5138,Z1392,Z1392⟩,⟨Z2364,(R Z5679 u102 102),Z2364,Z2364⟩,⟨(R u127 Z3162 127),(R Z6840 u34 34),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4838,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,(R Z5340 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2632 113),(R Z5791 u102 102),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3273 63),(R Z7029 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4950 u76 76) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1858,(R Z5427 u112 112),Z1858,Z1858⟩,⟨(R u63 Z2808 63),Z6056,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3553,(R Z7350 u94 94),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R (R Z7434 u34 34) u94 94),(R u65 Z28 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z4974 u76 76),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z1923,(R Z5481 u106 106),Z1923,Z1923⟩,⟨(R (R Z2883 u24 24) u40 40),Z6156,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z262,Z3826,(R (R Z7724 u44 44) u94 94),Z262⟩,⟨(R Z1282 u81 81),(R Z5055 u76 76),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2241,Z5595,Z2241,Z2241⟩,⟨(R u127 Z3051 127),Z6718,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z463,(R Z4749 u76 76),Z463,Z463⟩,⟨(R u20 Z1412 20),(R Z5164 u102 102),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5719 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3211,(R Z6890 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z706,(R (R Z4869 u102 102) u106 106),Z706,Z706⟩,⟨(R Z1655 u94 94),(R (R Z5364 u86 86) u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2690,(R Z5816 u102 102),Z2690,Z2690⟩,⟨Z3375,Z7104,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3663,Z7487,Z88⟩,⟨Z1064,(R Z4992 u76 76),Z1064,Z1064⟩,⟨Z2029,Z5519,Z2029,Z2029⟩,⟨Z2912,(R Z6455 u34 34),Z2912,Z2912⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3863,(R Z7746 u34 34),(R (R Z298 u86 86) u102 102)⟩,⟨(R u82 Z1316 82),Z5088,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2329,(R Z5628 u112 112),Z2329,Z2329⟩,⟨Z3101,Z6747,Z3101,Z3101⟩⟩,⟨⟨Z512,(R Z4788 u86 86),Z512,Z512⟩,⟨Z1490,(R Z5188 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2530 113),Z5744,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3238 63),(R Z6960 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4901,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1786,(R (R (R Z5383 u86 86) u102 102) u106 106),Z1786,Z1786⟩,⟨(R u113 Z2738 113),(R (R Z5847 u106 106) u112 112),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3434,(R Z7133 u34 34),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3708,(R Z7595 u34 34),(R u20 Z147 20)⟩,⟨Z1129,(R Z5010 u76 76),Z1129,Z1129⟩,⟨Z2104,Z5540,Z2104,Z2104⟩,⟨Z2966,(R Z6540 u34 34),Z2966,Z2966⟩⟩,⟨⟨Z349,(R Z4163 u106 106),(R Z7768 u34 34),Z349⟩,⟨Z1369,(R Z5120 u106 106),Z1369,Z1369⟩,⟨Z2352,Z5655,Z2352,Z2352⟩,⟨Z3120,(R Z6818 u94 94),Z3120,Z3120⟩⟩,⟨⟨(R Z589 u44 44),(R Z4817 u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1508,(R Z5326 u86 86),Z1508,Z1508⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z5771 u106 106),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3260 127),(R Z6990 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4938 u76 76) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1840 u34 34) u40 40) u44 44),(R Z5405 u86 86),(R (R (R Z1840 u34 34) u40 40) u44 44),(R (R (R Z1840 u34 34) u40 40) u44 44)⟩,⟨Z2777,Z5872,Z2777,Z2777⟩,⟨Z3525,(R Z7321 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3759,(R Z7651 u34 34),(R u65 Z221 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5033 u76 76),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R Z2162 u34 34) u44 44),Z5564,(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,⟨Z3004,(R Z6612 u44 44),Z3004,Z3004⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4661 u106 106),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u20 Z1396 20),(R Z5144 u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2368,(R Z5694 u112 112),Z2368,Z2368⟩,⟨(R u127 Z3166 127),(R Z6845 u34 34),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,(R Z4842 u106 106),Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5345 u86 86) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R Z5795 u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3294 127),Z7034,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4956 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u104 Z1863 104),Z5440,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2824 63),(R Z6083 u44 44),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3561,(R Z7356 u34 34),Z3561,Z3561⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3578,(R Z7390 u44 44),(R u1 Z7 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z4963 u76 76),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1892,(R Z5457 u106 106),Z1892,Z1892⟩,⟨(R u127 Z2841 127),Z6100,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,Z7685,(R u65 Z233 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5039 u76 76) u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2218,(R Z5571 u106 106),Z2218,Z2218⟩,⟨(R Z3015 u106 106),Z6672,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4737 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R Z5150 u106 106),Z1401,Z1401⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z5705,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3194,Z6873,Z3194,Z3194⟩⟩,⟨⟨Z689,(R Z4850 u102 102),Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5351 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u20 Z2656 20),(R (R Z5800 u102 102) u106 106),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3317,(R Z7058 u34 34),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R Z7445 u34 34),(R u1 Z40 1)⟩,⟨(R u20 Z980 20),(R Z4980 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z1945 u34 34) u40 40),(R Z5491 u106 106),(R (R Z1945 u34 34) u40 40),(R (R Z1945 u34 34) u40 40)⟩,⟨(R u88 Z2889 88),(R Z6256 u34 34),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z269,Z3831,(R Z7730 u94 94),Z269⟩,⟨Z1288,(R Z5076 u86 86),Z1288,Z1288⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5604 u112 112),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3068,Z6727,Z3068,Z3068⟩⟩,⟨⟨Z478,Z4757,Z478,Z478⟩,⟨Z1427,(R Z5172 u106 106),Z1427,Z1427⟩,⟨(R Z2478 u40 40),(R Z5724 u102 102),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3224,Z6920,Z3224,Z3224⟩⟩,⟨⟨(R Z718 u94 94),(R Z4875 u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5369 u86 86) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2698 u84 84),(R Z5828 u112 112),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3394,(R (R Z7118 u34 34) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,(R (R Z7578 u34 34) u94 94),(R u65 Z116 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z4999 u76 76),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5528 u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u113 Z2940 113),(R Z6476 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3877,(R Z7757 u34 34),(R u15 Z308 15)⟩,⟨Z1324,Z5103,Z1324,Z1324⟩,⟨Z2340,(R Z5636 u106 106),Z2340,Z2340⟩,⟨Z3109,Z6775,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z531 15),(R Z4794 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1495 u94 94),(R Z5313 u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2542 49),Z5750,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3249 127),Z6969,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4910 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1796,(R (R Z5390 u86 86) u106 106),Z1796,Z1796⟩,⟨Z2750,(R Z5852 u106 106),Z2750,Z2750⟩,⟨Z3455,Z7149,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3722,(R (R Z7638 u44 44) u94 94),(R u20 Z161 20)⟩,⟨(R u88 Z1156 88),(R Z5019 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2130 u106 106),Z5549,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2984,(R Z6555 u34 34),Z2984,Z2984⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4285 u86 86) u106 106),(R Z7845 u44 44),(R (R Z377 u24 24) u40 40)⟩,⟨Z1377,(R Z5129 u102 102),Z1377,Z1377⟩,⟨Z2357,(R Z5668 u112 112),Z2357,Z2357⟩,⟨(R u63 Z3127 63),Z6828,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4824,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1513,(R (R Z5331 u86 86) u102 102),Z1513,Z1513⟩,⟨(R u49 Z2597 49),Z5781,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3266 63),(R (R Z6996 u34 34) u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4943 u76 76) u86 86) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1849 104),(R (R Z5413 u86 86) u112 112),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2800 u102 102),(R Z5990 u34 34),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3534,(R Z7338 u44 44),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R Z7412 u94 94),(R u1 Z18 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z4967 u76 76),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1897,Z5471,Z1897,Z1897⟩,⟨(R u127 Z2850 127),(R Z6132 u34 34),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z3773,(R (R Z7689 u34 34) u94 94),Z244⟩,⟨Z1259,(R (R Z5047 u76 76) u112 112),Z1259,Z1259⟩,⟨Z2229,(R Z5581 u112 112),Z2229,Z2229⟩,⟨(R u63 Z3024 63),(R Z6688 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4741 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1405 20),(R Z5157 u102 102),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z5710 u106 106),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3198,(R Z6877 u44 44),Z3198,Z3198⟩⟩,⟨⟨Z693,Z4858,Z693,Z693⟩,⟨(R Z1628 u24 24),(R Z5355 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u20 Z2666 20),(R (R Z5807 u102 102) u112 112),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3321,(R Z7072 u34 34),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R Z7450 u34 34),(R u65 Z65 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R Z4984 u76 76) u106 106),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1977,(R Z5504 u112 112),Z1977,Z1977⟩,⟨(R u88 Z2898 88),(R Z6331 u44 44),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z273,Z3848,(R (R Z7736 u34 34) u44 44),Z273⟩,⟨Z1295,(R Z5080 u86 86),Z1295,Z1295⟩,⟨Z2300,(R Z5613 u112 112),Z2300,Z2300⟩,⟨Z3093,(R Z6737 u94 94),Z3093,Z3093⟩⟩,⟨⟨Z491,(R Z4764 u112 112),Z491,Z491⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5176 u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2515 49),(R Z5733 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3228 u94 94),Z6929,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4887 u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5373 u86 86) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2707 49),Z5835,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3412,(R Z7124 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R Z7587 u94 94),(R u65 Z127 65)⟩,⟨Z1086,(R (R Z5003 u76 76) u102 102),Z1086,Z1086⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z5533 u102 102),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u113 Z2952 113),(R (R Z6496 u34 34) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3881,(R (R Z7761 u34 34) u44 44),(R u79 Z331 79)⟩,⟨(R Z1337 u94 94),(R Z5108 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2344,(R Z5648 u112 112),Z2344,Z2344⟩,⟨Z3113,(R Z6788 u44 44),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z556 79),(R Z4798 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1501,(R (R Z5318 u86 86) u102 102),Z1501,Z1501⟩,⟨(R u113 Z2569 113),(R Z5756 u102 102),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3253 127),Z6978,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4914 u76 76) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1812,(R (R Z5397 u86 86) u106 106),Z1812,Z1812⟩,⟨Z2767,(R Z5863 u112 112),Z2767,Z2767⟩,⟨Z3508,(R Z7166 u44 44),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3742,(R Z7642 u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R (R Z5024 u76 76) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,(R Z5554 u102 102),Z2135,Z2135⟩,⟨Z2989,(R Z6560 u34 34),Z2989,Z2989⟩⟩,⟨⟨(R u104 Z383 104),Z4379,Z7852,(R u104 Z383 104)⟩,⟨Z1388,Z5135,Z1388,Z1388⟩,⟨Z2361,(R (R Z5676 u102 102) u112 112),Z2361,Z2361⟩,⟨(R u127 Z3152 127),(R Z6836 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4834 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1517,(R Z5337 u86 86),Z1517,Z1517⟩,⟨(R u113 Z2622 113),Z5787,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3270 63),(R Z7000 u34 34),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4947 u76 76) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1855 104),(R Z5417 u86 86),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6016,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3540,(R Z7344 u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R Z7424 u34 34),(R u65 Z23 65)⟩,⟨Z961,(R Z4971 u76 76),Z961,Z961⟩,⟨(R Z1919 u102 102),(R Z5478 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2880 u40 40),Z6148,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z259,Z3814,(R (R Z7694 u34 34) u94 94),Z259⟩,⟨Z1265,(R (R Z5052 u76 76) u112 112),Z1265,Z1265⟩,⟨Z2237,Z5585,Z2237,Z2237⟩,⟨(R u127 Z3045 127),Z6713,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4746 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1409 20),(R (R Z5161 u102 102) u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5716,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3203,Z6883,Z3203,Z3203⟩⟩,⟨⟨Z697,(R Z4864 u112 112),Z697,Z697⟩,⟨(R u88 Z1649 88),(R Z5361 u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2681,(R (R Z5813 u102 102) u112 112),Z2681,Z2681⟩,⟨Z3326,(R Z7097 u34 34),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3654,(R Z7480 u44 44),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1046,(R Z4989 u76 76),Z1046,Z1046⟩,⟨(R u104 Z2006 104),(R Z5512 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 Z2902 104),(R Z6412 u34 34),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R Z295 u102 102),Z3860,(R (R Z7743 u34 34) u44 44),(R Z295 u102 102)⟩,⟨Z1304,(R Z5085 u86 86),Z1304,Z1304⟩,⟨Z2326,(R Z5622 u102 102),Z2326,Z2326⟩,⟨(R Z3097 u44 44),Z6744,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4785 u86 86),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1452,(R Z5183 u112 112),Z1452,Z1452⟩,⟨(R u113 Z2526 113),(R Z5737 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),(R Z6941 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4898 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,(R Z5380 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2731 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3420,(R Z7129 u34 34),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3701,(R (R Z7592 u34 34) u44 44),Z139⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z5007 u76 76),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2096,Z5537,Z2096,Z2096⟩,⟨(R u113 Z2958 113),(R Z6535 u34 34),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4059 u76 76) u86 86),(R Z7765 u34 34),(R u79 Z341 79)⟩,⟨Z1363,Z5114,Z1363,Z1363⟩,⟨Z2349,Z5652,Z2349,Z2349⟩,⟨Z3117,Z6812,Z3117,Z3117⟩⟩,⟨⟨Z586,Z4814,Z586,Z586⟩,⟨Z1505,(R (R Z5323 u86 86) u112 112),Z1505,Z1505⟩,⟨(R u113 Z2573 113),(R Z5760 u102 102),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3257 127),(R (R Z6987 u44 44) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4919 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R (R Z5401 u86 86) u106 106),Z1817,Z1817⟩,⟨Z2773,(R Z5869 u112 112),Z2773,Z2773⟩,⟨Z3521,(R Z7297 u34 34),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3749,(R Z7648 u34 34),(R u1 Z200 1)⟩,⟨(R u88 Z1217 88),(R (R Z5028 u76 76) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2155,(R Z5558 u102 102),Z2155,Z2155⟩,⟨Z2995,(R Z6568 u34 34),Z2995,Z2995⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4593 u102 102) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1393,(R Z5139 u102 102),Z1393,Z1393⟩,⟨Z2365,Z5684,Z2365,Z2365⟩,⟨(R u127 Z3163 127),(R Z6842 u34 34),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4839,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1525,(R Z5341 u86 86),Z1525,Z1525⟩,⟨(R u113 Z2633 113),(R (R Z5792 u102 102) u112 112),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3274 63),Z7031,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4951 u76 76) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1859,Z5429,Z1859,Z1859⟩,⟨(R u63 Z2811 63),(R Z6063 u34 34),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3557,(R Z7351 u94 94),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3615,(R (R Z7439 u44 44) u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z4975 u76 76) u112 112),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1932,Z5486,Z1932,Z1932⟩,⟨(R (R Z2884 u24 24) u40 40),Z6164,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z263,Z3827,(R (R Z7725 u44 44) u94 94),Z263⟩,⟨(R Z1283 u81 81),(R Z5056 u76 76),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2276,Z5598,Z2276,Z2276⟩,⟨(R u127 Z3057 127),Z6719,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z470,(R Z4750 u76 76),Z470,Z470⟩,⟨Z1413,(R Z5165 u106 106),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5720 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3214,(R Z6891 u34 34),Z3214,Z3214⟩⟩,⟨⟨Z708,(R Z4870 u102 102),Z708,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5365 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2694,(R (R Z5819 u106 106) u112 112),Z2694,Z2694⟩,⟨Z3378,(R Z7107 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,Z7488,(R u1 Z91 1)⟩,⟨Z1065,(R (R Z4993 u76 76) u102 102),Z1065,Z1065⟩,⟨(R u104 Z2062 104),Z5521,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2920 49),(R Z6456 u34 34),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3864,(R Z7747 u34 34),(R (R Z299 u86 86) u102 102)⟩,⟨Z1317,(R Z5093 u102 102),Z1317,Z1317⟩,⟨Z2330,Z5629,Z2330,Z2330⟩,⟨Z3105,Z6764,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z518 15),(R Z4789 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1491,(R Z5189 u112 112),Z1491,Z1491⟩,⟨(R u113 Z2531 113),Z5746,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),(R Z6961 u34 34),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4902,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1787,(R (R (R Z5386 u86 86) u102 102) u112 112),Z1787,Z1787⟩,⟨(R u113 Z2739 113),(R (R Z5848 u106 106) u112 112),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3436,(R Z7134 u34 34),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z150,Z3710,(R Z7596 u34 34),Z150⟩,⟨(R Z1150 u24 24),(R Z5011 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2107,Z5541,Z2107,Z2107⟩,⟨Z2972,(R Z6547 u34 34),Z2972,Z2972⟩⟩,⟨⟨Z353,(R Z4273 u86 86),(R Z7809 u44 44),Z353⟩,⟨Z1370,(R Z5123 u112 112),Z1370,Z1370⟩,⟨Z2353,(R Z5659 u112 112),Z2353,Z2353⟩,⟨Z3121,(R Z6819 u34 34),Z3121,Z3121⟩⟩,⟨⟨(R Z590 u44 44),Z4818,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1509,(R Z5327 u86 86),Z1509,Z1509⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z5772 u106 106),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3261 127),(R Z6991 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4939 u76 76) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5408 u86 86) u112 112),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2778,(R Z5914 u34 34),Z2778,Z2778⟩,⟨Z3527,(R Z7322 u34 34),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3760,(R Z7679 u44 44),(R u65 Z225 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5034 u76 76),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2189,(R Z5567 u106 106),Z2189,Z2189⟩,⟨Z3006,Z6619,Z3006,Z3006⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4663 u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1397,Z5145,Z1397,Z1397⟩,⟨Z2369,(R Z5698 u112 112),Z2369,Z2369⟩,⟨Z3175,(R Z6846 u34 34),Z3175,Z3175⟩⟩,⟨⟨Z671,(R Z4845 u112 112),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5346 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,(R (R Z5796 u102 102) u106 106),Z2645,Z2645⟩,⟨(R u127 Z3295 127),Z7035,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4957 u76 76) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1868,(R Z5447 u106 106),Z1868,Z1868⟩,⟨(R u63 Z2826 63),(R Z6084 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3563,(R (R Z7357 u34 34) u44 44),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3579,Z7392,(R u1 Z12 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z4964 u76 76),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1893,(R Z5464 u102 102),Z1893,Z1893⟩,⟨(R u127 Z2846 127),Z6112,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,Z7686,(R u65 Z237 65)⟩,⟨Z1235,(R (R Z5040 u76 76) u106 106),Z1235,Z1235⟩,⟨Z2219,Z5575,Z2219,Z2219⟩,⟨(R Z3016 u106 106),(R Z6676 u44 44),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4738 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1402 20),(R Z5153 u112 112),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z5706,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3195,(R Z6874 u44 44),Z3195,Z3195⟩⟩,⟨⟨Z690,(R Z4852 u106 106),Z690,Z690⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5352 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u20 Z2662 20),(R (R Z5801 u102 102) u106 106),(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3318,Z7060,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R Z7447 u34 34),(R u65 Z62 65)⟩,⟨(R u20 Z990 20),(R Z4981 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1946 u34 34) u40 40),(R Z5492 u106 106),(R (R Z1946 u34 34) u40 40),(R (R Z1946 u34 34) u40 40)⟩,⟨(R u104 Z2891 104),Z6280,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z270,Z3832,(R Z7731 u94 94),Z270⟩,⟨Z1291,(R Z5077 u86 86),Z1291,Z1291⟩,⟨(R (R Z2293 u76 76) u112 112),Z5605,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3071,Z6728,Z3071,Z3071⟩⟩,⟨⟨Z480,Z4758,Z480,Z480⟩,⟨Z1433,(R Z5173 u106 106),Z1433,Z1433⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5725 u106 106),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R Z3225 u94 94),(R Z6921 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z719,(R Z4879 u112 112),Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5370 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2699 u84 84),(R Z5832 u112 112),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3395,(R Z7120 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R (R Z7583 u44 44) u94 94),(R u65 Z117 65)⟩,⟨(R Z1075 u81 81),(R Z5000 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z5530,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u113 Z2943 113),Z6480,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3878,(R Z7758 u34 34),(R u15 Z309 15)⟩,⟨(R u82 Z1328 82),Z5104,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2341,(R Z5643 u112 112),Z2341,Z2341⟩,⟨Z3110,Z6777,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4795 u86 86) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1496 u94 94),(R Z5314 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2543 49),Z5751,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3250 127),(R Z6971 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4911 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1797,(R (R Z5393 u86 86) u112 112),Z1797,Z1797⟩,⟨Z2753,(R Z5853 u112 112),Z2753,Z2753⟩,⟨Z3456,(R Z7158 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3733,(R Z7639 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1158 88),(R Z5020 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2131 u106 106),Z5550,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2986,(R Z6556 u34 34),Z2986,Z2986⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4287 u86 86) u106 106),(R Z7846 u44 44),(R (R Z378 u24 24) u40 40)⟩,⟨Z1381,Z5130,Z1381,Z1381⟩,⟨Z2358,Z5670,Z2358,Z2358⟩,⟨(R u63 Z3128 63),(R (R Z6829 u34 34) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4825,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,(R Z5332 u86 86),Z1514,Z1514⟩,⟨(R u49 Z2598 49),(R Z5783 u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3267 63),(R Z6997 u34 34),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4944 u76 76) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1850 104),(R (R Z5414 u86 86) u112 112),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2801 u86 86),(R Z5991 u34 34),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3536,Z7341,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R Z7413 u34 34),(R u65 Z19 65)⟩,⟨Z917,(R Z4968 u76 76),Z917,Z917⟩,⟨Z1911,(R Z5473 u102 102),Z1911,Z1911⟩,⟨(R u127 Z2852 127),Z6136,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z3774,(R (R Z7691 u34 34) u94 94),Z247⟩,⟨Z1260,(R Z5048 u76 76),Z1260,Z1260⟩,⟨Z2230,(R Z5582 u112 112),Z2230,Z2230⟩,⟨(R u63 Z3025 63),Z6696,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4742 u76 76) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,(R (R Z5158 u102 102) u106 106),Z1406,Z1406⟩,⟨Z2401,(R Z5713 u112 112),Z2401,Z2401⟩,⟨Z3199,Z6878,Z3199,Z3199⟩⟩,⟨⟨Z694,(R Z4859 u102 102),Z694,Z694⟩,⟨Z1629,(R (R Z5356 u86 86) u106 106),Z1629,Z1629⟩,⟨(R u20 Z2667 20),(R Z5810 u102 102),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3323,Z7074,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R Z7451 u34 34),(R u65 Z66 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z4986 u76 76),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R Z2001 u40 40),Z5506,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2899 104),(R Z6332 u44 44),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z275,Z3849,(R Z7737 u34 34),Z275⟩,⟨Z1298,(R (R Z5081 u86 86) u106 106),Z1298,Z1298⟩,⟨Z2317,(R Z5617 u102 102),Z2317,Z2317⟩,⟨(R Z3094 u44 44),(R Z6738 u34 34),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z502,Z4765,Z502,Z502⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5177 u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2518 49),(R (R Z5734 u106 106) u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3229 u94 94),Z6930,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4888 u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1761 u102 102),(R Z5377 u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2713 49),Z5836,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3415,(R Z7126 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,(R Z7588 u34 34),(R u65 Z128 65)⟩,⟨Z1096,(R Z5004 u76 76),Z1096,Z1096⟩,⟨Z2083,Z5534,Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R Z6520 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3883,(R (R Z7762 u34 34) u44 44),(R u79 Z334 79)⟩,⟨Z1341,(R Z5111 u112 112),Z1341,Z1341⟩,⟨Z2345,(R Z5649 u112 112),Z2345,Z2345⟩,⟨Z3114,Z6790,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z557 79),Z4799,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1502,(R Z5319 u86 86),Z1502,Z1502⟩,⟨(R u113 Z2570 113),(R (R Z5757 u102 102) u112 112),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3254 127),Z6979,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4915 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1813,(R (R Z5398 u86 86) u106 106),Z1813,Z1813⟩,⟨Z2768,(R Z5864 u112 112),Z2768,Z2768⟩,⟨Z3510,Z7168,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3745,(R Z7644 u34 34),(R (R Z192 u76 76) u84 84)⟩,⟨Z1168,(R (R (R Z5025 u76 76) u102 102) u112 112),Z1168,Z1168⟩,⟨Z2142,(R (R Z5555 u102 102) u112 112),Z2142,Z2142⟩,⟨Z2990,(R Z6563 u34 34),Z2990,Z2990⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4387 u102 102),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1389,Z5136,Z1389,Z1389⟩,⟨Z2362,(R Z5677 u102 102),Z2362,Z2362⟩,⟨(R u127 Z3153 127),(R Z6837 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4835,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1518,(R Z5338 u86 86),Z1518,Z1518⟩,⟨(R u113 Z2623 113),Z5788,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3271 63),Z7013,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4948 u76 76) u86 86) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1856 104),(R Z5422 u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6019,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3542,(R (R Z7348 u44 44) u94 94),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3604,(R Z7429 u44 44),(R u65 Z24 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z4972 u76 76) u106 106),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1920 u102 102),(R Z5479 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2881 u24 24),(R Z6151 u44 44),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z260,Z3817,(R (R Z7695 u34 34) u94 94),Z260⟩,⟨Z1267,(R (R Z5053 u76 76) u112 112),Z1267,Z1267⟩,⟨Z2238,Z5586,Z2238,Z2238⟩,⟨(R u127 Z3049 127),Z6715,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,(R (R Z4747 u76 76) u112 112),Z459,Z459⟩,⟨Z1410,(R Z5162 u102 102),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5717 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3208,Z6888,Z3208,Z3208⟩⟩,⟨⟨Z702,Z4866,Z702,Z702⟩,⟨(R u88 Z1650 88),(R Z5362 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2684,(R Z5814 u102 102),Z2684,Z2684⟩,⟨Z3327,Z7099,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R Z7481 u44 44),(R u65 Z70 65)⟩,⟨Z1048,(R Z4990 u76 76),Z1048,Z1048⟩,⟨(R u104 Z2007 104),(R Z5517 u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6436,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3861,(R Z7744 u34 34),(R (R Z296 u86 86) u102 102)⟩,⟨Z1307,(R Z5086 u86 86),Z1307,Z1307⟩,⟨Z2327,(R Z5623 u102 102),Z2327,Z2327⟩,⟨Z3099,Z6745,Z3099,Z3099⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4786 u86 86),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1470,Z5186,Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z5740,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3235 63),Z6943,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4899 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1770,(R Z5381 u86 86),Z1770,Z1770⟩,⟨(R u113 Z2732 113),(R Z5844 u106 106),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3432,(R Z7131 u34 34),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3703,(R Z7593 u34 34),Z141⟩,⟨(R Z1100 u24 24),(R (R Z5008 u76 76) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2099,(R Z5538 u112 112),Z2099,Z2099⟩,⟨Z2961,(R Z6536 u34 34),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4096 u76 76) u106 106),(R Z7766 u34 34),(R u79 Z343 79)⟩,⟨Z1364,Z5116,Z1364,Z1364⟩,⟨Z2350,Z5653,Z2350,Z2350⟩,⟨Z3118,Z6816,Z3118,Z3118⟩⟩,⟨⟨(R Z587 u44 44),Z4815,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1506,(R Z5324 u86 86),Z1506,Z1506⟩,⟨(R u113 (R u82 Z2574 82) 113),Z5762,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3258 127),(R Z6988 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4920 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1818,(R (R Z5402 u86 86) u106 106),Z1818,Z1818⟩,⟨Z2775,(R Z5870 u112 112),Z2775,Z2775⟩,⟨Z3522,Z7304,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3756,(R Z7649 u34 34),(R u1 Z201 1)⟩,⟨(R u88 Z1218 88),(R (R Z5029 u76 76) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2157 u34 34) u44 44),(R Z5559 u106 106),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨Z2998,(R Z6583 u44 44),Z2998,Z2998⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4595 u102 102) u106 106),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1394,Z5140,Z1394,Z1394⟩,⟨Z2366,(R (R Z5689 u106 106) u112 112),Z2366,Z2366⟩,⟨(R u127 Z3164 127),(R (R Z6843 u34 34) u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4840 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1526,(R Z5342 u86 86),Z1526,Z1526⟩,⟨(R u113 Z2634 113),(R Z5793 u102 102),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3291 127),Z7032,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4952 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z1861 104),(R Z5436 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u63 Z2814 63),(R Z6064 u34 34),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3559,(R Z7352 u94 94),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3616,(R Z7441 u94 94),Z35⟩,⟨(R Z969 u81 81),(R Z4976 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1933,(R Z5488 u106 106),Z1933,Z1933⟩,⟨(R (R Z2885 u24 24) u40 40),Z6168,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z266,Z3828,(R (R Z7726 u44 44) u94 94),Z266⟩,⟨(R Z1285 u81 81),(R Z5073 u86 86),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5599 u102 102),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3061 127),(R Z6720 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z471,(R Z4752 u86 86),Z471,Z471⟩,⟨(R u20 Z1414 20),(R Z5168 u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z5721 u102 102) u112 112),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3215,Z6897,Z3215,Z3215⟩⟩,⟨⟨Z710,(R (R Z4872 u102 102) u112 112),Z710,Z710⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5366 u86 86) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2695 u84 84),(R Z5821 u106 106),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3380,(R Z7108 u34 34),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R Z7567 u94 94),(R u1 Z92 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z4995 u76 76) u106 106),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u104 Z2063 104),Z5522,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u49 Z2921 49),Z6464,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z300,Z3866,(R (R Z7754 u34 34) u44 44),Z300⟩,⟨Z1318,(R Z5095 u106 106),Z1318,Z1318⟩,⟨Z2331,Z5630,Z2331,Z2331⟩,⟨Z3106,(R Z6768 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4790 u86 86) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1492,Z5190,Z1492,Z1492⟩,⟨(R u113 Z2534 113),(R Z5747 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3244 63),(R Z6966 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4905 u76 76) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1788,(R (R Z5387 u86 86) u102 102),Z1788,Z1788⟩,⟨(R u113 Z2743 113),(R (R Z5849 u106 106) u112 112),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3437,(R Z7135 u34 34),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3716,(R Z7625 u44 44),(R u20 Z158 20)⟩,⟨(R Z1151 u24 24),(R (R Z5012 u76 76) u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2108,(R Z5542 u102 102),Z2108,Z2108⟩,⟨Z2977,(R Z6548 u34 34),Z2977,Z2977⟩⟩,⟨⟨(R Z374 u24 24),(R Z4275 u86 86),(R Z7833 u44 44),(R Z374 u24 24)⟩,⟨Z1371,Z5125,Z1371,Z1371⟩,⟨Z2354,Z5660,Z2354,Z2354⟩,⟨Z3122,(R Z6824 u44 44),Z3122,Z3122⟩⟩,⟨⟨(R Z591 u44 44),(R Z4819 u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1510,(R Z5328 u86 86),Z1510,Z1510⟩,⟨Z2594,(R Z5773 u106 106),Z2594,Z2594⟩,⟨(R u127 Z3263 127),(R Z6992 u34 34),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z758,(R (R Z4940 u76 76) u86 86),Z758,Z758⟩,⟨(R (R (R Z1844 u34 34) u40 40) u44 44),(R Z5409 u86 86),(R (R (R Z1844 u34 34) u40 40) u44 44),(R (R (R Z1844 u34 34) u40 40) u44 44)⟩,⟨Z2779,Z5982,Z2779,Z2779⟩,⟨Z3528,Z7330,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3761,(R Z7680 u44 44),(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5036 u76 76) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2212 u44 44),(R (R Z5568 u106 106) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3009,Z6624,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z414 1),(R Z4693 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1398,Z5146,Z1398,Z1398⟩,⟨Z2371,(R Z5702 u112 112),Z2371,Z2371⟩,⟨Z3177,(R Z6847 u34 34),Z3177,Z3177⟩⟩,⟨⟨Z683,Z4846,Z683,Z683⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5348 u86 86) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,(R (R Z5797 u102 102) u106 106),Z2647,Z2647⟩,⟨(R u127 Z3297 127),Z7036,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4958 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R Z5450 u112 112),Z1871,Z1871⟩,⟨(R u127 Z2834 127),Z6088,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3572,(R Z7360 u34 34),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3589,Z7395,(R u1 Z14 1)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z4965 u76 76),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1894,(R Z5466 u106 106),Z1894,Z1894⟩,⟨(R u127 Z2847 127),(R Z6128 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3767,Z7687,(R u65 Z238 65)⟩,⟨Z1236,(R (R Z5041 u76 76) u106 106),Z1236,Z1236⟩,⟨Z2223,(R Z5577 u112 112),Z2223,Z2223⟩,⟨(R Z3017 u106 106),(R Z6680 u44 44),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4739 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1403 20),Z5155,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2397 u106 106) u112 112),Z5707,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3196,(R Z6875 u44 44),Z3196,Z3196⟩⟩,⟨⟨Z691,(R Z4855 u112 112),Z691,Z691⟩,⟨Z1606,(R Z5353 u86 86),Z1606,Z1606⟩,⟨Z2664,(R Z5802 u102 102),Z2664,Z2664⟩,⟨Z3319,Z7066,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R (R Z7448 u34 34) u44 44),(R u65 Z63 65)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R Z4982 u76 76) u102 102),(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨(R Z1948 u40 40),(R Z5493 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6311 u34 34),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z271,Z3842,(R Z7732 u94 94),Z271⟩,⟨Z1292,(R Z5078 u86 86),Z1292,Z1292⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5606,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3086,Z6729,Z3086,Z3086⟩⟩,⟨⟨Z483,(R Z4759 u102 102),Z483,Z483⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5174 u106 106) u112 112),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2510 49),Z5730,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3226 u94 94),(R Z6922 u34 34),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4885 u106 106) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5371 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,(R Z5833 u112 112),Z2700,Z2700⟩,⟨Z3397,(R Z7122 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3682,(R Z7585 u94 94),(R u65 Z118 65)⟩,⟨Z1084,(R Z5001 u76 76),Z1084,Z1084⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5531,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2946 113),Z6492,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3879,(R (R Z7759 u34 34) u44 44),(R u15 Z320 15)⟩,⟨(R u82 Z1329 82),Z5105,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2342,Z5644,Z2342,Z2342⟩,⟨Z3111,(R Z6782 u94 94),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z551 79),(R Z4796 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1497 u94 94),(R Z5316 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2546 49),Z5752,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3251 127),(R Z6972 u34 34),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4912 u76 76) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1799,(R Z5394 u86 86),Z1799,Z1799⟩,⟨Z2756,(R Z5857 u112 112),Z2756,Z2756⟩,⟨Z3458,(R Z7163 u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3735,(R Z7640 u94 94),(R Z189 u76 76)⟩,⟨(R u88 Z1159 88),(R (R Z5021 u76 76) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2133 u106 106),(R Z5551 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2987,(R Z6558 u34 34),Z2987,Z2987⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4311 u86 86),(R Z7848 u44 44),(R (R Z379 u24 24) u40 40)⟩,⟨Z1382,(R Z5131 u106 106),Z1382,Z1382⟩,⟨Z2359,Z5671,Z2359,Z2359⟩,⟨(R u63 Z3140 63),(R (R Z6834 u44 44) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4827,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1515,(R (R Z5333 u86 86) u106 106),Z1515,Z1515⟩,⟨(R u49 Z2610 49),(R Z5784 u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3268 63),(R Z6998 u34 34),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1851 104),(R Z5415 u86 86),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z5992 u34 34),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3538,Z7342,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,Z7421,(R u65 Z20 65)⟩,⟨(R u20 Z922 20),(R Z4969 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1912,(R (R Z5474 u102 102) u106 106),Z1912,Z1912⟩,⟨Z2855,Z6140,Z2855,Z2855⟩⟩,⟨⟨Z251,Z3793,(R (R (R Z7692 u34 34) u44 44) u94 94),Z251⟩,⟨Z1262,(R Z5050 u76 76),Z1262,Z1262⟩,⟨Z2235,(R Z5583 u112 112),Z2235,Z2235⟩,⟨(R u63 Z3036 63),Z6700,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4744 u76 76) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1407,(R Z5159 u102 102),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5714,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3200,Z6879,Z3200,Z3200⟩⟩,⟨⟨Z695,(R Z4861 u106 106),Z695,Z695⟩,⟨(R Z1630 u24 24),(R (R Z5359 u86 86) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2668,(R (R Z5811 u102 102) u112 112),Z2668,Z2668⟩,⟨Z3324,Z7095,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3649,(R Z7452 u34 34),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1023,(R (R Z4987 u76 76) u112 112),Z1023,Z1023⟩,⟨(R Z2002 u40 40),Z5507,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2900 88),Z6336,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z284,Z3854,(R Z7739 u34 34),Z284⟩,⟨Z1300,(R Z5082 u86 86),Z1300,Z1300⟩,⟨Z2318,(R (R Z5618 u102 102) u106 106),Z2318,Z2318⟩,⟨(R Z3095 u44 44),Z6740,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z506 u76 76),Z4766,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5178,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2524 49),(R Z5735 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3232 63),Z6934,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4890 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1762 u106 106),(R (R Z5378 u86 86) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2719 49),(R (R Z5839 u106 106) u112 112),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3417,(R Z7127 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3697,(R Z7589 u34 34),(R u65 Z129 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5005 u76 76) u106 106),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2084,(R Z5535 u106 106),Z2084,Z2084⟩,⟨(R u113 Z2955 113),(R Z6528 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3886,(R Z7763 u34 34),(R u79 Z335 79)⟩,⟨Z1343,Z5112,Z1343,Z1343⟩,⟨Z2347,Z5650,Z2347,Z2347⟩,⟨Z3115,Z6791,Z3115,Z3115⟩⟩,⟨⟨(R Z562 u76 76),(R Z4806 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1503,(R (R Z5320 u86 86) u106 106),Z1503,Z1503⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z5758 u102 102),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3255 127),Z6980,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4917 u76 76) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,(R (R (R Z5399 u86 86) u106 106) u112 112),Z1814,Z1814⟩,⟨Z2769,(R Z5865 u112 112),Z2769,Z2769⟩,⟨Z3515,Z7170,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3746,(R Z7646 u34 34),(R (R Z193 u76 76) u84 84)⟩,⟨Z1181,(R (R Z5026 u76 76) u102 102),Z1181,Z1181⟩,⟨Z2143,(R Z5556 u102 102),Z2143,Z2143⟩,⟨Z2991,(R Z6564 u34 34),Z2991,Z2991⟩⟩,⟨⟨(R u88 Z391 88),(R Z4517 u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1390,Z5137,Z1390,Z1390⟩,⟨Z2363,(R Z5678 u102 102),Z2363,Z2363⟩,⟨(R u127 Z3154 127),(R Z6839 u34 34),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4836,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,(R Z5339 u86 86),Z1519,Z1519⟩,⟨(R u113 Z2624 113),(R (R Z5789 u102 102) u106 106),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3272 63),(R Z7028 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4949 u76 76) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1857 104),(R Z5424 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2806,Z6032,Z2806,Z2806⟩,⟨Z3543,(R Z7349 u94 94),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7432,(R u65 Z25 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4973 u76 76),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z1922 u102 102),(R Z5480 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6152 u44 44),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z261,Z3823,(R (R Z7696 u34 34) u94 94),Z261⟩,⟨Z1268,(R Z5054 u76 76),Z1268,Z1268⟩,⟨Z2240,(R Z5594 u112 112),Z2240,Z2240⟩,⟨(R u127 Z3050 127),Z6716,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z460,(R Z4748 u76 76),Z460,Z460⟩,⟨(R u20 Z1411 20),(R Z5163 u102 102),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5718 u102 102) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3209,Z6889,Z3209,Z3209⟩⟩,⟨⟨Z704,Z4867,Z704,Z704⟩,⟨(R u88 Z1652 88),(R Z5363 u86 86),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2687,(R Z5815 u102 102),Z2687,Z2687⟩,⟨Z3372,(R Z7102 u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3661,Z7486,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1063,(R Z4991 u76 76),Z1063,Z1063⟩,⟨(R u104 Z2009 104),Z5518,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6452 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3862,(R Z7745 u34 34),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1310 u18 18),(R Z5087 u86 86),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2328,(R Z5624 u102 102),Z2328,Z2328⟩,⟨Z3100,Z6746,Z3100,Z3100⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4787 u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1471,(R Z5187 u112 112),Z1471,Z1471⟩,⟨(R u113 Z2528 113),(R Z5743 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3237 63),Z6945,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4900 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1783,(R (R Z5382 u86 86) u102 102),Z1783,Z1783⟩,⟨(R u113 Z2733 113),(R Z5846 u106 106),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3433,(R (R Z7132 u34 34) u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z146,Z3706,(R Z7594 u34 34),Z146⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5009 u76 76),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2102,Z5539,Z2102,Z2102⟩,⟨Z2965,(R Z6539 u34 34),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),(R Z4161 u106 106),(R Z7767 u34 34),(R u79 Z346 79)⟩,⟨Z1366,(R Z5118 u102 102),Z1366,Z1366⟩,⟨Z2351,(R Z5654 u102 102),Z2351,Z2351⟩,⟨Z3119,Z6817,Z3119,Z3119⟩⟩,⟨⟨(R Z588 u44 44),Z4816,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1507,(R Z5325 u86 86),Z1507,Z1507⟩,⟨(R u113 Z2575 113),(R (R Z5770 u106 106) u112 112),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3259 127),(R Z6989 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4937 u76 76) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1828,(R (R Z5404 u86 86) u112 112),Z1828,Z1828⟩,⟨Z2776,(R Z5871 u112 112),Z2776,Z2776⟩,⟨Z3524,Z7305,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3758,(R Z7650 u34 34),(R u1 Z213 1)⟩,⟨(R u88 Z1228 88),(R (R Z5032 u76 76) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2159 u44 44),(R Z5562 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3002,(R Z6611 u44 44),Z3002,Z3002⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4605 u102 102) u112 112),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1395,(R Z5141 u106 106),Z1395,Z1395⟩,⟨Z2367,(R Z5690 u106 106),Z2367,Z2367⟩,⟨(R u127 Z3165 127),(R Z6844 u34 34),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4841,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5343 u86 86) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),(R Z5794 u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3292 127),Z7033,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4953 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z1862 104),(R Z5439 u112 112),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u63 Z2815 63),Z6072,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3560,(R Z7354 u34 34),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3617,(R Z7443 u94 94),(R u1 Z36 1)⟩,⟨(R u20 Z978 20),(R Z4977 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1934,(R Z5489 u106 106),Z1934,Z1934⟩,⟨Z2886,(R Z6254 u34 34),Z2886,Z2886⟩⟩,⟨⟨Z267,Z3829,(R Z7727 u94 94),Z267⟩,⟨(R Z1286 u81 81),(R Z5074 u86 86),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5600,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3062 127),(R Z6721 u34 34),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z472,Z4754,Z472,Z472⟩,⟨Z1421,Z5169,Z1421,Z1421⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5722 u102 102),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3217,Z6899,Z3217,Z3217⟩⟩,⟨⟨Z712,(R Z4873 u102 102),Z712,Z712⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5367 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2696 u84 84),(R Z5822 u106 106),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3392,Z7114,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R Z7568 u34 34),(R u1 Z104 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z4997 u76 76),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u104 Z2066 104),(R Z5523 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2927 49),Z6472,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3874,(R Z7755 u34 34),(R u15 Z302 15)⟩,⟨(R u82 Z1322 82),(R Z5098 u112 112),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2338,(R (R Z5634 u106 106) u112 112),Z2338,Z2338⟩,⟨Z3107,(R Z6769 u34 34),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4792 u86 86) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1493,Z5191,Z1493,Z1493⟩,⟨(R u113 Z2537 113),(R Z5748 u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3247 63),Z6967,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4906 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1789,(R (R Z5388 u86 86) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2744 113),(R Z5850 u106 106),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3452,(R Z7136 u34 34),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z159,Z3718,(R Z7626 u44 44),Z159⟩,⟨(R Z1153 u24 24),(R (R Z5014 u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2121,(R Z5544 u106 106),Z2121,Z2121⟩,⟨Z2978,(R (R Z6551 u34 34) u44 44),Z2978,Z2978⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4277 u86 86) u102 102),(R Z7836 u44 44),(R Z375 u40 40)⟩,⟨Z1375,Z5127,Z1375,Z1375⟩,⟨Z2355,Z5661,Z2355,Z2355⟩,⟨Z3123,Z6826,Z3123,Z3123⟩⟩,⟨⟨Z618,(R Z4822 u112 112),Z618,Z618⟩,⟨Z1511,(R Z5329 u86 86),Z1511,Z1511⟩,⟨(R u49 Z2595 49),Z5774,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3264,(R Z6993 u34 34),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4941 u76 76) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z1845 104),(R Z5411 u86 86),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2781,Z5984,Z2781,Z2781⟩,⟨Z3531,(R Z7332 u94 94),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3762,Z7683,(R u65 Z227 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5037 u76 76) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2214 u44 44),(R Z5569 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3012 u106 106),Z6628,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4733 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1399 20),Z5147,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2372,(R Z5703 u112 112),Z2372,Z2372⟩,⟨Z3183,(R Z6858 u44 44),Z3183,Z3183⟩⟩,⟨⟨Z685,Z4848,Z685,Z685⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5349 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2652,(R (R (R Z5798 u102 102) u106 106) u112 112),Z2652,Z2652⟩,⟨(R u127 Z3299 127),Z7055,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4959 u76 76) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,Z5451,Z1873,Z1873⟩,⟨(R u127 Z2837 127),Z6091,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3575,(R Z7361 u34 34),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35479 ok35479)
