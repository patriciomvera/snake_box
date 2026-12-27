import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s37902 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 57349) (lf 57349)) (node (lf 14698373275) (lf 837765199141748782) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 7896017197248293535772) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449944167) (lf 81372987424776) (lf 7449944167) (lf 7449944167))) (node (node (lf 79791760605864921497911300) (lf 3162443) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466531) (lf 119859854639194) (lf 1466531) (lf 1466531)) (node (lf 7047028745) (lf 918844280247222312) (lf 7047028745) (lf 7047028745)) (node (lf 13429734147099646853164) (lf 107761535320076) (lf 13429734147099646853164) (lf 13429734147099646853164))) (node (node (lf 3154255887) (lf 3187075) (lf 3154255887) (lf 3154255887)) (node (lf 30240126951443) (lf 8855355968876922372112) (lf 30240126951443) (lf 30240126951443)) (node (lf 12470512453668770955282) (lf 1080977167783411756) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443547829) (lf 107764488110136) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147925139) (lf 783715955829489692) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 9297978751853001097240) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820241098) (lf 7600977392753112088630) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1056891) (lf 7748515317645549535288) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597575) (lf 3260715) (lf 1597575) (lf 1597575)) (node (lf 103914386186381) (lf 98966986227764) (lf 103914386186381) (lf 103914386186381)) (node (lf 581699) (lf 9298059818845317169180) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 8560036922513145774088) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 3178841) (lf 1138699) (lf 1138699)) (node (lf 8486322024707295297670) (lf 684626316250775568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233316286277107722) (lf 981902372551442472) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943791) (lf 107762072190996) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 13086588963) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 7895909108658213191704) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443482261) (lf 9297969756748374245422) (lf 16443482261) (lf 16443482261)) (node (lf 66528440393833) (lf 111063828348996) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838675991) (lf 1134996726765027356) (lf 5838675991) (lf 5838675991)) (node (lf 66524279021593) (lf 918817894920978456) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832853197) (lf 918844283200045128) (lf 14832853197) (lf 14832853197)) (node (lf 8658034801) (lf 9002902924058358759484) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221568645) (lf 3277107) (lf 13221568645) (lf 13221568645)) (node (lf 8117414155484147122316) (lf 1135014320695902262) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15369576645) (lf 98959536521256) (lf 15369576645) (lf 15369576645)) (node (lf 108807751488355205353373736) (lf 108860778528776) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624500363) (lf 3162467) (lf 13624500363) (lf 13624500363)) (node (lf 129204361715851) (lf 1080943082922639376) (lf 129204361715851) (lf 129204361715851)) (node (lf 8634058124478159274122) (lf 95665565057068) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 97867675353126) (lf 7852679219) (lf 7852679219))) (node (node (lf 1812111379) (lf 89620398538776) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025331) (lf 83570937102360) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164759) (lf 9297996781644673400884) (lf 135804116164759) (lf 135804116164759)) (node (lf 114248065300118170422165562) (lf 1802332) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 3825410071) (lf 131954482479144) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648923) (lf 85764860084252) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 8855365009061525962828) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 127556503011396) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 11208417415) (lf 11208417415)) (node (lf 2214830097) (lf 109964249989192) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 918833285130780712) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943787) (lf 1146892) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720907) (lf 3375473) (lf 86321394720907) (lf 86321394720907)) (node (lf 1360147563759845390) (lf 7379508356586416799760) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 112713499443340) (lf 100063611633708) (lf 112713499443340) (lf 112713499443340)) (node (lf 66528306159669) (lf 111062083518506) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 7748434236364146507923) (lf 918841536568459288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 8855220865286147522584) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 927840487338524724) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 9002839863767970807850) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 828746454143238280) (lf 113262784528428) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33539064504349) (lf 837755296490553372) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 1135024762164019286) (lf 1990851) (lf 1990851)) (lf 3440913)))) (node (node (node (node (lf 548869) (lf 3522847) (lf 548869) (lf 548869)) (node (lf 33537050976269) (lf 95668451344430) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905971869) (lf 9297969746852769595420) (lf 139100905971869) (lf 139100905971869)) (node (lf 7449927719) (lf 97865662087176) (lf 7449927719) (lf 7449927719))) (node (node (lf 110510650499207) (lf 3342667) (lf 110510650499207) (lf 110510650499207)) (node (lf 56628540153895) (lf 138551552344184) (lf 56628540153895) (lf 56628540153895)) (node (lf 128106595131529) (lf 1080973869248479272) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 7453376395475658784780) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3375485) (lf 5301985295) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 9298122862643030704144) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309248211) (lf 1080983764853276716) (lf 16309248211) (lf 16309248211)) (node (lf 8121147447) (lf 120958627840056) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190661) (lf 878301993364799516) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107986675685179542) (lf 837753101628162072) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1126020317460381850) (lf 1080963974181027894) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1720445434587955310) (lf 127555697705016) (lf 1720445434587955310) (lf 1720445434587955310)))) (node (node (node (lf 1335443) (lf 3391789) (lf 1335443) (lf 1335443)) (node (lf 103914654638229) (lf 1135006070465912884) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630403) (lf 8855355975473992138780) (lf 1630403) (lf 1630403)) (node (lf 66528037642341) (lf 97865662087176) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033271307) (lf 3359067) (lf 5033271307) (lf 5033271307)) (node (lf 57728185999369) (lf 6641530507245635469328) (lf 57728185999369) (lf 57728185999369)) (node (lf 113813212455051) (lf 1080983764853276712) (lf 113813212455051) (lf 113813212455051)) (node (lf 8855513644349823500462) (lf 127553281785876) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1224988445433233416) (lf 89619861667856) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864371) (lf 9297861658262689251352) (lf 64325255864371) (lf 64325255864371)) (node (lf 134155184259220) (lf 9298059828740921819182) (lf 134155184259220) (lf 134155184259220)) (node (lf 8121131113) (lf 127556503011396) (lf 8121131113) (lf 8121131113))) (node (node (lf 10268893331) (lf 4496654376) (lf 10268893331) (lf 10268893331)) (node (lf 12416639157) (lf 8855364980474223640600) (lf 12416639157) (lf 12416639157)) (node (lf 121510733389981) (lf 8043744296414825070664) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105597) (lf 120958896275516) (lf 2105597) (lf 2105597)))) (node (node (node (lf 882786900221427845) (lf 3424565) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 221207) (lf 1080971125435793466) (lf 221207) (lf 221207)) (node (lf 15369543813) (lf 112155286667304) (lf 15369543813) (lf 15369543813)) (node (lf 131957033582820) (lf 134149546344456) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 15944059559941) (lf 3309923) (lf 15944059559941) (lf 15944059559941)) (node (lf 1053937981793255562) (lf 810727101253910544) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6241755211) (lf 900818886352863276) (lf 6241755211) (lf 6241755211)) (node (lf 16577896691) (lf 108862791794726) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570256915) (lf 107212584615960) (lf 5570256915) (lf 5570256915)) (node (lf 103916265447573) (lf 819738698689380376) (lf 103916265447573) (lf 103916265447573)) (node (lf 135254360342678) (lf 8855337974269622157364) (lf 135254360342678) (lf 135254360342678)) (node (lf 16980598971) (lf 134154512400466) (lf 16980598971) (lf 16980598971))) (node (node (lf 3825410057) (lf 138551552344104) (lf 3825410057) (lf 3825410057)) (node (lf 138001394393243) (lf 837755296490520604) (lf 138001394393243) (lf 138001394393243)) (node (lf 1892581) (lf 963882478497087564) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 120960372670546) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 270353) (lf 112163273244748) (lf 270353) (lf 270353)) (node (lf 8486466154191170060422) (lf 98964099989544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1126030764498567338) (lf 134149814779916) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 112709673787525) (lf 3482023) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745419407) (lf 8043591143241168617488) (lf 11745419407) (lf 11745419407)) (node (lf 1695823) (lf 102262634922028) (lf 1695823) (lf 1695823)) (node (lf 66528306044981) (lf 134151828045866) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 29139004497941) (lf 981891931351760920) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512781245968695318) (lf 7379508360984463310872) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12765696388745191374874) (lf 963869284357554228) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139105067245757) (lf 8117396152626348228658) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3959660571) (lf 119859854393388) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 963856087935975452) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 76974940848136) (lf 1876069) (lf 1876069)) (lf 3391763)))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 1106053) (lf 1106053)) (node (lf 85835946946058649289785356) (lf 837768497676632116) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548449) (lf 7379535384781250838556) (lf 1548449) (lf 1548449)) (node (lf 16577798375) (lf 108860778528776) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370117) (lf 3457359) (lf 110511187370117) (lf 110511187370117)) (node (lf 100617059360903) (lf 6420151563962208682000) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044945627757707400) (lf 963882476215304232) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 120955675049996) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892722831) (lf 3506557) (lf 13892722831) (lf 13892722831)) (node (lf 133602945179827) (lf 702645107438092312) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832787653) (lf 1135039055815114796) (lf 14832787653) (lf 14832787653)) (node (lf 7986667575) (lf 108864268189756) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 918820090991370268) (lf 10537312389) (lf 10537312389)) (node (lf 31339772813337) (lf 8043681219631762702360) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241869853) (lf 9298059835337991585850) (lf 6241869853) (lf 6241869853)) (node (lf 2056439) (lf 7453367414664683094076) (lf 2056439) (lf 2056439)))) (node (node (node (lf 872488965) (lf 3408175) (lf 872488965) (lf 872488965)) (node (lf 103914386137229) (lf 927848737836482614) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940561512800755778) (lf 963856090218020892) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 66528037642281) (lf 7231970428395444469768) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 702640714760290320) (lf 1400875) (lf 1400875)) (node (lf 129207314800843) (lf 1135039055815114792) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723048) (lf 6936804515414115024916) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956877) (lf 878300893047848976) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286613) (lf 819738698689347608) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761367) (lf 7527091336166825705524) (lf 1761367) (lf 1761367)) (node (lf 8121032761) (lf 115462009143366) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282159251) (lf 100066497314856) (lf 12282159251) (lf 12282159251)) (node (lf 101717040857240) (lf 963853891194765336) (lf 101717040857240) (lf 101717040857240)) (node (lf 16980353181) (lf 8855419050058031251528) (lf 16980353181) (lf 16980353181)) (node (lf 3195139) (lf 8560280145480326545468) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 4764803079) (lf 4764803079)) (node (lf 1319067) (lf 1135014320964337722) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 131948911886376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957033566408) (lf 91268860657676) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 42333143965709) (lf 3228009) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094009387) (lf 927820693310373904) (lf 4094009387) (lf 4094009387)) (node (lf 6241755149) (lf 981883680853491756) (lf 6241755149) (lf 6241755149)) (node (lf 16577880275) (lf 120957419880486) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 878300893584719896) (lf 10403094675) (lf 10403094675)) (node (lf 846777897163571348) (lf 927825091356885016) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 991319) (lf 7896125296833490157620) (lf 991319) (lf 991319)) (node (lf 16846250171) (lf 6936741474914936373286) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715094462601) (lf 98960543219756) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260044443) (lf 963856087935942684) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876131) (lf 1080976068808933452) (lf 1876131) (lf 1876131)) (lf 3227913))) (node (node (node (lf 22541129293829) (lf 3260741) (lf 22541129293829) (lf 22541129293829)) (node (lf 10805780625) (lf 113262784872526) (lf 10805780625) (lf 10805780625)) (node (lf 57729259987013) (lf 963870381587218472) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389533773) (lf 101164465455116) (lf 8389533773) (lf 8389533773))) (node (node (lf 7526974222789667537028) (lf 3277173) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384971407) (lf 7527091316375616405520) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717255) (lf 1080973869248479276) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724918087124272316468) (lf 108863597101106) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182836929063844724740) (lf 89620399194136) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 8043591147639215128600) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 9298140896832749518900) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224522429) (lf 9002857882564526833714) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10537361555) (lf 10939727916) (lf 10537361555) (lf 10537361555)) (node (lf 68723570745373) (lf 1134992876326191132) (lf 68723570745373) (lf 68723570745373)) (node (lf 958565) (lf 7231754255613330292744) (lf 958565) (lf 958565)) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3522857) (lf 1597573) (lf 1597573)) (node (lf 85837127663781805736230924) (lf 963877534721294388) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105505) (lf 7896107269240841109532) (lf 2105505) (lf 2105505)) (node (lf 16040911015) (lf 120955406614536) (lf 16040911015) (lf 16040911015))) (node (node (lf 900799099506311300) (lf 3227987) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 819750800901554310) (lf 7526956208386795044880) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033081294923) (lf 1135019264605519912) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 93468420816916) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 3408255) (lf 13892706439) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 6862891440528599253016) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14161584277) (lf 7600869301964008489006) (lf 14161584277) (lf 14161584277)) (node (lf 16577781975) (lf 120958896275516) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 1080953531236483100) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 7600977376260437671960) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369933) (lf 1080966173204283450) (lf 8389369933) (lf 8389369933)) (node (lf 2105473) (lf 8560172059089269456956) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3522863) (lf 4630618117) (lf 4630618117)) (node (lf 6936696433977169445004) (lf 1080971125167358006) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953940561512599404548) (lf 1080949680529866780) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108807751488355205487820840) (lf 8560136001704948105224) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476787339) (lf 3473761) (lf 11476787339) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 819734300642836496) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634058124478226456770) (lf 918829986595848236) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 9002857866071852417044) (lf 1990771) (lf 1990771))) (node (node (lf 10805715085) (lf 107212048367632) (lf 10805715085) (lf 10805715085)) (node (lf 11363716799950966136882) (lf 927825091356852248) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7986667591) (lf 7600896326860307644468) (lf 7986667591) (lf 7986667591)) (node (lf 8389615707) (lf 115462277578826) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 113262784528424) (lf 14429905047) (lf 14429905047)) (node (lf 11584825526706189451290) (lf 9298140881439586730008) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 843877) (lf 9298239987019668127816) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 111063828348996) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 11208302727) (lf 11208302727)) (node (lf 1269903) (lf 1080973869248479267) (lf 1269903) (lf 1269903)) (node (lf 113812943986823) (lf 95665565057064) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449960523) (lf 103363488743436) (lf 7449960523) (lf 7449960523))) (node (node (lf 81000834017446539126980612) (lf 3178861) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 79172890624016) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 900819985864507436) (lf 121509793849485) (lf 121509793849485)) (node (lf 16309182643) (lf 101166478721066) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 878304192119652376) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319574676) (lf 83570937135128) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 598041) (lf 9298077846437966217268) (lf 598041) (lf 598041)) (node (lf 8389615733) (lf 8117414160427787976742) (lf 8389615733) (lf 8389615733))) (node (node (lf 101715631349897) (lf 107214866432044) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126003273486385306) (lf 1134992876326158364) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1892515) (lf 1135020364117508174) (lf 1892515) (lf 1892515)) (lf 3293453))) (node (node (node (lf 40133852274697) (lf 3211591) (lf 40133852274697) (lf 40133852274697)) (node (lf 352291) (lf 117658683899990) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 900822184887795752) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778626093) (lf 103363488743436) (lf 6778626093) (lf 6778626093))) (node (node (lf 918820095555379332) (lf 3424633) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1974417) (lf 900799098364952592) (lf 1974417) (lf 1974417)) (node (lf 130855776862350) (lf 981896874993221676) (lf 130855776862350) (lf 130855776862350)) (node (lf 16443662517) (lf 120958225186866) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516071190675) (lf 89620666974236) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669463) (lf 7527091320773662916632) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855819) (lf 7527172402059630149686) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345000124) (lf 8560136028093227171896) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12550627475) (lf 138551552344108) (lf 12550627475) (lf 12550627475)) (node (lf 12685107357) (lf 6862999529118679597084) (lf 12685107357) (lf 12685107357)) (node (lf 15638241477) (lf 81372987424776) (lf 15638241477) (lf 15638241477)) (lf 3473693))))) (node (node (node (node (node (lf 90117) (lf 3440927) (lf 90117) (lf 90117)) (node (lf 8043618171440365453450) (lf 963877534318641198) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685058205) (lf 8043591149838238384156) (lf 12685058205) (lf 12685058205)) (node (lf 7986815079) (lf 8117233999950018412552) (lf 7986815079) (lf 7986815079))) (node (node (lf 79791760605869319544422404) (lf 3195211) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1368103) (lf 131954482544752) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 927851479636181032) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429788193594112835628) (lf 7748515293456293724172) (lf 13429788193594112835628) (lf 13429788193594112835628))) (node (node (lf 5301739535) (lf 3219847) (lf 5301739535) (lf 5301739535)) (node (lf 63225610018867) (lf 918813496874467344) (lf 63225610018867) (lf 63225610018867)) (node (lf 14698602707) (lf 113257751363628) (lf 14698602707) (lf 14698602707)) (node (lf 1135041812513980596) (lf 108863999754296) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 86321931657349) (lf 810737553593761820) (lf 86321931657349) (lf 86321931657349)) (node (lf 828762948696850582) (lf 7527109335172172431384) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 990912328639266970) (lf 8855355989767643299894) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1056879) (lf 108863999754296) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1204363) (lf 3309867) (lf 1204363) (lf 1204363)) (node (lf 121506572230797) (lf 107214464286772) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 7600977378459460927516) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 6936741458422261956616) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3211609) (lf 1006739467) (lf 1006739467)) (node (lf 31338833174537) (lf 9297843639466133225488) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 1080981565829988392) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911055) (lf 108861583835156) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143082815497) (lf 95668450910254) (lf 18143082815497) (lf 18143082815497)) (node (lf 1482805) (lf 8043483061248158040088) (lf 1482805) (lf 1482805)) (node (lf 16443285653) (lf 7527172397661583638574) (lf 16443285653) (lf 16443285653)) (node (lf 8121147497) (lf 1605700) (lf 8121147497) (lf 8121147497))) (node (node (lf 3691175955) (lf 1135014318951071772) (lf 3691175955) (lf 3691175955)) (node (lf 11511025036863824265240) (lf 9298077831044803428376) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16980353243) (lf 9298077857433082495048) (lf 16980353243) (lf 16980353243)) (node (lf 1056889) (lf 7748542341442337062972) (lf 1056889) (lf 1056889)))) (node (node (node (lf 10000375941) (lf 3309875) (lf 10000375941) (lf 10000375941)) (node (lf 8117414157133615890572) (lf 918836589504331834) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13490495621) (lf 100059182366760) (lf 13490495621) (lf 13490495621)) (node (lf 132506789404873) (lf 115457848393736) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129205167022219) (lf 79172890591248) (lf 129205167022219) (lf 129205167022219)) (node (lf 1679437) (lf 1135002771930857516) (lf 1679437) (lf 1679437)) (node (lf 7986896979) (lf 101166210285606) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422724115) (lf 83565836787736) (lf 3422724115) (lf 3422724115)) (node (lf 103915996995733) (lf 1134990677302902808) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804116066455) (lf 7527172400960118521908) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599027) (lf 1900648) (lf 16980599027) (lf 16980599027))) (node (node (lf 31337759285257) (lf 10939727912) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393267) (lf 783712100156768284) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 927853681478058060) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 134153572876356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 13355901063) (lf 13355901063)) (node (lf 270365) (lf 927853686511222860) (lf 270365) (lf 270365)) (node (lf 8486466157489772093634) (lf 963869282075574312) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250187) (lf 115458116829196) (lf 16846250187) (lf 16846250187))) (node (node (lf 112709673787531) (lf 3408241) (lf 112709673787531) (lf 112709673787531)) (node (lf 11745452199) (lf 7527082309176361648144) (lf 11745452199) (lf 11745452199)) (node (lf 120960038027404) (lf 900822184887795756) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727329415221) (lf 1392682) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1220629) (lf 927848735823216664) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 783709906099617816) (lf 65424633258007) (lf 65424633258007)) (node (lf 67626206978123) (lf 9298086853637220974644) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389369917) (lf 103365502009386) (lf 8389369917) (lf 8389369917))) (node (node (lf 828750302635278472) (lf 117658683621420) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570860085) (lf 900805692213264412) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 1135026961187274842) (lf 1990819) (lf 1990819)) (lf 3457297)))) (node (node (node (node (lf 155655) (lf 3162407) (lf 155655) (lf 155655)) (node (lf 51129237020685) (lf 107214061633582) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135011022429913244) (lf 7527091322972686172188) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7986798631) (lf 101164197019656) (lf 7986798631) (lf 7986798631))) (node (node (lf 110511187370119) (lf 3457357) (lf 110511187370119) (lf 110511187370119)) (node (lf 88858040197222780681601030) (lf 5756068777307456864272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127556839325892) (lf 109959216431144) (lf 127556839325892) (lf 127556839325892)) (node (lf 7584211051) (lf 111060070252556) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956875) (lf 3391869) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 9298140877041540218896) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698569875) (lf 119854821228588) (lf 14698569875) (lf 14698569875)) (node (lf 7986896983) (lf 127555697705016) (lf 7986896983) (lf 7986896983))) (node (node (lf 10268876933) (lf 837759151358033948) (lf 10268876933) (lf 10268876933)) (node (lf 1107986125593821334) (lf 9297996766251510611992) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 1135007169977974838) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 134152767569976) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1597587) (lf 3457325) (lf 1597587) (lf 1597587)) (node (lf 121506840682645) (lf 1135014320561684532) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663171) (lf 918820093944234012) (lf 1663171) (lf 1663171)) (node (lf 62129454227497) (lf 7748434226463977652232) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5033287691) (lf 3391835) (lf 5033287691) (lf 5033287691)) (node (lf 1333122668064743462) (lf 7379400270195359711248) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 129207314784459) (lf 119854821228584) (lf 129207314784459) (lf 129207314784459)) (node (lf 1974385) (lf 134150351650836) (lf 1974385) (lf 1974385))) (node (node (lf 1224996691971784716) (lf 89619861700624) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33538661834773) (lf 83565836828696) (lf 33538661834773) (lf 33538661834773)) (node (lf 134154513055892) (lf 1080959576134516782) (lf 134154513055892) (lf 134154513055892)) (node (lf 66528306077753) (lf 134153572876356) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893319) (lf 13086588968) (lf 10268893319) (lf 10268893319)) (node (lf 101717107974297) (lf 927825094175735832) (lf 101717107974297) (lf 101717107974297)) (node (lf 139103053766813) (lf 8855401035659521736776) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105585) (lf 127555966140476) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1105927) (lf 3359031) (lf 1105927) (lf 1105927)) (node (lf 221199) (lf 102265521111098) (lf 221199) (lf 221199)) (node (lf 8412634141899923931268) (lf 113254932512808) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110461640) (lf 9002956938666584981512) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 24740152582149) (lf 3342691) (lf 24740152582149) (lf 24740152582149)) (node (lf 1053944578863022218) (lf 837748699420786704) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5167996941) (lf 918833285130780716) (lf 5167996941) (lf 5167996941)) (node (lf 16846332147) (lf 111061815083046) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 783715955561054232) (lf 5570453523) (lf 5570453523)) (node (lf 134702859493557) (lf 837753097467297816) (lf 134702859493557) (lf 134702859493557)) (node (lf 135254360244374) (lf 900818889574252596) (lf 135254360244374) (lf 135254360244374)) (node (lf 16846315739) (lf 127558113624156) (lf 16846315739) (lf 16846315739))) (node (node (lf 84626873552489231146975240) (lf 95668450738220) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 102816351084699) (lf 900805692213231644) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925349) (lf 8855419052257054507084) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 127558113624156) (lf 3383707) (lf 3383707)))) (node (node (node (lf 22541129293831) (lf 3178821) (lf 22541129293831) (lf 22541129293831)) (node (lf 10805813401) (lf 1135019269370642508) (lf 10805813401) (lf 10805813401)) (node (lf 8486466157489704943750) (lf 1135006070465789992) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584178221) (lf 6789149493632830849036) (lf 7584178221) (lf 7584178221))) (node (node (lf 112710479126669) (lf 3506545) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 8855247882485865283600) (lf 16040452263) (lf 16040452263)) (node (lf 43435743043599) (lf 918844280247222316) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250681444) (lf 101167015591986) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 83417800140907063963435012) (lf 1080947480969109528) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437512781245968597014) (lf 7527082313574408159256) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 12765696388745191309338) (lf 9298122882434240004148) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139105067049149) (lf 9002839868166017318962) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107144219) (lf 131952334995500) (lf 6107144219) (lf 6107144219)) (node (lf 33538661785629) (lf 981870486713892892) (lf 33538661785629) (lf 33538661785629)) (node (lf 860261) (lf 6124949611188743929864) (lf 860261) (lf 860261)) (lf 3178773)))) (node (node (node (node (lf 1138821) (lf 3375401) (lf 1138821) (lf 1138821)) (node (lf 85837127537679366701088780) (lf 900827139937992756) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 2105533) (lf 837755300651417628) (lf 2105533) (lf 2105533)) (node (lf 15638257863) (lf 111059801817096) (lf 15638257863) (lf 15638257863))) (node (node (lf 110511187435657) (lf 3490127) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005875364007) (lf 6641512492847125954576) (lf 127005875364007) (lf 127005875364007)) (node (lf 127556839325832) (lf 981896874993221672) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449927727) (lf 127552744914956) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222795) (lf 3539325) (lf 11745222795) (lf 11745222795)) (node (lf 102816485367955) (lf 702645107706527768) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443482323) (lf 138546787581996) (lf 16443482323) (lf 16443482323)) (node (lf 113038991888536552793096246) (lf 111063291478076) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12147990677) (lf 918841536836894748) (lf 12147990677) (lf 12147990677)) (node (lf 66524279136309) (lf 8855337958876459368472) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605901) (lf 9298077849736501100602) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056431) (lf 107764756545596) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1409359877) (lf 3440943) (lf 1409359877) (lf 1409359877)) (node (lf 121506572181645) (lf 963877534855512118) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953832472922519257092) (lf 8855419025868775440412) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129453998121) (lf 103363220307976) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10403029131) (lf 3375457) (lf 10403029131) (lf 10403029131)) (node (lf 32438747504683) (lf 9297861653864642740240) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416439435) (lf 138546787581992) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194345) (lf 7231970434992514236436) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956873) (lf 819744752043212816) (lf 9731956873) (lf 9731956873)) (node (lf 64325524332597) (lf 837753097467265048) (lf 64325524332597) (lf 64325524332597)) (node (lf 5839151175) (lf 819754096281436212) (lf 5839151175) (lf 5839151175)) (node (lf 113643749955258445950943288) (lf 127556637229126) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642899) (lf 107214597963816) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 9298122867041077215256) (lf 1531963) (lf 1531963)) (node (lf 139103053652125) (lf 981894677983346760) (lf 139103053652125) (lf 139103053652125)) (node (lf 3219847) (lf 9003056046445689634876) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3522871) (lf 4765048839) (lf 4765048839)) (node (lf 1319063) (lf 918844288233209928) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 8053424168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 93467883945996) (lf 1925227) (lf 1925227))) (node (node (lf 42334217707533) (lf 3260777) (lf 42334217707533) (lf 42334217707533)) (node (lf 3020251149) (lf 963849490866208784) (lf 3020251149) (lf 3020251149)) (node (lf 12249052438445024641036) (lf 1080962874132037676) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577880243) (lf 127554489745446) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 819744752580083736) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675520925874) (lf 963853888912719896) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 712729) (lf 8043699249423435006004) (lf 712729) (lf 712729)) (node (lf 16846119099) (lf 6936777503711955402790) (lf 16846119099) (lf 16846119099))) (node (node (lf 88520954912905) (lf 107214463729708) (lf 88520954912905) (lf 88520954912905)) (node (lf 846779546229620890) (lf 981870486713860124) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1925351) (lf 1135019264605880396) (lf 1925351) (lf 1925351)) (lf 3293449))) (node (node (node (lf 40133315338245) (lf 3293509) (lf 40133315338245) (lf 40133315338245)) (node (lf 1319065) (lf 1135020368882270286) (lf 1319065) (lf 1319065)) (node (lf 40136939708425) (lf 1080963973643681832) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389533741) (lf 8117396131735627300876) (lf 8389533741) (lf 8389533741))) (node (node (lf 918813498284261508) (lf 3309941) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071952929991475342) (lf 819734305072136208) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130855776895174) (lf 109959216431148) (lf 130855776895174) (lf 130855776895174)) (node (lf 13724936101522781798452) (lf 111062620389426) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10182836931262867980292) (lf 107212585238552) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669491) (lf 8855247886883911794712) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 1080962874669400116) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664395965) (lf 9002902918560800620594) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537361547) (lf 8053612588) (lf 10537361547) (lf 10537361547)) (node (lf 11658617006051033448476) (lf 6641611578635998052380) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 827461) (lf 76974940848136) (lf 827461) (lf 827461)) (lf 3375389)))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 1138823) (lf 1138823)) (node (lf 86322065875085) (lf 981891933230809140) (lf 86322065875085) (lf 86322065875085)) (node (lf 140750106329248) (lf 8043681221830785957916) (lf 140750106329248) (lf 140750106329248)) (node (lf 16577781959) (lf 127552476479496) (lf 16577781959) (lf 16577781959))) (node (node (lf 900803497552822404) (lf 3277139) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1035927981531652258) (lf 7895891089861657165840) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033081278475) (lf 1080977167783411752) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194319) (lf 97866467393556) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892968591) (lf 3441023) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 7379400274593406222360) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443400341) (lf 8043591159733843034158) (lf 16443400341) (lf 16443400341)) (node (lf 16577781943) (lf 127555966140476) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910035) (lf 1080971123422527516) (lf 1677910035) (lf 1677910035)) (node (lf 31339638497305) (lf 7896125281440327368728) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241755165) (lf 1135009369001230394) (lf 6241755165) (lf 6241755165)) (node (lf 8658067577) (lf 7453376421863937851452) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 4630683653) (lf 4630683653)) (node (lf 8117288054694580748428) (lf 100066497855542) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13758963909) (lf 9298239962830412316700) (lf 13758963909) (lf 13758963909)) (node (lf 108807456308923179341512744) (lf 9002857859474782650376) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624270987) (lf 3490145) (lf 13624270987) (lf 13624270987)) (node (lf 90068884532267569981440010) (lf 900799095143464976) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 927837185984806956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986913395) (lf 120956211920916) (lf 7986913395) (lf 7986913395))) (node (node (lf 10805715081) (lf 1134996725959720976) (lf 10805715081) (lf 10805715081)) (node (lf 11363716799950966136852) (lf 963853888912687128) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5839052823) (lf 8043618184630142189620) (lf 5839052823) (lf 5839052823)) (node (lf 8389615675) (lf 120959835799626) (lf 8389615675) (lf 8389615675))) (node (node (lf 7896026202252887867526) (lf 117660831105064) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11585104750433446281242) (lf 1080947481506611224) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 876645) (lf 1135017065582624840) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 7748542345840383574084) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 13355786375) (lf 13355786375)) (node (lf 1237135) (lf 1080973872671359048) (lf 1237135) (lf 1237135)) (node (lf 127008023060679) (lf 819754091852234792) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255266891) (lf 107761535320076) (lf 8255266891) (lf 8255266891))) (node (node (lf 81000834017453136398098442) (lf 3195245) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1360112928808026126) (lf 1134986279256424464) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 121509793800333) (lf 918834384642424876) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 103365502009386) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 900809545872900120) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675520925844) (lf 1134990677302935576) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 991257) (lf 7896134304032744914996) (lf 991257) (lf 991257)) (node (lf 8658067573) (lf 108862791794726) (lf 8658067573) (lf 8658067573))) (node (node (lf 6789122479188201341064) (lf 112161125400620) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126002723126591642) (lf 783712100156801052) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990891) (lf 981902374564741206) (lf 1990891) (lf 1990891)) (lf 3326221))) (node (node (node (lf 40134926016521) (lf 3260743) (lf 40134926016521) (lf 40134926016521)) (node (lf 417827) (lf 117660831383638) (lf 417827) (lf 417827)) (node (lf 7047028805) (lf 1080966172666970152) (lf 7047028805) (lf 7047028805)) (node (lf 8389238829) (lf 8117414146134136815628) (lf 8389238829) (lf 8389238829))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 16107552912) (lf 9298059812248247402512) (lf 16107552912) (lf 16107552912)) (node (lf 1071970524325265550) (lf 1080976068271767596) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980549861) (lf 127555295051826) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268876947) (lf 107212853018652) (lf 10268876947) (lf 10268876947)) (node (lf 100617327796375) (lf 7600878297068635340824) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 8855337975369133785142) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606779068) (lf 9002857885863061717048) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698111123) (lf 810743601377476654) (lf 14698111123) (lf 14698111123)) (node (lf 16980091067) (lf 7379508363183486566428) (lf 16980091067) (lf 16980091067)) (node (lf 16443547845) (lf 6789068426640514777096) (lf 16443547845) (lf 16443547845)) (lf 3490077))))) (node (node (node (node (node (lf 155653) (lf 3473695) (lf 155653) (lf 155653)) (node (lf 1286173) (lf 981880387217866798) (lf 1286173) (lf 1286173)) (node (lf 16980091061) (lf 8855247889082935050268) (lf 16980091061) (lf 16980091061)) (node (lf 7047274567) (lf 91268592222216) (lf 7047274567) (lf 7047274567))) (node (node (lf 79791760605869320014209028) (lf 3244363) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 30239724216359) (lf 1135039058432458864) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514274869385) (lf 963880277192015912) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788190295175299116) (lf 8117450174931155845132) (lf 13429788190295175299116) (lf 13429788190295175299116))) (node (node (lf 5301723147) (lf 3277179) (lf 5301723147) (lf 5301723147)) (node (lf 63225878454323) (lf 9298077826646756917264) (lf 63225878454323) (lf 63225878454323)) (node (lf 16309215443) (lf 1080981565829988396) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 1507384) (lf 2023543) (lf 2023543))) (node (node (lf 99516339658901) (lf 878300893853155356) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107986675685277862) (lf 7600896311467144855576) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1126020867820241050) (lf 918834387595395126) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1007727) (lf 111063023042616) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1335435) (lf 3326251) (lf 1335435) (lf 1335435)) (node (lf 121508719730843) (lf 1135006070465789987) (lf 121508719730843) (lf 121508719730843)) (node (lf 680003) (lf 7896125283639350624284) (lf 680003) (lf 680003)) (node (lf 66528037642343) (lf 93467615510536) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812045835) (lf 3277145) (lf 1812045835) (lf 1812045835)) (node (lf 57728185999399) (lf 702640709391581200) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410416455883) (lf 117655797940264) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 1212436) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035172900632860393480) (lf 878285499884830736) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538930286643) (lf 8855139800492854706200) (lf 33538930286643) (lf 33538930286643)) (node (lf 134155184259268) (lf 8855337970971087274030) (lf 134155184259268) (lf 134155184259268)) (node (lf 70926621122665) (lf 115461874925636) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3691175943) (lf 2953117731) (lf 3691175943) (lf 3691175943)) (node (lf 94300641405253634983526424) (lf 7896134288639582126104) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14832853149) (lf 8855365006862502707272) (lf 14832853149) (lf 14832853149)) (node (lf 1056881) (lf 8117477222917199183932) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13221601413) (lf 3326259) (lf 13221601413) (lf 13221601413)) (node (lf 270363) (lf 963877535123947578) (lf 270363) (lf 270363)) (node (lf 15369609413) (lf 102258474057768) (lf 15369609413) (lf 15369609413)) (node (lf 132506789388489) (lf 120955406614536) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 3228003) (lf 1155085) (lf 1155085)) (node (lf 837765199679471754) (lf 1134986279256391696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5167996997) (lf 819754091852234796) (lf 5167996997) (lf 5167996997)) (node (lf 7986896947) (lf 103365233573926) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570207763) (lf 89620398571544) (lf 5570207763) (lf 5570207763)) (node (lf 134702859460787) (lf 783709901133545496) (lf 134702859460787) (lf 134702859460787)) (node (lf 135254360342726) (lf 7896107282434980642868) (lf 135254360342726) (lf 135254360342726)) (node (lf 16980599019) (lf 1998964) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677893641) (lf 13087211560) (lf 1677893641) (lf 1677893641)) (node (lf 103916399583387) (lf 810733698323644444) (lf 103916399583387) (lf 103916399583387)) (node (lf 876579) (lf 8043744298613848326220) (lf 876579) (lf 876579)) (node (lf 3416479) (lf 120959567364166) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13356032135) (lf 3309885) (lf 13356032135) (lf 13356032135)) (node (lf 2214797329) (lf 963882483530252364) (lf 2214797329) (lf 2214797329)) (node (lf 7896134315035445444742) (lf 981883680853491752) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250155) (lf 120955675049996) (lf 16846250155) (lf 16846250155))) (node (node (lf 112710479093899) (lf 3441009) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745452175) (lf 7600869285471334072336) (lf 11745452175) (lf 11745452175)) (node (lf 990904631520952460) (lf 918836583665713196) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867109) (lf 120957688315946) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 15944596496403) (lf 963859940656201752) (lf 15944596496403) (lf 15944596496403)) (node (lf 11437233557518980268054) (lf 9297942723055982067736) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 67626072694859) (lf 8043744285419708792884) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658288700) (lf 6936804531906789441586) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 828750302635262088) (lf 117660831105068) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 33539064438813) (lf 918820090991181852) (lf 33539064438813) (lf 33539064438813)) (node (lf 1597603) (lf 1135039055815180400) (lf 1597603) (lf 1597603)) (lf 3490065)))) (node (node (node (node (lf 155659) (lf 3211559) (lf 155659) (lf 155659)) (node (lf 51131384569877) (lf 1135002774548742190) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548473) (lf 819740902141902876) (lf 1548473) (lf 1548473)) (node (lf 6912794663) (lf 103363220307976) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122371432581) (lf 3359055) (lf 84122371432581) (lf 84122371432581)) (node (lf 88859811084653856798556166) (lf 684626310882066448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514207752328) (lf 1135017065582231592) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584211047) (lf 7748542315054057996300) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956871) (lf 3416479) (lf 9731956871) (lf 9731956871)) (node (lf 102816619602099) (lf 1080943083460100112) (lf 102816619602099) (lf 102816619602099)) (node (lf 16309182611) (lf 1135026961187029036) (lf 16309182611) (lf 16309182611)) (node (lf 7986896951) (lf 134152767569976) (lf 7986896951) (lf 7986896951))) (node (node (lf 12147957909) (lf 900827138327379996) (lf 12147957909) (lf 12147957909)) (node (lf 1515577) (lf 7527172385566955733016) (lf 1515577) (lf 1515577)) (node (lf 6241869901) (lf 8855337977568157040698) (lf 6241869901) (lf 6241869901)) (node (lf 2105591) (lf 9003002001051137835064) (lf 2105591) (lf 2105591)))) (node (node (node (lf 7158066364012550996100) (lf 3506477) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103914654638221) (lf 837769597188259894) (lf 103914654638221) (lf 103914654638221)) (node (lf 1728707) (lf 9298077833243826683932) (lf 1728707) (lf 1728707)) (node (lf 66527500738601) (lf 9002812823478508863496) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2885902347) (lf 3473755) (lf 2885902347) (lf 2885902347)) (node (lf 10920940896786378440712) (lf 7526974222785304559632) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120410282221707) (lf 1135026961187029032) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211049) (lf 6936723450620822208532) (lf 7584211049) (lf 7584211049))) (node (node (lf 1224996691971784712) (lf 783715955024183312) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64325524299827) (lf 783709901133512728) (lf 64325524299827) (lf 64325524299827)) (node (lf 1098999269451923604) (lf 1135002771931463726) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121131065) (lf 111063962566726) (lf 8121131065) (lf 8121131065))) (node (node (lf 12282175639) (lf 95668450738216) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 9298086838244058185752) (lf 12416639129) (lf 12416639129)) (node (lf 16980353229) (lf 963880279473832008) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 134153036005436) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 1543577607) (lf 1543577607)) (node (lf 188431) (lf 107214866939962) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 117653515894824) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 81373255860236) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42332338626565) (lf 3178857) (lf 42332338626565) (lf 42332338626565)) (node (lf 8633913991695749628042) (lf 900799095143497744) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241755205) (lf 927840484519739436) (lf 6241755205) (lf 6241755205)) (node (lf 16443662547) (lf 1359910) (lf 16443662547) (lf 16443662547))) (node (node (lf 82814444134824463330082835) (lf 878297595049787416) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025301) (lf 900803493190008856) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108003719927611542) (lf 9298059832039456702516) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846315707) (lf 134155183489116) (lf 16846315707) (lf 16846315707))) (node (node (lf 84122774184073) (lf 98959536521251) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260109995) (lf 918820090991149084) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 981896877006602316) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 134155183489116) (lf 3178761) (lf 3178761)))) (node (node (node (lf 22541666164743) (lf 3195205) (lf 22541666164743) (lf 22541666164743)) (node (lf 10805813393) (lf 963883583041880142) (lf 10805813393) (lf 10805813393)) (node (lf 1646665) (lf 900819985864507432) (lf 1646665) (lf 1646665)) (node (lf 8389533797) (lf 8560036924712169029644) (lf 8389533797) (lf 8389533797))) (node (node (lf 112710479093893) (lf 3539313) (lf 112710479093893) (lf 112710479093893)) (node (lf 96218744414351) (lf 810727105817378832) (lf 96218744414351) (lf 96218744414351)) (node (lf 1504262753983479822) (lf 963880277192015916) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 112434676557187077582389300) (lf 103366038880306) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10182728842672787832836) (lf 1080947480969371672) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11437512780695877238806) (lf 7600869289869380583448) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733439179) (lf 8855419039062914973748) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 103366038880306) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3959644179) (lf 131954482479148) (lf 3959644179) (lf 3959644179)) (node (lf 68723570810925) (lf 1080949679992438812) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852597349) (lf 6789032397843495747592) (lf 7852597349) (lf 7852597349)) (lf 3293461)))) (node (node (node (node (lf 1204357) (lf 3424553) (lf 1204357) (lf 1204357)) (node (lf 85837127663781805736280084) (lf 927848737702264884) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515681) (lf 7527172387765978988572) (lf 1515681) (lf 1515681)) (node (lf 15638257831) (lf 1114120) (lf 15638257831) (lf 15638257831))) (node (node (lf 684626317392527492) (lf 3539279) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005338427527) (lf 6862873421732043227152) (lf 127005338427527) (lf 127005338427527)) (node (lf 127556839309448) (lf 1080976068271767592) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449731119) (lf 8560280119092047478796) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706443) (lf 3359103) (lf 13892706443) (lf 13892706443)) (node (lf 133603213615283) (lf 6420169582758764707864) (lf 133603213615283) (lf 133603213615283)) (node (lf 14832787605) (lf 7379508373079091216430) (lf 14832787605) (lf 14832787605)) (node (lf 16577880279) (lf 1540156) (lf 16577880279) (lf 16577880279))) (node (node (lf 12147925125) (lf 927848736091652124) (lf 12147925125) (lf 12147925125)) (node (lf 31339772715033) (lf 900803496411463704) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398229021) (lf 8855401027962940342330) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023663) (lf 7748515319844572790844) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3457327) (lf 4630585349) (lf 4630585349)) (node (lf 121508719730837) (lf 981884785264377910) (lf 121508719730837) (lf 121508719730837)) (node (lf 97926681079912863791333380) (lf 981870488727535644) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500509225) (lf 7748479262460251439112) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476770955) (lf 3408225) (lf 11476770955) (lf 11476770955)) (node (lf 90068884532267570048622626) (lf 79167790317584) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 129206509461643) (lf 810743593928343596) (lf 129206509461643) (lf 129206509461643)) (node (lf 17248952553) (lf 7305757411287486660628) (lf 17248952553) (lf 17248952553))) (node (node (lf 88520417976457) (lf 837759150552727568) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864341) (lf 900803493189976088) (lf 64325255864341) (lf 64325255864341)) (node (lf 7986667603) (lf 7379535397975390371892) (lf 7986667603) (lf 7986667603)) (node (lf 2056315) (lf 134153707094086) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 102265520603176) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 8855419023669752184856) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135028616763637916) (lf 9298140907827865796680) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3227907) (lf 7453376426261984362564) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3178809) (lf 9597689991) (lf 9597689991)) (node (lf 1319055) (lf 963880282359513160) (lf 1319055) (lf 1319055)) (node (lf 118211393167559) (lf 138546786959400) (lf 118211393167559) (lf 118211393167559)) (node (lf 876619) (lf 97865930522636) (lf 876619) (lf 876619))) (node (node (lf 42334217805837) (lf 3309929) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094009357) (lf 981863889644126224) (lf 4094009357) (lf 4094009357)) (node (lf 121509793849541) (lf 98964099989548) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846315731) (lf 134151559610406) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 878301993096364056) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 981868287690637336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120885273) (lf 8855355988668131672116) (lf 8120885273) (lf 8120885273)) (node (lf 9298289549712696230074) (lf 7748434242956652068902) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 101715631349909) (lf 100066497314860) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126003273486450858) (lf 1080949679992406044) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1990887) (lf 963883578008715342) (lf 1990887) (lf 1990887)) (lf 3326217))) (node (node (node (lf 22541666164741) (lf 3342661) (lf 22541666164741) (lf 22541666164741)) (node (lf 1319057) (lf 981902379597906006) (lf 1319057) (lf 1319057)) (node (lf 7047028807) (lf 100063611633704) (lf 7047028807) (lf 7047028807)) (node (lf 7583932461) (lf 8560117989505461846028) (lf 7583932461) (lf 7583932461))) (node (node (lf 918820095555379338) (lf 3252619) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1433745) (lf 7527172381168909221904) (lf 1433745) (lf 1433745)) (node (lf 113813011087502) (lf 1135017065582231596) (lf 113813011087502) (lf 113813011087502)) (node (lf 13724936103172250566708) (lf 1458226) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10182836931263069331460) (lf 1134996726496591896) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 101717107859607) (lf 810731503863889944) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 9298239976024551850036) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975708) (lf 127555295051826) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550643867) (lf 13087211564) (lf 12550643867) (lf 12550643867)) (node (lf 95509714816837451367415836) (lf 7379481341585722294300) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7852564549) (lf 8117197971152999383048) (lf 7852564549) (lf 7852564549)) (lf 3391773)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 103914386186389) (lf 1080962877555081268) (lf 103914386186389) (lf 103914386186389)) (node (lf 1597507) (lf 8855337961075482624028) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 134149546344456) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803498022609030) (lf 3293523) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1035923583015338118) (lf 8043465042451602014224) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 113257751363624) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194287) (lf 101165002326036) (lf 16175194287) (lf 16175194287))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 7526974227183351070744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443482309) (lf 8855247898978539700270) (lf 16443482309) (lf 16443482309)) (node (lf 16577650871) (lf 134153036005436) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910023) (lf 89620667629596) (lf 1677910023) (lf 1677910023)) (node (lf 66524279119913) (lf 8043699234030272217112) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369885) (lf 7896125307828606435400) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 108864268189756) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 9463472261) (lf 9463472261)) (node (lf 8117414157133615939732) (lf 107214598504502) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907840344261) (lf 1134992876326813724) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751456828358694338600) (lf 7305793433487435923464) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476885643) (lf 3514795) (lf 11476885643) (lf 11476885643)) (node (lf 102816082649227) (lf 918813493921382416) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634004080183119200394) (lf 963865983540641836) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255348851) (lf 9003056024455457079316) (lf 8255348851) (lf 8255348851))) (node (node (lf 720655664502898824) (lf 734172511369134104) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103916265447603) (lf 981868287690604568) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804116164807) (lf 8855274923874838855732) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332411) (lf 127556905664586) (lf 8255332411) (lf 8255332411))) (node (node (lf 1253401) (lf 119857706909736) (lf 1253401) (lf 1253401)) (node (lf 11585104750433446215706) (lf 9298239960631389061144) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 942181) (lf 7896134317226884448332) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 8117477227315245695044) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 11208351879) (lf 11208351879)) (node (lf 87971266216078) (lf 1080973869248479299) (lf 87971266216078) (lf 87971266216078)) (node (lf 118210990497927) (lf 837768490630152232) (lf 118210990497927) (lf 118210990497927)) (node (lf 7181262891) (lf 108861046964236) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000834017453136196747268) (lf 3244397) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1360147563759878182) (lf 6641611572038928285712) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 120960038027460) (lf 963870381587218476) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007157) (lf 107763548586026) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 900827138058944536) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 7527055291976643887128) (lf 1499191) (lf 1499191)) (node (lf 8120770585) (lf 8043708256622689763380) (lf 8120770585) (lf 8120770585)) (node (lf 8389566557) (lf 127554489745446) (lf 8389566557) (lf 8389566557))) (node (node (lf 720660063086346376) (lf 112163272884268) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1548349) (lf 810733698323677212) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 1080981566367072342) (lf 1925315) (lf 1925315)) (lf 3375377))) (node (node (node (lf 40134926082057) (lf 3293511) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368227) (lf 1135024766928781398) (lf 1368227) (lf 1368227)) (node (lf 4899512329) (lf 102262634922024) (lf 4899512329) (lf 4899512329)) (node (lf 13429788193594113032268) (lf 7305793435686459179020) (lf 13429788193594113032268) (lf 13429788193594113032268))) (node (node (lf 1140973579) (lf 3473785) (lf 1140973579) (lf 1140973579)) (node (lf 1466419) (lf 7896125277042280857616) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 112158239719468) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 134152364916786) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516339626131) (lf 89620667007004) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418983) (lf 8855256894083166552088) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 900819989085880374) (lf 138003407855771) (lf 138003407855771)) (node (lf 1139548161054572732) (lf 7305793459875714990136) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12550627467) (lf 878300895061114926) (lf 12550627467) (lf 12550627467)) (node (lf 103916399665309) (lf 7527082315773431414812) (lf 103916399665309) (lf 103916399665309)) (node (lf 134155989721284) (lf 6936642379230459625480) (lf 134155989721284) (lf 134155989721284)) (lf 3522845))))) (node (node (node (node (node (lf 286725) (lf 3490079) (lf 286725) (lf 286725)) (node (lf 33537051025421) (lf 1080959579020197934) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091037) (lf 810733702887145500) (lf 16980091037) (lf 16980091037)) (node (lf 7047274535) (lf 93467615510536) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432583) (lf 3293515) (lf 84122371432583) (lf 84122371432583)) (node (lf 30239321546759) (lf 1135039060579942512) (lf 30239321546759) (lf 30239321546759)) (node (lf 128106595147913) (lf 981894675969933352) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788193593710182444) (lf 8560172032700990390284) (lf 13429788193593710182444) (lf 13429788193593710182444))) (node (node (lf 5301723143) (lf 3309947) (lf 5301723143) (lf 5301723143)) (node (lf 63225878437907) (lf 963849493148254224) (lf 63225878437907) (lf 63225878437907)) (node (lf 14430134419) (lf 117655797940268) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 115461069619256) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537345173) (lf 819744752848519196) (lf 10537345173) (lf 10537345173)) (node (lf 1107986675685277846) (lf 8855274908481676066840) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1126020867820175514) (lf 8855401025763917086774) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 974959) (lf 120958627840056) (lf 974959) (lf 974959)))) (node (node (node (lf 1597579) (lf 3375405) (lf 1597579) (lf 1597579)) (node (lf 88521223348365) (lf 1135006073083625524) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 8043699236229295472668) (lf 1614019) (lf 1614019)) (node (lf 62129454243881) (lf 6936777487219280986120) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2885787659) (lf 3342681) (lf 2885787659) (lf 2885787659)) (node (lf 57727112241161) (lf 702640709660016656) (lf 57727112241161) (lf 57727112241161)) (node (lf 129206509478091) (lf 1135024762163740712) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040714415) (lf 115458653700116) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035172900632860393480) (lf 734172510832263184) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339638579221) (lf 702645112806801432) (lf 31339638579221) (lf 31339638579221)) (node (lf 120960373522580) (lf 900815591039369262) (lf 120960373522580) (lf 120960373522580)) (node (lf 8658034805) (lf 120959433146436) (lf 8658034805) (lf 8658034805))) (node (node (lf 5838921751) (lf 10939105320) (lf 5838921751) (lf 5838921751)) (node (lf 11511308765289750265880) (lf 8043708241229526974488) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139103053766861) (lf 9298086864632337252424) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050865) (lf 115461338054716) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221666949) (lf 3375413) (lf 13221666949) (lf 13221666949)) (node (lf 270351) (lf 1080966176089964602) (lf 270351) (lf 270351)) (node (lf 13758931077) (lf 109955994976296) (lf 13758931077) (lf 13758931077)) (node (lf 1080992019110461640) (lf 127552476479496) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 15944059559947) (lf 3260771) (lf 15944059559947) (lf 15944059559947)) (node (lf 1053944579064422562) (lf 783705503087034384) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 42336231399437) (lf 837768490630152236) (lf 42336231399437) (lf 42336231399437)) (node (lf 7718199347) (lf 107763280150566) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570224147) (lf 83567380365336) (lf 5570224147) (lf 5570224147)) (node (lf 134702322573461) (lf 810731499300421656) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211594469526) (lf 8043681235024925491252) (lf 118211594469526) (lf 118211594469526)) (node (lf 16980599003) (lf 127557442535506) (lf 16980599003) (lf 16980599003))) (node (node (lf 3825410069) (lf 138549404860456) (lf 3825410069) (lf 3825410069)) (node (lf 138001394393259) (lf 819740897712603164) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 8855401037858544992332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3449251) (lf 127556637229126) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 270361) (lf 1080976073842098252) (lf 270361) (lf 270361)) (node (lf 8486430125394151096454) (lf 1080962874132037672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772246187) (lf 127552744914956) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720901) (lf 3457393) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452267) (lf 7896017190651223769104) (lf 16040452267) (lf 16040452267)) (node (lf 120960037978252) (lf 1080966172666970156) (lf 120960037978252) (lf 120960037978252)) (node (lf 68727597867061) (lf 127554758180906) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944596496389) (lf 963877532842246168) (lf 15944596496389) (lf 15944596496389)) (node (lf 11437512781245968695334) (lf 6715425574329711493144) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12765561280206010400794) (lf 8855401024664405458996) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 139105067245789) (lf 7231952437086679138354) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269787) (lf 119857706909740) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 927827290380140572) (lf 68723570860077) (lf 68723570860077)) (node (lf 8929278100447367282850) (lf 5460866824533992112136) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 51131384569869) (lf 819754099167117364) (lf 51131384569869) (lf 51131384569869)) (node (lf 12685090977) (lf 9297978754052024352796) (lf 12685090977) (lf 12685090977)) (node (lf 16040927463) (lf 107761266884616) (lf 16040927463) (lf 16040927463))) (node (node (lf 110510650499205) (lf 3408207) (lf 110510650499205) (lf 110510650499205)) (node (lf 88859811120682653817520134) (lf 684626311150501904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044945627757707400) (lf 927853678659469352) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211023) (lf 8117477196528920117260) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745239183) (lf 3441021) (lf 11745239183) (lf 11745239183)) (node (lf 100617462112403) (lf 1134986279257047056) (lf 100617462112403) (lf 100617462112403)) (node (lf 8929206034056095482002) (lf 131949449314348) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798647) (lf 107764756545596) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626117) (lf 918820090991108124) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772813353) (lf 7896107267041817853976) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369947) (lf 900822188109135930) (lf 8389369947) (lf 8389369947)) (node (lf 2105583) (lf 7305793462074738245692) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1089541) (lf 3359023) (lf 1089541) (lf 1089541)) (node (lf 121506840682637) (lf 918841538581725238) (lf 121506840682637) (lf 121506840682637)) (node (lf 1613893) (lf 8855401011470265925660) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 8117396129536604045320) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5033517067) (lf 3490139) (lf 5033517067) (lf 5033517067)) (node (lf 1333122668064743432) (lf 8043483056850111528976) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 129206375243915) (lf 131949449314344) (lf 129206375243915) (lf 129206375243915)) (node (lf 8657969257) (lf 6936777493816350752788) (lf 8657969257) (lf 8657969257))) (node (node (lf 1224996691971768328) (lf 810737552788455440) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64324987412501) (lf 810731499300388888) (lf 64324987412501) (lf 64324987412501)) (node (lf 134155184144532) (lf 7379517383576880857140) (lf 134155184144532) (lf 134155184144532)) (node (lf 8658034745) (lf 1622086) (lf 8658034745) (lf 8658034745))) (node (node (lf 14429659287) (lf 98966985670696) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 8855401009271242670104) (lf 12416622745) (lf 12416622745)) (node (lf 14832738461) (lf 9298122893429356281928) (lf 14832738461) (lf 14832738461)) (node (lf 3187075) (lf 8117513251714218213436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3473719) (lf 2617319431) (lf 2617319431)) (node (lf 1288047087359016974) (lf 1135009371618508858) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 47834057990151) (lf 119852807585832) (lf 47834057990151) (lf 47834057990151)) (node (lf 131957033582792) (lf 81373255860236) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 24740957921293) (lf 3211625) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124898317) (lf 918813493921415184) (lf 33538124898317) (lf 33538124898317)) (node (lf 5167947789) (lf 963869282075574316) (lf 5167947789) (lf 5167947789)) (node (lf 16443662515) (lf 115459861659686) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 810737553325326360) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 918817891967926296) (lf 134702859460757) (lf 134702859460757)) (node (lf 712777) (lf 7600977391653600460852) (lf 712777) (lf 712777)) (node (lf 16846250203) (lf 134155988795496) (lf 16846250203) (lf 16846250203))) (node (node (lf 101715094462613) (lf 98966985670700) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001260109979) (lf 927827290380107804) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 9298140910026889052236) (lf 1876163) (lf 1876163)) (lf 3211529))) (node (node (node (lf 13745036271621) (lf 3227973) (lf 13745036271621) (lf 13745036271621)) (node (lf 1319069) (lf 1080977173353726030) (lf 1319069) (lf 1319069)) (node (lf 4899528773) (lf 918834384642424872) (lf 4899528773) (lf 4899528773)) (node (lf 7584129069) (lf 93467883945996) (lf 7584129069) (lf 7584129069))) (node (node (lf 702640716170477700) (lf 3178869) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971431) (lf 9297969740255699828752) (lf 131403384971431) (lf 131403384971431)) (node (lf 1504262753983447054) (lf 981894675969933356) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 13724936103172250681396) (lf 107764085456946) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10182836931263069331474) (lf 1080971123154092056) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 101717107957927) (lf 7896017195049270280216) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 981883682867068980) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719037) (lf 8117414167024857743410) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6107389979) (lf 8053424163) (lf 6107389979) (lf 6107389979)) (node (lf 68723570810909) (lf 85769960390684) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047258181) (lf 6936606350433440595976) (lf 7047258181) (lf 7047258181)) (lf 3326229)))) (node (node (node (node (lf 1335429) (lf 3506473) (lf 1335429) (lf 1335429)) (node (lf 85837127663781805736280076) (lf 963869287243235380) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 7600959364060951412764) (lf 2105529) (lf 2105529)) (node (lf 16040911047) (lf 115457848393736) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379382255801213173892) (lf 3162451) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875298439) (lf 7379382255796850196496) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 112158239719464) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 91269397528596) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222791) (lf 3383707) (lf 11745222791) (lf 11745222791)) (node (lf 133602810945683) (lf 6641530511643681980440) (lf 133602810945683) (lf 133602810945683)) (node (lf 16443400389) (lf 7527082325669036064814) (lf 16443400389) (lf 16443400389)) (node (lf 16577880247) (lf 115461338054716) (lf 16577880247) (lf 16577880247))) (node (node (lf 6641530511650192507012) (lf 963877533110681628) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 66524279136297) (lf 9298059816646293913624) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 963872582892437562) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754267586798) (lf 8117450201319434911804) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 1409392645) (lf 3506479) (lf 1409392645) (lf 1409392645)) (node (lf 121508719730829) (lf 1080963977066709046) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953940559313576148996) (lf 9298140883638609985564) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751488355205487820872) (lf 8117414143935113560072) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624254603) (lf 3440993) (lf 13624254603) (lf 13624254603)) (node (lf 90068884478223274941366282) (lf 810727101253877776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314768011) (lf 900815587817930796) (lf 129207314768011) (lf 129207314768011)) (node (lf 140753663541480) (lf 103364025614356) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731940489) (lf 963877532305375248) (lf 9731940489) (lf 9731940489)) (node (lf 64325524299797) (lf 918817891967893528) (lf 64325524299797) (lf 64325524299797)) (node (lf 5839151127) (lf 7527109350565335220276) (lf 5839151127) (lf 5839151127)) (node (lf 8389615731) (lf 1654858) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429642887) (lf 109962102112296) (lf 14429642887) (lf 14429642887)) (node (lf 67623924949035) (lf 981868289704280088) (lf 67623924949035) (lf 67623924949035)) (node (lf 193522637176864) (lf 1080973869785677896) (lf 193522637176864) (lf 193522637176864)) (node (lf 3252619) (lf 108864805060676) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 3326265) (lf 10134560903) (lf 10134560903)) (node (lf 1269911) (lf 963880284506996808) (lf 1269911) (lf 1269911)) (node (lf 127007486189767) (lf 1080959575597105192) (lf 127007486189767) (lf 127007486189767)) (node (lf 876587) (lf 101164465455116) (lf 876587) (lf 876587))) (node (node (lf 80999653353768227677749252) (lf 3342697) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351112876580225036) (lf 1080943082922672144) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 112713566560397) (lf 1135006070465789996) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315699) (lf 97867943788586) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 837759151089598488) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319124) (lf 1080947480969183256) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 991305) (lf 918833288083767348) (lf 991305) (lf 991305)) (node (lf 2072701) (lf 7231952430489609371686) (lf 2072701) (lf 2072701))) (node (node (lf 101715094446217) (lf 102265520603180) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126003273486450842) (lf 85769960357916) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1892547) (lf 1080977168320561230) (lf 1892547) (lf 1892547)) (lf 3244301))) (node (node (node (lf 22541666230281) (lf 3162439) (lf 22541666230281) (lf 22541666230281)) (node (lf 319523) (lf 1080981571400237142) (lf 319523) (lf 319523)) (node (lf 4899528713) (lf 1135007169977434152) (lf 4899528713) (lf 4899528713)) (node (lf 8389435437) (lf 9002839847275296391180) (lf 8389435437) (lf 8389435437))) (node (node (lf 918820095354028164) (lf 3277175) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1974447) (lf 8855337954478412857360) (lf 1974447) (lf 1974447)) (node (lf 130855776895118) (lf 963882476215304236) (lf 130855776895118) (lf 130855776895118)) (node (lf 16980549875) (lf 115460666966066) (lf 16980549875) (lf 16980549875))) (node (node (lf 86321931657363) (lf 1135014318682636312) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669479) (lf 9297969744653746339864) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139035) (lf 1135006070466347060) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609606975676) (lf 9002956961756329164850) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698127515) (lf 138549404860460) (lf 14698127515) (lf 14698127515)) (node (lf 12685107381) (lf 7527055294175667142684) (lf 12685107381) (lf 12685107381)) (node (lf 16443580645) (lf 8559919828922833928200) (lf 16443580645) (lf 16443580645)) (lf 3440925)))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 1335431) (lf 1335431)) (node (lf 121506572230805) (lf 1080971125033140276) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 900805695434719260) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 6272640657369000624136) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803498022609028) (lf 3342675) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1035927981061849222) (lf 8855121781696298680336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 1135020364117164072) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 103364025614356) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 8929061900174174208146) (lf 7600761203478323494936) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14832672917) (lf 810743598491795502) (lf 14832672917) (lf 14832672917)) (node (lf 1112522164304265398) (lf 108864805060676) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3691192343) (lf 107212853674012) (lf 3691192343) (lf 3691192343)) (node (lf 66524279119897) (lf 8855355973274968883224) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718491165) (lf 8855355999663247949896) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056893) (lf 8117459208518689669180) (lf 1056893) (lf 1056893)))) (node (node (node (lf 10000343173) (lf 3227955) (lf 10000343173) (lf 10000343173)) (node (lf 8117414157133615939724) (lf 1135007172595253302) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 112713432342661) (lf 95660598984744) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807751488355205487591464) (lf 107761266884616) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624369291) (lf 3539297) (lf 13624369291) (lf 13624369291)) (node (lf 129205167055019) (lf 963849490866176016) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058123378647646346) (lf 1080959575597105196) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679251) (lf 93469628776486) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 878287699444989976) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 1080947480969150488) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 837768494790950964) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255135803) (lf 1720402) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677910037) (lf 131952334995496) (lf 1677910037) (lf 1677910037)) (node (lf 103916399648939) (lf 1134990677303558168) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 8043708269816829296716) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 120959433146436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 3473723) (lf 13355835527) (lf 13355835527)) (node (lf 2214830105) (lf 109962102505544) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 900818886352863272) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943819) (lf 111060070252556) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017453136398098436) (lf 3285391) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1360147563759878158) (lf 6862999522521609830416) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 990904631520952460) (lf 1080963973643681836) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867123) (lf 108863060230186) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161436819) (lf 918823944382414872) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796967) (lf 7600842268271616311320) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248285069336) (lf 8855364995867386429492) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 8389566525) (lf 6936777505910978658346) (lf 8389566525) (lf 8389566525))) (node (node (lf 828750302635278484) (lf 113260637044780) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33539064504365) (lf 819740897712635932) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925283) (lf 9298239994716249522262) (lf 1925283) (lf 1925283)) (lf 3408145))) (node (node (node (lf 79791760533807327459983364) (lf 3342663) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400995) (lf 1080983770423492698) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 1135009369000722472) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788193594113032236) (lf 7453367388276404027404) (lf 13429788193594113032236) (lf 13429788193594113032236))) (node (node (lf 1140973575) (lf 3539321) (lf 1140973575) (lf 1140973575)) (node (lf 32439284441139) (lf 8043699229632225706000) (lf 32439284441139) (lf 32439284441139)) (node (lf 12470512451469747699730) (lf 1135019264605519916) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549813) (lf 103366441533496) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537312403) (lf 107212853051420) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418967) (lf 819738703118647320) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407790235) (lf 9298059833138968330294) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609204125884) (lf 107764488110136) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14698111115) (lf 819750800632234030) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021045) (lf 7600869292068403839004) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892455) (lf 7231790284410349322248) (lf 1892455) (lf 1892455)) (lf 3359007))))))
set_option maxRecDepth 524288 in
private def p37902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8b409a80ee90f31d7c379481b84e6077a3ddc7bb11e21bca3d7c2b910361ebc435843890ef1c740dc83869083074c0e6825c907f17d401d8438901b1b5c3a9831e901705140b947c78e3a06e42a447b3808a112a3bfc7470b091d6e05a80ee813f09fc703409d813e004404e44a38856128a343c61506ea018414f46838d0e16ec34146018aca07540cb456580e609740e781968a87195426486848947199c06084bc876f1d441ea4007800e0014420428b816a0b8c1644151832e008c039813901dd01ce0a8814f04b901c62a1871e80df128c405400985160404039807100de040c08f80fb00660edc75285650eb6109c017800900061dfc26184d71e6e195424f88830f66203443c86010f8e3b34797827d00ca21dc10d822701ca20fa43bc4d70876305c5fa88578d4e13da3bfc02f0a4603e40798233046202d405b877d1e823d147718f150efe3cda424c6a709f51ede1688ee48acb00cc752875b005e215c213802f0012000c26184d709b63cdc7a18f410caa127c44188850f661edc40688990aca3b3413e88770436089c072825d1ff201840a78ffb109121de5e58bc3179e120c17584f88acb0024003800500020a342e085190aca3cfa42bc0f901e608cc11880b5016e3cdc7a08f151dc6061c26482d1169d1dfe3af82d1099233fa3bec77d0f161dfa42ac281068e3f92424cffd037521063608308907f09740a7802c90430b44410483d916221f2415c2e305f516562ca881a8f971e2435889150e4b245c470462592022202305c7af10ed180600380010c0e0a32251c90111990a2e3ad80331d4a0aec30084c3076e1d6c26b8f370caa000c0048103093e22143db88c511021ebc46c84db1e8200cc14585eb040a01cc038811f0496091c018802f0eba1a1433e860b05a208443f987cb122a189425147218cae195477046bd9202206a312c7210e4a17ac00480070d5a18943c486bd0b8d1d6e01a8f228c03047c10283b7005e03e2251c5eb119a128c31e875b0eb2180430187889043001c0018657056d20760d7825c8f871f0c42b44a3919a23bc25147c98f76226a3e3c0090002181422847c58c7a1efe3d988ce894718f42e086ea85170a2c03980710206047c07d83b7040a00d401784a301f203bc24b801b004a3c8c7a18ecd0c2a0a7417584f70876320a397c7bb10810a2e102811f005e0a2c1db860b81de02d4771428b851608140808103023e0edc0178009000e000c25180f90cba130c15b849f0c130d844114595920223622b2c5610a01134e3ce86b0860b240c40642bb8a463d12145c10100e2001c000828b060a181c146880d0f66207446186570202092c123803100660024003800305760f9410887f30f9621641dd873d0bd6171a182c205020201c4081811f005e0024003800300020c14146880d0f66220c1db80f901de130c05b8f370cba127a182c2050202040c08f8031005e002400380030b7e0c141f282bb10461efc44384d31cc10c1630485bf0b720a2c10281010206047c1258247006200cc0178009000e000c10887f30fea1f2c3e2885911c60c141dbc0311cc10d863df8886860b03e407784c3016e3cdc24f8881110e1ebc3df88d910460aec1dd87810e761ac433e428b860a0404038806f000e0004145828d101620343d787b310aa16541da85650e4d0a2e080807100de092c1238031006618243058361076a0edc10887f30f9624543c487270e5e0a2a393cf150cf310347824595907a2074003800500060c2c2e182ba8acb0d7c1d143a7905623a43fc43a59d423c041a48f0e8517001c000835f074a0a2c405890110a90d862e085bf000e0014001830b057620fc19dc8f5103d0c160808071000e000c000865706c20a2c40687b3103a0aec1db8305000204040388007051620343d988c3110600c41028103023e00bc00480030676171c33c849f0946398219dc001020201c4003828b10161ebc477885500620fac019824b048e08443fb87c710921fcc3e5891500de16e4304860b0f1216542b283a7067515962b286ea8b2b1cbc393833a89a703e4261849f094703bc05b8f3686c300c41f580330496091c10887f90f92195c44587f70f8e21243fa87c511c622d43f987cb122a22a40808071000e000c000836106be0c0c17f833b057617c440d881d1042208c3d787b30f761efc46c88ef101a2414443828d0c0e182425184d30aca19f435887a10dd515963ad87590f11134e2f880350062134c33d85950e82401a251c5f10206092c12380090006127c251867b099215942b487810b6d15962b290078f121c9c37550058b6e400e097900191723ffe47487e29ffb06cc0db802c9ff706d40d8802c9ff306ac0d4802c9fef1d1c7fac1f70b093fce032829e9fe3129427b4fef8f4a040413485b7116622e43e587c911521f8c2b584cb02553fb605c82e505993fae19f815306393fa606781249fcf09f417682c49fcb054c367831c9fc7094c12b823e9fc32e842a98dc89fb307cc0fb84be9fab07d40f98fd49faf095412c823e9fa73f4c7ec8fd69fbf3c1478a83251de93f667ec8f1c9fbb1cc40e48ba09fa73f4c19983251df93f6e0fa83d69fb30ca47764fd79fa63bfa7eac153005a178418f4fd39e1a0cb47754fd180ba018412e4433883e10ca7e7cfcf1fa200c47264fd19bf23f3e01980371bd1) (ReplayFast.packedGroup 6 0x9fc857508f81d6423a849c3af2125413630f904ca24709a4832481f822e207a824c42b2091412e215904aa0ab1b6482a50258856409241fc41f107d2036140880c9fe710ac7f9500d88424032807c427201d1ece21387b29fef16ac7fb42c584fe0b12164c27f05910b1e13f82c68897109c22544c18856130225dc42b097512e621584b89fd70a047f5429f84fa0a7a14dc27d05350a8613e82a0859709fc1654fe781723f9a7f6c27f1fd90c661408318863b0a0418e450f885a143a14cc27d053111a6214846886430a04190431b85020c6a18fc281063d0b3613f82cc88d710a423544678852119a231c42908c511962148464897b10ac25e44bf885612fa7f8c69b1fe13f662158fd8a1cf10a4873508984fe4222121c28104851a1e13e8686a2431b043b251138f8e140c27e8d6f03d615a445489172225447e360890d12161d9288ec03f214e065a88dc5f70e05446651085531ad244547dc90a32152187483691178a06151288ac7c710ee141c282831ea1ab301c761805916ea288466a840b222a0bd486a8298a22b2bb404a80cf007a395a86ac08f21a941860a1830920c205ca86aca23144244342a98d690a0e06e401681fd21a9444e45985b691f722dc3f8c8fb0fe144363e3910ca2233ee414f8615092143ee290851f21f63b52887c18703b90a7630f829ca1f743ec76348019002093a886c5531ad1442e01d8436a21305cc883d06f086d44160a290baa20717dc32491018baa1c0a41dc83b120223bc378481591f6205287fc0771c1543f60d790b503b9213647d884ca1f700d487cc6f121ef10dc87ac87311e543ce0a190baa1e30b9405c82c8a1df411440950ed8fda23ca875c05d21c640aa874c05900ca1242873c0650c3e11aa872c2810e921d0c19050e3822e044c0164437883e10da870c5d7004240aa86fc1ad070d43763a385ab0ef1436e0d790b6a1b307a410a50d783fe4356085825ca1a7098c45f82150ffb21a43fe50d184e2076a867c74907a94336067902f0425432e15f83d4a193185432650c78d321a5c2f34dfd835a0e0a6fac8b711f323ec47c4de79bfa37d4106820f1bcd37d670182091be938de30a86489bfb37f46f7820b1c6d431602c90c3807e0252860c2e3058d42fe5938b8907ca2d6285ec78d0f221dd285dc41f007605c48378436a17310b4213852aa16f1c6422d854aa16b3ee485190b38e32152a858c9c512e601dc49c50af8856199c2f350ad80861d6a412c867104942ae00c8021012942a685090a2a14f007404a50a58f1e1dea851c059053d428630e86190f2d0c2613d8308a13f1d241eb50138f4e404a84ec7a90835426e04187d391aa22c43e9509984e2078a84bc389035a06d404d509584fa185414d509384e6101420d482f82021a443d290270d621c96392882ea1230404170508f84da10042d9908aa11b1d241ec508b83ea08fa844c66701820b2a843c79b0dce1d92842c6a50d42179a841c5330abd3a3e13c80a705712bd657a8c15019e33aa3d7c2d30f5d3a165938aa1019e2d6273fce7f1d1e13147424e8f899239fe74784cd1cfd42063ce8764a0ff06bc2a4507d807210e283dc25104ae077283cc6cd0a4d10e62f984388f5f133c2f98657083e09e405380390f5d21ce4588872a0ef094412b81e28fdb22c43f650758d6a1acc3cb5073850206ac0ab829f0baa0c72838c3a10de141be43a87ef90ce1fba836c5d30baa1d52835c5cb0b9a1d527dcc61f1f7141a63c9879105260e2c12d82f2903f1e4c14a82f2901f1ea43bd47e38b1e2cf2386c2690f4a1a4408083b3116622e448b88e90ffe20bc48a87e311ce419c170812b025a1ac41588607009e029c01886570bd60ae4411881f116223d43de88c5101e003c2e3828f03461c34127878903ce1cd41ec50678d22040416f50658f4a16da831c6c1028605c41849061a0b61faa82fc1c502e1417605782b6a0b7240441d505984e2415e088813c9f873c041518ec683cb17c42f98fc283c3078412981e4a0ab057c28750538f9e21b2828c0350869413e214805f023611aa14ec27d00ca0bac14e504d86de3ee2825c0b7097541260fb81f30975411e7fe802d03e20972822c917105d410e2db8213208322d481fc90d0fe940f6139903b835e078a80ec709203940e63d2868f09de1ac481bc725111940d63a287430bcd40ce2c88cf881f3197c35440f581ea004c07c502b84fa0a727f9c0b709793ee613e8ff29d173a2c8158fb89d1713142678e8aa06317dc324502f849604aa65ec7470b561dea569cad305ea32f2816c1eb0ad540ae26584c51d0140a634886b0a04f1a4414282e090af046c42b5025816e12fa811c74b0a121612810ce3f099e37ca80fc4cd09a23a027dfce91099e3efa45dc8bd11754076142869105c209341b5501b808601cc0165019835a09cc1d681e2a02f1cfc0f783baa02b1d44809c6970f2d40463a98796a01f011c22542438db2057c18e4241848209441214c178b8e305c342500d8c1a014c22947cf92061f3a805c7490f2d40263d38774a00f1d7426886849fcb182c4354431883e10c260bc8d9120223025fac6550d012f3e01e813701e52f0e20f8438920b195c169868091c71d7c34148dd84d6077a467c0ef1137086c113825c913310d4445c685110f21bc441c8f511b9220635582fa90fb)) (q (ReplayFast.packedGroup 6 0x301c8a1859b1aae162c634913d15da2dd403b8d4b0876139c26e80b701de00f470a514398d20db46038b75227a2bb47a0914b228545367ff812ca29701dc13183dd01a204bc3ef903f07f6085c0f48d3ea27b2dd42ac913ca29319443198f42a28f17dc326514583d2085a8a1c5ad1aad44f66a5913d180e44dc2cd8d5706da10ec26e8cd507f60bd469f90891a3e45061598ee2a26f44f4603836d226e33541fd82f51a7e347c159914101c60b14772514189c64224772513f816e03da89ecc0706da162c2d691379aae335406a826307ba0fec17c8d3f1ae607a43d29129842e41042db436d944628846bb836d226e44a42c585990b1e355c6b781f70ab22dd41358187047603b40728ff9081a077a894d13706da35dc63483dd07f2335469f873b0f3e44a4576807b04d216dc45988b910b23ffc096812f05a6092c1de513ba22a026289bcd77180e167489b51398d1e1ac289bcc0706da35dc634879f04c643ac576807b0b6e335445c80cf1ffe04ba896c8bb11d5448644687dca23f1a5417050fb8c2a428a866c12d208723b4358501d842e35a609789019ffe1fe239bc7c910e11c2e39c856886db10341b6826f1a9635dc5118a21225a1034821836d9aee103460390cd1a9640745ba86790e6e1e7c2ce8cd504e6098c35c8c6907ba44a457680cf06da01a4045900321f635cc0b182f703be347c0d681a9020234cc14c831d12020a14760911f0fbd0db639b879f0b3a3354067827304c60f7481e81e303c240646b4819902c634cc38590fb04320a8c3fb87fb109a2444890836ca16b096c0f1501da16a301c0de901ca1ab237c45a50b5881a10446a581bd180e35dc2ce90d5216944d68919133a00204b2898c825100d44be46288b2a23307dc6b750cd881a352c6bb8a23144243341379119225b44b42cc858f0b16355c6b7818703ee07840ef823b012203947fc512d9aee33548948aed1aee1e7c66a826f144628840c381e103be01a404882571ff240146ab85af01ca08ea802c26901a6401288cc40d219a410e8218d4aa22b015402b825ca21b1ef4402504396ea0fe46bb911518d24464821910ca2530be43398d72a22b0fe46348a21216a162c2cc8d57087644a457680771c160e542a98d33222a35a2894c0eb09cd44467f88d60a19b103488882731aee352c603859d18d2098c86680690116024c57690fb02c6077c0cc81ad1a66335406790031ae60bdc68f829902020a140928ed11ca21f7407a87c103d616846b75003a006448a87dc26307ba335406782190ff240fc7ff88b51202448c0808d7305ee347a866cd77180e09cc2ce81e12032078c0d590cc91db1f9c47650cd9aee43346998c691a3e0a641428ed11c0a148428f90fb1daa17d47e15111881a352c8888411225144ae34d84f8a253301c80e90d4a24f00f407791138036025280ecc6916ea0e5480e8d32a1ab2dd46348d77180e435480e8d33050a347c866c2f7219944462069110a1f317d487c5111980e35dc2ce8b751aee42d663490b5221b34cc1ca8f04a1fb0a1476150b598d242d48758aed00ee38642a981c71ad237e428a87c6a1d70be4866cd73218319cc66a50b59e12382c0e28e9d0a2a4432854c26b221d41f6072802ca0e71a6c35b506388aa152a82fc73920594176081812ca0a32dd41d890438aa635a480fc1b90e3a1f1c282838b02be0c7a80ec25f1aee1e7c2ce85531ad21f1c88985030e7235ba431c863117d404e0af86d9063d401e2f8876482a3010c0a84fef84c24332467c043119d226620f88989fd316347f74fd584fa44427dfc27d21f9247e13e90a8923b09ec831491b84c6410a48cc3972039245e13e90ea922b09f485a490d8066417a485c5f1200d241e80f8fbe92070a047ea490184c23fa247bc4cf20f923d63a2901291d309f486048bd835a41ca21cc41f087122c620f9050915f197482e487d807a21f2145c27f05150ad613c82b4857309e415c42b784f20ada229c42108a50a3e13b828e851b09dc146449f8846127a185c27b061510d620f843490d300ec21944ff884a13fa228c42108a11ffe43487fe90c721a4431485390d2214a41cc8691071206643488188fcf21a43f3424f917a093a3fdc8bd0ff5224e45e889290cf22f445747e5917a1f92007c867001d1f6e43387da8fab219c3ea484590ce21123dec8b10f791f6645887d8913b22c444e48e791d2239a448c8e9112120d64748834829b24340a648df921a242a455c90d1155216e486885a9053243441448c5922e23123e0c9170f8122a648b88a8911b245c4464859922e2162425c91710951c4e46f871291e3237c47848a591be2292442c8f511091f5e47a87d69147240c4514809920220223d6c9010f59225e48088968f13247c3c448cb92321e22464c91d0f11231e48d8788918b24543c44741920e1d02389c8f70e25171e46385c6918723142e348c19186171a404c8c10b8d201e46585c6900b23242e3424f900e093a401c805049d1ffe404824e8fd3200c12747c18ffe093a0a6c7e90299003e3e0800e8f7b1ef400747b98f72003a3dac7b5001d1ec63d8800e8f5b1eb400747f584c616dc45a890d0fea07a410a890b0e761d94459891710b20cbc1dd512589ce12fa24ec4230939128621184a08a03109428050f184fe43c2852c7932149428e13e90a2a15f) (q (ReplayFast.packedGroup 6 0x288c136836d0b66423c11f81f31a95301e0d681de96eb148c3be4a239446355c44082f923b635ca511ca21180e0db466a911907ca34fc3d487490b5a1dea489c2c9058a199c4894a219aee43ac440cc6911022dd41b6826f0f523d046b7836d19aa22045ba8d6118d2039451081f514464462576c45909f1288e168880f1a3e3b8a510ca2114460db4440826f16ea42745768d6101da03948608c6919aa08f488c82d11dc60b94467511986da3c52860cff91ff60ec268fc74505952bb65ba87a9110209bc6348d61018a3354576836d1a3e47348608d6f9aae16348e08d6ea183358468f8c6916ea220466a836d01ca203c3a287490592450469f50518f4e1dea6b0c88106da09bc634823f03e6422c6a5836d18d22dd4440826f20a242726a5cd3f19aa347c699c2c5228131a6576888116ea33542c585b31aae034c8e68d1f05ee19d46b94b7596ea0314440826f1aee3354576836d14462884134879f18d235cc17b8d1f02024734095858b0b32163c3ee8fff1aae35bc44688b901da03940fb8ff1047a35840bf869509de4724016844d1a9644548bc4c6999aa19cc6bb4b759aee22041378cd515da0db4134879f223216dc45988b9208a3ffc8608d730f560bdc20d8d1f18d204048e6812d00ee2dd41d68d33050a0b4c16d4881a3de35dc44080f506da467c3c985ad101d22065768c0704c2335406788811ae60bdc68f810102561f74822836d1cf2479c8cfd1ef1aee22046b987a719aa2bb460380cf233e46b28f3c68905a20b7a440d1f1110203d48f78d770f522bb4603826123ce467c7a051f1a3de35dc66a8c0706da2bb40678e7907ca34fc3a487a923e23a443bc8591041a35bc72782010a361dfa8f8caed180e220463491ef1aee33541b680cf1cf20f9469f87490f5209842c59123200622e403b807b1ffe2dd46a5812b04e603ec081841b1ac20eb435384f90f2e115422b87770d921c7a8f7ccd515da301c0678261218235cc17b8d1f020247b60958fff117246928f5c8ab116947a613280770259479e0628aed0b1613648918857117235847ff91e5820604aa8f1c5ad09cd478624b8856a3bf09b4046802d03e205dc11c504781ce411a397c19d03360c2439787b8a33707a48cd51dd83e207cc01651db8cea33528cdc3e92335476627784750d61475e0fb823ea3ab09741bd82f2a3a73ffc40151d19156223a8e7c63300f643328e6c26906da040409587dd1ffe411445c85b70f061e7c16f8d7705620acc69f908d83ea42328e5c26b030e077a8e4c10304d20db42db858b0ab22dd41358187048208f406281f5025634fc3ee82b3208a46d28e3c26b030e41ec11c51c583e205fc11e505186da288c5108241211608fc0f881f3030e06441d8802d052241427f4c1ef0e7e3fa28e1c78d0f221dea8e0c1f71fee437686e851b047946fe3a4877aa37b1c543cb51bb893246e634a84eca36f1b4c3cb51b58d2a0b7a402c26f21150d861b08804a36700e406e51b18ea20f628d7c5030b0a1e442a4511986da162c2c79119047d46b6130836d05ee347c6348cd5020204ac3ee8fff208a22e48d285b71aee1e0c16f909105620acc1428d3f1a661d2484683d504a242741b98796a35709848d2869387d21a4a8d4c1010255469e3ca82f2a34b16748d1c79f0b6d468645c88e71ffe22cc82281010d2240a484882a70259467e1b6858b0b221dec3a38d6ea33b07a48cdc73b077946660c181770059465e15983bca32b10ec24a4ff19fe2129408c81150b06142c0165193830e07828c8c0ed032208ea8c7c7bf11b546360678101056604ac833918ba08a1f728c4c73f093215aa8c3cffb071146162ce914ea3071d4c2c4514f84c6033c891914f230322e41258fff0255401e28185888d271cec0f4859d0f3e098c45988b510b240fc46f83bd0776085410b8765200e029c32b86c10286034434088d90d7a416c40482b706121c3c34988c4a2871a3c8a1517f808603c2489c2010b0d1ff63fe8912a2fb07bc39f83bca2f7085c480812aa2f310ec2465177887614928bac1ef0ad545ce2d78828a2e310ec270516f84aa096c0ee516d835a0e228b5c61522cd45a625284dca2cf01648155165858a422407284e2a05f40bc10b51638c2a40aa8b0c9010249457e0fb8586a2bb1a3c276436d88260db28adc61f08d1456612c813ca2af07ac2cb87390ad545562528586a0b3024c82c514f84c6453a8a9c26b030e08ea8a4c4a510ad44f6252913784021d4c2c3511188aa13e43ca854a874f098c2db436d86da101c1d348298876139a1d3c36d18d2288c5108c0704c644f41d3858b0b3616446ab8d6f0e8e454489b8aed22921dd437b91531a9601ec414812d01f6040c888482987ba1f7c41483fb05ee335469f8d1f019e0acc16b5153a18e10ec26e86b70956190c2f3514984c645246b084a510ae0bea8a4caed07ba040c66a80cf07f609cc206812b1a7e1f7c7ff81e9207e200c108819902c6077a89bc2f906da0e9c2c58c070b36355c2c88d6f0e8e454489e8c691ae644dc8a48d4aa2a31bec3ba5137812610ec24684950c2640c43ba43a7980e098c1b683dd226e2bb41fd83a719aa34fc6b980cf03d2453e8919041042d0e9e1ee83fb05ee335469f8d1f019e07a41598217074e0b5a8a5c8bb106d44f65ba85592279450e08184eca27b) (ReplayFast.packedGroup 6 0x4c560a9831ea6271b3c0a98347063d429e00a90a6a6070d3c1a6841a90171afc981880a9bab156c6ea47b98f921ee23ddc7bb10e14c465fe85911aa5242e169890aa5934b2443a530f8a421dda986c0c10cce1302985c6cf063d4c2600d80eea60f13bc3c185b6a60b05c4981d0ed0de54c06201823c96472c8c2c8859d177146d608491b4a5ff1bfc3ba52fd84c644b689685b6a5f741bc0b648a3914621b297cc23301e94bde3d29123225b44b435848cb8e7e232c8fe52f591e2234a82ac42d20a94bce02d8464a5e31d4c10083d8800f17d447788f320b621cc0038436a56717cc959515b80ca456a6d6c3ff213d2c8e6d68b22a0171e9c80552ef9ade18ea8acc25122b12c1e2ad8b06a5db0ecc16552eb8c2a4b42974c2e320554b9e704832f1bf14b963098466a5c7176c16552e1913a210a96fc7950d6d4b763a38580a5b70b2496cc5d320554b5e33384bea5ab0efc18f52cd8152195496652d3866e21e410488f30fda202a747c65705a63a3a968c36f053d4b3e3a48776a42b181c90a4305860a1ec2966c4cb093d4b2e1b7831ca5931fbc0b852c7899e10d2962c0bf01820f62921c71d24854b0e231846b00b61252144c3e90de50a1e13b828705124432960d29111914afe0e28082908b003418548078616211440352bd907a219295dc015004603ca95cc6570d014ade00d80f2a51700f494552b5802a008c07852b39786221c34047378e6e13fa958c015004603da43cc6bf10f14abe39586f09217195c48547d380460c82040c0810fa618ea956c6050c754aae2ed82cca553414c21b52a7806a10dc8298080a51b0b1c94682c48fd321343f452a58e560db2951c5db0e054a8602881c301054a7e05380d8a53b199c06082cc82bb3f840ae8b9aa537197424f529986460c6a7f0c5310aa23f8294bd0ed12194a5627f92938f9221ea583cb070aa62a82948c109049d4a3e30f806505414a362e9801b05414a2e04b9289803603c2943c05b08d14a16057865d09414a0e0af86d906414a06244927f8082112a838c6c1028649fc184884320b61fb4477907102e149fe1ca839702e243b4378527d8d9e0c6a93dc0a701b949e623e8436a4ef11b421b52758e520db2939c0b5058949c63098468a4df1b1c0a584fea4db071c0b8526b8d821bc2934c18d03bd499e02c82989a6b2fec6a683e91a6946de36b91b686cf1c2417f839306cd49962fd87b2a4c71bdc37d9084a39b188c8e68490a37304248dc5261835e0772122c8bb10ce16dc122856aa1ab163c39c879f04c646941f790d4a4bf02ec05884e0a4bb03ac136823ea4b7414c219525984021d4c2c25257821604340165255811a021c016525383d21cec1dd52518e360e2a927c79f0b1e16da8f2c26923c91c4621d852c834f1c440d3836aa33b0fc4159919c90bb213442e48cb90b6232a926cb430ce62cfa607cc3d072e303a925c55b0aa63782924cffb005a0c3c1c3501b816a09fc80d519f84c6467a5d8c399033e1c241b54b8f97622e3a686d2491a1a16445f852498b1e16745f55247a11209fc2c480bd03f60b2c2ee802ca27318c489c5245a48a491c2a88db30b1e36ea923cc190b3a36ba922c5570a9e376c2c78de0976315645d85243837215326d6c58f16512e3e9218dad0ab62e3a921c5510aa62e525d8c5570a9e2ec2920c1f104713ef673f84cb099e3ef20aec55b1fc105660ae815904b948fe33a86711a2530de2cc859b0b1a30da91ed23d0b32167458e523d9746166c594523b832608e291cd0df035a0d0c0ef41db875e076a91bc1f507fa08e291ac1f504b92bb608c869b15d948ce0fa83d8a46316bc076844709cd443e135907d221d48be2d7919123fe00b266ac2c90d3e3352916c6a7023613e2915c32323f23f4a846c401211948a642c83bca2eb1cfc8ba522783ea427a489d1ef0402244c1ec522584b243c41ec51558e7e45528cfc1e90e7e16441de919f042d194621d85ad22d1193e32785c90ca140be13087e50ff640ba910c0d12441488e081922184c247b290fd001025548760d38711049e21441b4521b82f6062c01651d3a3a604aa90cc03d01dd485e28185489ad335a41085209a41207ec18c5215809e0a3a909c50b0a4d482612192090635484633282caa41f09241de520da33e0852905c59d0b3230aa904c6d70b09481e01f8096a40b06c41c15203912222e2900c3830e2e0c7a8ffc1f102fe08ea8fec2ff202d47ee17f83baa3f3054c18c51f78372152a8fac1af0a95435686a876490a7214c3c451f1a3e2140c3c88584a3e710b42158582a2ab0acc8339155077941f62d78257035606a48a9919120f947c628185830a9212b47fe51ef895a07fc2c351d98d1e1f743f2888d11d647628f3c01d032d22563ff8894a3b707ec12e51cd80d204b28e4d121025947062c3825909ed46b63fe8216a33f1fec430515590b620c2899c04301dd1fd62ce87f4a23301dc89950eb835e418a1b0c4ef09da18141b084a0a183140c3e3508f83da0eea6bbc7db10e935ce3de88229adf1efc4364d6184823f5c11f813d007e02248ee4d57807e44540164d4b83ae00fc69fd1150129335633384f698d31d1c8aa4a238876137a510d09511033ee4249436d91020be46b98cd514460db40758c6886db220417c8d7305ea3354510836d18d319d46ab436d9102)))) (q (q (ReplayFast.packedGroup 6 0x1ce42cb81eb28f5522e2cc858f1aa5522633082c6a90f19cc33a8d58a90b166c48d545b8b4a516aa41d2c30915069e14281a6a903183c325544d8756513265dc101197551fe2ea85db0d5151f6666849919a151ee10a87fd8ffa421aa3cc1e9252151de216842924862792a3ac387070a06d4815538187aa4e041eb54738b5a1dd2a38c5050a9151be12b877ea65b09ec996546d887614ba284c509094a1602a35c043032d51a62d78240a8cf09f41408384a8cb198499e54638f261e3c3bb54618c1e1922906d25307d207a4906536f8d464dbaa2fd4550bcd517600c802701ed516e2848ff4a8b31e4c3ca85050df21b6aa2bc5490a8a06dc2335455885a10a42a25453850210b436c85e6a8a325144a485e6a89f27c44fa85e6a89b0c4486f544b80c60e2aa24c73f03de15a2a23c5570a9e341aa22c62f0c6a3142a21c6d90a5551060e28e96a87f3ff42a5543d8a0a41faa1dc5050a8950e628287c6a86f06bc90b5435999218d4620543381720b22a18c0d526c150be8c4942da3a246eaa15c73903d61d943fe8214a85316bc27354278b661deaa12c5ab22bd508e1df82c6a84303445f1541f8046007408e541d861a21daa0dc1b90715506682093fea82f075c24a50d3a1a616daa0ac7a3195d502675494091e9d504e7a28ea5065e3bd2a08c5531949503e1fb940d86420d5aa05c05b09e950261978efaa80f0fec202831e9f8f3f1c7a154058dce3eca7e3cfc71e4536b61868daca80703542cd93fea803095c1c547cf833e4dca3d8c7cf0f614ffe131914587ca45129fece151e4611fc7a153fb80e606ea9fcc3cb04b94fde22093f58e0217f29f9c15b04b94fc60a284fea7df06e41c453ed88021dea093d001024d3db617f8f6ca7d7156c9dd53cb82b64f2a9f4c3bf06ad08662ce91a5208208623fac79f0fe94f9e82980650d4e38fa9f2cbbb0aa637729f1c35f1ddd4f86030829ea5ab0d1496a53b981664ee29efd01307154f7659a816917954f6e1fc9218a7b3141c0164da38ce619d46d153d78b4e1dd29eacf2308fa38526e3cdd10aa2371a9e9c20107b5414e032902a810b414c04253b580c24ed29e8c6730cea32629e7c55b153d4c8e303932300df01bc31d52e7a5ce38729e6c20103ee102a9e5c3c1063d4f262ad8db6a78f16842818524a78b004c00d809aa613004498453c39e8a0ca477a53c18aa22d4a9dfc39f18814ef674b832f1d814eee5ac85531a0d4ee611080eea73b010c9ce53b7910e10e241ec811107a40329dac375053d4ece2378f2ea7634ec4707846f1c214ec623b847d1e3d4e460099390a75f0f1416553ad87320e8462153ab8aae2d329d4ccd70ce2332a9d3c15306394e966218c5307322caa9d1c23701e94e860398196a73f16b42d880f4a73b08c40cb802301dd4e6e0ac850e9e7706341ad4f279656154c62640df81b63c9c2648f2081b713142668f3a8007037c00180daa733121c02d92e4a72f13647f942ef85de1aa29cacf23099e39829c9c0b501e54e4600d8096a71f055c18e538d98a2325433d8cb0a717016c2335389a1121382977d2ef08694e1e0b9800d01b94e16815938380360b229c0c0bd05914dfe5538acb07d22b6a996c425265941c619a9070913317cc44c52af8bda4aba43cc33710f14b4e2f892d2a4730eac91c49138ea6244a83ec25320f91fd61f187f4923b0cbc48e536d84d24db29b0c59126c14df609b921883b709cc0ed51bb821246ea8c4c1ef231146462d79190a2a316b48a8518587e2461215bc2d3056d48561539214a4a70fa492951a584c64692634c5a718d1432e3a890ca91ef107c47b48af84f222ba849c7a921253d6e30286071eb54c962f79324a27f011426b913e856f029c32b82b6a6f717d493c4d6184da35829bcc4a9022a13d28fbc71d23ed4dde30786110f2d4ba630a92e8a50317e494053758bf21eca7e0c5a51f814dce3848368a6e316dc90184ee9f83140c7fa446580c611927dbc25704a608ea720c65f098138fe30b84669c7b017c12e447984da043412e44739c7a38fc23984791f8138fe7208e3e9c7b3edc7208e3c9f6f11cc7db4fc788e23cba239c47f08e63f1a720ce4708e239027f0c33f067a08f24b3d1b7063d25964b289670bcd3e967f0855b17353e5e2a98a789f233e4426684c51f493e467cb84c91f214dbe34f85e6a6db040490f9122a6d7040c34784eea6d302d4165536784e2435c8ed9254a6cb09bc20d53638d1e4bda9b0c1eb26b94d7e1318214a6bb098c10b535b8d820c226d4c5911b514d662c78ba2a6af14cc39bc6c702961cda9aac53324dd4d4e1a0831ca6a30eb40ef534f8d9a143a9a6c6cf0e054d2e11890aca69300f402c933aa68f02d417182c4a68b008c00a80eea68710ec07952a180664a82976c231226549b60a2926c8617416c13d88090616194c9765341807a04dc04c533f8a1e14aa968c36f063a0074968533d816a0b2299dc13701292dbe2a8855b16dd4ce602d848aa66f02dc260533590e610c2999c605182d4cc6305900ca00709a4801532f832603d26f1c58d1bc54cb60a586c7100d35be6b78434a657008c0cb532982a6065a993c14b06150a261f08288a64b11fc45853238c0e013c153828ca643075c04a531f9aee10d298ec4e10b694c6e2c88c1ea63316446154895912a13b298bc0590135) (q (ReplayFast.packedGroup 6 0x56be01f809aa30708048c155ad8e961d3c2f355ab8d3613daad4c11109f1569e30887150bcd56961719052913b227447955a38b8218daad0c0b7179d567e02d84850135238e16a88e2ab3b02dc079559b846644caaccc2d905f5565e05b802c826b02cca508841026a52eaacac0b1016e13daac9c155005907b635e80ad057207b43d643098d8e0c22ac8c0872131563e32a84a08cff1d7c2f8867e82eb04240ba513184f244c247fd489253a13da40cc2ab103223fa96bc0c125ad56260329588ab1b10243be558b802e0094079542181a65082ac4c61f08cd561e67a8cc90dce33ca908c3c7242156162e985cb0c99560e8db831aab031b5436887968a9b1c543cb86d50a9955fe30a829eaafb1b2c3648796aaf709841f880cf042d14263a5850889ff1b040a5935b25c213faabcc74907b555de0bf819121c5447e084911eaaeb1a541429090a0c71154831825b09f155ce1808368aae3100c9b2502788aa48b2392c6310f4204048148725204d1e1e3c386b0831f063c0768240aadf186c3cb556da6ee191aab5d07b047555a60c1817721c609740f99198aacf18bc633556584fa0bcaab1d08905e5469e8d3838aa69f14bc9a78526aac31a44a6cc7a129b153d615994f482eb1a548dc817505c1557e215842709b955760c3823caab71b3c19055598132015402d84f8aaaf18c41ce8f0b1dce1034aaac2d11e35017e231846900be13daaa9c05b0131554633184b8aa9f100c1d79364aa9b16c43be554b8f261e2c35b55498c86191481a53df837247dc3e3905327bd551e2d895458dfe1df2a7ad1b5237205d6449883682df09c40ef400582ea00140b752fd8f4a4bf2a70c4292a8952660d79268a4f300cc93c48798be221e2969c03725a50bbe33082eea8e31d24a70545b8e2a51c23e7c3990f9d50ee38a943aa6f700d49bd544d8e2e5132a1ec74b28b550963a39424a7df1c54a1e52278e3a4fba829c61f20a547ce2009226900f09ec40351f1a3e647c28efc08723bd1cbe0cf872e9fe347cc7f853e78dfe0d6a30cc61927cd4faea4c94f4a78336c42c88c1ca7774eec9f593c0aa8b185c2f34e719ce2133c7bf55438cfa55064438430a6330a947684dcda6323732a9fc015003a026a7cbd53f1f2e25c2a9fc55b0aa22592a9ec5e728a2278e2a989e2aa77396c1698edcaa23544416a953985a2394aa88d5111cb15246a4887c6aa6f02f41e5815b040538fe02d8e3eaa6b074412e55338c1e1aa2a98c45523ed540e02c9502aa5f095c2c2552d8af6080a998d33110d554ae72d82091d4154a672882cf1d7d549e01d8ea4a1ef17d401d90f70de95496a7694eeaa472caca90c55b18a5547e13881dc9bcf379c107950aaa3b08247545509aa123862a8dc619053544c632e9131115d5466a8c8b410aa22ceaa8cc55b28210bbe30c82eeaa2f3b641698e56aa2b39841698ee29bd737dc1528deaaa2706340f0551185a60b5476d550f9bd20b4c703529b8c6a18cc5dd40af815e4a6aa86c275080a4272886c0532219542e73382a71ca154267a582a71da13cf62fa8f4e9d973cf41538ecaaa0f05146b955059da6386c70282a51c153b4ea8282a905463b4aa82cec3054e3c2aa81c619205554062628f36a9ff00d487c4e2b8d7e1b0471554fd8286051471554fb801642eaa7ccf291d8e0a9c70754f79c1a3c6c1538ec4a25b1e9489654f59916154464254998aae5262a79cf0529e338541518ecca9cf539c70a54cfa99e3682a77cc8b0ab62cd2a76c5570ab22d02a75c6350c663742a74cee7054e3afaa73cf43054e3b3207cc4f101f153967fc81e2810b22c401a8084a9c700ec87c54738dfe51caa70c3ff07b1537e67e855b169d537642f88352369536e15991b4a9b318bc35854578f2a185ca2b8f64a6bf07ac2c8935ea9af152c5c742dd85660b72427c36b109e0b72a6acb590ab233caa69c0e301d23feaa68c25304b604f26e2c59b1b89533e2ad8b8ca757156c9d554cd8852109c24854cb8852109c24654c982be14aa8cdc73903d6165c2b44863a34a218c8cd54c7a42e16d2a2fd43d28bd53162cc85b68777095c12d80c31ff109269b98249077544a62d187749f7b09a48944e7f9cfe13447de512981a2166c894428f80a60a3aa61c193048153060c99468909f20d442754bfa87e2e3aa5ec03d01e151ee1f7947a9f173e243948f8a824f049c2db5495861a52541eb54bb807a025a60bc655182d4cfe2d0933e960f06f458354b982aa1492a5bd0132626149aa5ac45900cd4a260089288a9670f8c60846db8a321b6a993c6c1264d4fce0ab93f2a9634c2c809852aa95f297c2ac89709bc7482c6e9920b1bc50d960cf8364a7cb4f942ad8551175d52b630b846aa9571b3c18e54a9822213d2619c59b0b1a30ca6a3cd4d0b1e351a7ccc5b50a22162271cce3908f612047184e399f3211f471c54a5a3ee2e3a7b2c61708c53ac67bd8eb1065e3d92a1fd455287d514e367945294af52942ab855114ad529e2a78c30a94b29ec2a78a608433098c10c54a38cbe12f2a50c0b301620972a4fc04501dd527602f8466a937198416454998a9e3292a4bc0bd04b93776a4b8ddd0a9e36daa4bc5570aa236aaa4ac257070d516618a9458a927004400d80f6a8a7514c29553d9885a4f62a48c1b928a60e2aa47c5a10b01523600d8466a8f7) (ReplayFast.packedGroup 6 0x36b6216842b230629aa60bc0cf1cb129ae10289b9884e10ac98e46278bca240c2c582f70c4e0814013801901de59d44dc89e993c227b44ecc9ab26c618c44fa49b984c259d406789b914de47947ff88b9297e16da4dcc0cf2cea27a44ec89b893d3033c01085d713d20eb4af2829f2a16400a4f4c0cf2cea42ac4c9807712c627668f290012245264e0678de88c4f081417b8027003203bc3d489030b1659d4313841b04a209cc85582611242033c4c983eb07ca2764891900311723ffc8f2896300ee26e24ecc96f1382287c52480771b5a37b41ca8a389327033c8a78def12de01dc4e049218bc2173c2ee85d713c227b4a2889ab0d87040c88c91228c4f0814013801901de1d5c2c585dd084e10ac1ee83fb0596189c2d38e8b2c162772313c62713da29fc53780cf23ca24049b04627883a1e948a79123124227844f489d9135622cc081868f26c607ac39f88c5231218ac313915d23d61b0c60b492584a2106a2f2c5e5120724e42a889372cfa156c49245e5932629ac2038027003217940c396968bcb009c00c955f14d642ac17b95e52d1e101c1378021004e177400c8fd704823f8c11f94c32116240c1d882cb234e0ddc2f254bf8f461e9454145e58bca009c00c8429299a52fab4bd55f04815a56a84876329ed59fe2f085cf084e10b4293967f0a4929ae013801905ee29acaafd55f01e529ae213842b09ca39fc53589dd0ce6299ab49d0ab29955a460fa8320ad1f09bc203909c9327009c00c80ef13255a36541855114ed5a2e0679222ad13154c49f56879e9a3be41948f08ad0b10ac21692dc9327109c21584e51cfe264c4ee91d1819e3982349d1a50fea1a4a8aed15d23a240b2b41c027003203cab40c0d12c1959fe0c98702acfb10a4216967b835e151ab3cc63126c559de0689002aceb1a9c214842b023613eab39c25704a608f2b38c7b71e3159be34d84f2a31747948c591b49093046c4244fe187b20f4c3c58fe12ae159b6985901302b61dfa0bec1f102fa08f2980c26f26014fa69f4835aacd709ac91a5669987a0e845944225802a004c1128202accf599c755832d1d35599e19583371df95996597855918bd598e2ab855b16d159861d68dfcacbf0eb49134c7998f209246464f2184c616448694e5f9cbe00e4790565d817e1302b2dc5790a5938fe34d8e3ea3e316848f8549188b61c74a48565986f64fe2b2bc8572bc14a8e2e592a2acab506cb29c15f0f8d3e162628f84aca3404c0fe884104ba02541369328ac9f169c3bf44b5822a12d2b26c5f30bd63ca2b25ccaf073e319ab24c55b16ad591e135956903bd59160899643817e0972b20cbd70ab62c42b1fc5070a5558f659b855b192d58ee0d98548ac731c741d852cf8f524b3ab1bc2c9058a58d633283d6ac6708c4a3556318ada16d2b17cea92c5b0cac77d54398852116ca1c85e6ac5710a422d93ef0bcd58a601d8434ac4f156c59f56258222042c25e56238bde181c97756218be610c2422c3b5108a0ae225ac4b509ed587e34d94acac3b07ac8f5561b84c616442db56198b66139a983c103260d585e0d693e0a20f441c0025615ac2a585c55a807d151d585e03d8079165558566238acd00ee2d32a0dc71d2835584e22a95a8906720cc73b55e1abc2439aa10d421159958463318573097d55460608667059120062b99550829b0534400560f84b60954048818b03b91fa60cf87e90f9d58360f483e9042d582e0779514a84f1ea42039426a3d7098c2c8906523d615a247fc2c5022a23fa83cd0790e05582628e823aac0f147411e56058baa17343265603a36e0c828c4c4990e7e07bc8c4856b115a091c44884ecac0307a41dc55ff83f6142c2c155fd898e10caafdc2e920550f061e08320abf309b411e55938222444422a94d1091a135ca5452d9807e564a097c2e325b20a2a094c129048e04baafbc19f0ffd57d62c684990ad5472608191c926d515ae2db91eb0ad557ce08190389ec31d24407436b850a0daa42ec29b0532174c9c1483385a63d82124c3e304910dae1f3873b056620cc125824d077a21741b5558d8b665632a4bc2c5241f02e4a4b483387ce0acc39d82db106620c4426885b241e0daaaf8c3a9244d57be3c9878f2bdb4ddc818518d84c24632af5d5eb06da0e8463055eb87360e7c64b496192c2257c016430982960c22af4c7952a060e229fdd3fb04b93cf62f78f3ca47f48fc687867b1bc9579e2e985cb0c9157962eb85cf0c91578e2ec85d10c91559613f9564abc31f1c7dc55dfa3ee414c913535b861e0e0a93bc5f90c26120c3264305a3ba08e2146c30505192476303863a9087050c48e935b037a210c04e887324ed577632b8684abb710c487a92aeabb309e405387aca21b09dc88655d78d7e1402aeac03b1d35211e26b804501e10ce62068eec84930e4c17f873b0dce09244238338aba71eac35b42499096216412455d1a0a6046cac455cf8202474aae6c40d0eed1a963528796ab970d1443b55c984e60772ae3c5a723dd56de0ff95b6ab2f00f4acb55c584d607728d6d1ad0ec9570e28a907eab83145c26e55bf84021d4c1eb55bd8bee1ada831c78f0f1a418aaddc78f09e556e622a90eb0f2a13caadbc1fb005956d6281943b222e151c3c8871904ae3ff42f384b70b11523e255948eab671a6ca4055b18a8e151412d879509f1))) (q (ReplayFast.packedGroup 6 0x10b4a2a85472cfa1c143c687910f2a066412b825304b6162427d883312620da442889bb12e62a0453889dd133e097c0f589eda52227a60658a0a93bb10a421685470856515412b87910b122a04b3e89730e0a0664498836910a222ec4ecc2670b62493c54449bb8f5e10a421692432cfa51543c6854704a620cc12d842b0f2a13ec12b87910b1217840158021004e00642ad896912c6276449f85af247626ec4b049d9acfa156c214842d0a8e096c21594550f2a13ec4b182570f2216244b48705033224c41b4885104c607ac948894d819625324ddc31d09323bca4c2c49920bd24c6214842d2cfa490c4aa855b147920ce1c6841a8f5f109c216893106461ebcb3e89d910661dcc29548338bc2173c4f647af92620c8c2f085cf13d224c429089850f5e10342f0832300560c74419872d1dd520ce2f0832300560c747b589fd072628ca3d7c323003208d401581970a4217841d689dd063e501c3d783bf28ee29f43738833073a26ea4eec3ad019643846fe49859262261453d87af8bc20c8c015831f077e0ecc4ee842708521ebc78f49dd885a14cc79f498593ba26124fec429085a3ddc2998f72930b27f472a8997084e10ac4f280d5130927f649883230bc2173c11a89f58b6227b638190b893d342e43b9870293b300ac00c89d893831e7ca15498589c22992498c9ed13d208d42c58931130a06341a4834302c627044cf855b127d270677583f7080a27043968efc938325cc5448a4d04be48324c2c02b0032065cb3e8a1892630f742f0802b003210ac21689dd06864ca44c2831f2306286c2a781eb02c6284ca658093126209844e082150fe627d43e08537085210b479849f58a761f024eec42913ba14cc77849eda17227a62f085cf0ee614844f487028f5f39743d78ede93d30d2c1a284271dde27744f495d51d3611bc2158eeb1caa3bcc936906f2bf927a62148ef093bb10b477b49d9846a065a41dc1372432233c46e43098bea1b0441d830893a707d41e949c18206270450a967513f92726406858093830404084893112fe2852386d1a10e1926ae32a84c50d01268e213842b09c1266e29587730a4d26562fa92a6931b17cc1698681110e22c2147c60d051d26263c8877692ff10a421594a892f740b43c0961a9243130cb41490382021b0e134812a8c570404313c2690bcb487c2db4301885210acb3740cb85ea178401585e50c4e1b0c1ae8921063a0bdc4bd80cb06010c0e318836c8603287c01385dd0032274c33983031455032e06585e106ba00ac18e89ab0032009c2ee8301060747cc2d982cb01e65452180c9c10ce62722065c9d900420d742eb829f0bc200ac18e89030b1659d420e8427085210ac2d78e8b13ba298c53381030d1e09a43d2937125ee39847ad8ef51e6e3b3431580cb01520c0c1808655221925ee17b89030b1659d42138429132a266c081868f12f609a43d2912325ee473c45c898d1ffe4732490c2f706ba2624481858b2cea25fc49089951346266c3ce8a3912f52486481967513d209940de858b14de19cc49049e9950e27b433d85af14cd25fe4c4897f13d225bc4bb85e10b9e17742eb867328a127a6201826f0bc200ac1d7818513b20d44b4882389313424c17b8989127e240c1329675131226544cd897b00ee267c4d9c7a113e926268498027084e0064214842b0b6603cc85595e51d16123c2398a528d87189c2f289030b16009c2138019085626244f489b30f52101453f967507520bdc361841a936710a421689b324860ea417b8a2f14ee15545414a2facea28bc536855514e128be5178a39137615544e24a398206099403b812d14633ffc45c85b6945f1e643ce957113451b0e132826f132a25ec361899a93670994b3a8a31148228f43cd89b300ee27d417b8a3893eb040c3478631219927a62f286271312240c2c5967513ea27a451882f7147a28e434789b30c624bda4fac989145e424c49f49e98c4e27d41d485e51206162cb3a80270bba100cab882f70f1a1e2ca4a82cb13b254544f449d9804e00642d780f2931326244ec4a7386ee0a7a4f0c3ed0dce3c724ecc9030b1659d417b8dad14e627644f04dad885210b451c92432d1929ce3398a6f94e62a24b3c89c893f30ba412e49f585ee25fe4cd89a30ce625fa4c4c9f5004e17744fc8a2f127e26244c28273075a0bdc84e897b133657941fd82cb2aae25fa517c02b0042009c2138019085616ccb4780f31d1625841d68a2e93f325cc51e899f075a5a3a4fac903037a09944fa89f914dd29fe4c485b301e63a2c5174a6f9206162cb3a899f21620bdc2d994bf14d2401449049f993ea06f4214842d13f2490c2d88555132d27e64c483b12d1d27d648185e10b9e27e44fa870314de0e7c0de90ab14fe26cc1d890fe94ff10a4216924314fe01dc2aa89ba94ff1b9c70e4a6f885210b452092430aaa29f24faca8913f206f448190ab13ea01dc53749f593ea29be4d582f70ce627024fac39b13ea29461f68e0b081a38324fcca2b13a60bdc3398a1e8c4f179431389f89493156c53849f994920814013801901de27e4213842b05ee27b433884e113b9292617b8903019e0814013801901de09842c59675085610b45288a6f150e040c09587df207e55ecb0681eb1492460c53f4a519206033c130858b2cea36b43398a7314a2040c0f483e522f5) (q (ReplayFast.packedGroup 6 0x2dc8bf48918076224244ac03b028a224697d8436911f010404c485181e245fc01e9260906716d49a747b99c5638b43638e4a8f63183488647af806a2262375ce791f52082c75b45e1850209fc3a983da824f098c2cd80d1024d177683190728baf17d421b45cf87f24d922ddc273075a16ea2e2c2730b771ea41fd841a8a6f1e443bc45018f62020a27dc26f03ea3f82263c89724dd10b62d884010859127634892fc885b1e9c8df442b87f2274a214c40d2a21109e1cd83a106d90c060779510840f1eacaa740cb8f5655c2015c3e921b1009e3c5841a80431a5496040198056109c00c8429085a008401394550a8e59f43c682530a4a149c0659303032d032e2168021084e149c0c9967f004e10a421692430bc200ac18e91f3019604161c6968e819710a421680270a8e0084a2a967d0f2a10ac12d84fb06021e442c081990e0a490c0658973147a2a041b68a4d04ce07bc17f836913da2142065c429085a009c2a3802128aa59f43ca842b04b613ec18087910b02066438292430ab61e8c4aa896912a2256439f82ff26e6213429b88c6804f081c0828027004217842e785dd084e175c2168551133e14942938163031a0db438196851502032c1f5944e81974d7c3fb884d04e6032c50585e10056271487081a7147a06b41d68383280e42720d3c38f034d10761c790fc848b164413189c0840f04144cb802704c610b401084270a4e063450c81630a4a17842e78a7b0e061e8cb428a7503d6164486983eb13c904160138021084e10b40c38526804f10742f085cf0bba175c4b2855b14f500861038a57004204144ee8027003203cc01380190b5e03ba010c245040e12740158021004e00642a9896f0a020914103849d0aa625bcb49897f06021a3c2c584270852130c263848b0c464bf2280c9610cea2522122c207093a091420ec5510aa625ca180ca4912c5091620e89dd040e127408280c5048a154453485ad0b5e2a244cf8301244629c2122c207048a127220ec9dd12420412122c5511271081e1038427085212341228105004e2f3a122c245040a59f420e4245885204140138427040e4df42464207840e59f4122895c893b16ec24e85008b7729f42dd811f115619cc4f245bb893a0414013801901dd127608282330196280c062858b0bc2173c2ee85d714f6127452b855b12ca553c1d787ab03c229dc049936d126d140608285ad28b912762f085cf046627d2227c26b0472053612b81de8293228c21941078c621f2a082c105020e268c082855114d1041e2138429085a041c0a484cb1d0614cc73e4149884e10a4215842d089d041e26784c5085210ac2168e890a663a32082c14d2cfa04140a4802b0042009c00c841d020e258220ec41d0ab616bc49f441d8b5e267a0a4c42928aa10ac216854704ae1e442c48205029226e2122c55b14c10526b3e802b0042009c00c81490b5a25820a4c5ad020f156c534410582920534122842928aa1e54215842d0a8e096c27d82570f2216240cc967d0b161074213850104be156c5408a710932397c08288ad11221272082c1eb04f640b42b38785029649bc44a889f020a041c007450184f61074213842b12e625a44b187a304c607ac24c961b1cbe22cc45487c10ace0414083814b0f7249ba122c42928aa1e54215842d0a8e096c27d82570f221624382967d0b16140449f897312d2258c3d185b1093225dc39c8245119214de34a894c8a03156c2804535880648ea280c42928aa1e54215842d0a8e096c27d82570f2216244cf8a8114e2276424c88b3111a12768dc89e8840f1564b3e855712e505362f085cf0bba175c24e83dd029a29ec52b855b12ca081c4cb82352172100c381420794fa1e6c215842d14d6460c2d08a4514ca07a47de820689d706341d78350829b16b40a68a64893b032c01385dd13ca0b24a8841498bc2173c2ee85d70f5e20cc0a4849d132e16c453d855b09d62592263c02b0042009c00c96890b5e154c4b0449d8f5e052424e84c70aa2154c2f085cf12e613ae0c3826b047242e412b8703075e077a263c1490b6212762a8899e829305242a88833029a268c532420793ba24da0a6c42708563a2a0a4c8330b1610ac2168537029229d413191830b46291453e873b24a61e7c1f4920d10b2058c48490b90dba1d920a4c5370f5e0524216814d0a66398a0a6c4291cb905260a4814d040d113e7dd85331f69081e215842d040e14cc79c4207885210ac796414d8412153c214814d0a66081c2908ea2840f14cc21384291e3e02a42148039098e10cc43588710c4a23c425085bb0b863cd487c83ef0dd50536214842d1e620824103854f04c614ec213842d1e4a02a420e8039098e10cc4358625094212742e2844f09d605343d641498a9e10a4216888f015226ec01c84c7086621ac4388625112e23c425085bb0b86196432d8fa704c6162c29985350a0205140a482151d6a1fcc29088c51f421e7c37549bb884e10a42168f950a663e3a29bc53703d620cc3d789ba93bb024ca6549bb84c610a421580cb14f6154c4b98a0b14e225fc1398939020226ecadd841a93770e341d6921d147924c6068936c8a6f268c29b48ab94ee0be449b45379066162c29b488f885210ac2168f9b0a663e8a29bca6904c607ac4f48a7b093246ec34a8109111e225445585370acd20ce3d784290856) (ReplayFast.packedGroup 6 0x1e44a0049b1850209f413f89b1148e10ac4cc83f11d8926c603a827d04fe0acc1f38f50935b0e141c189978f1a25d6129841a927709bc8eb492780ea0b6417d8075003e09f400b87ab124e24ec4d389bb037a02544ba89d5050a38124bac019037a178c14085d10bbe09f42ec941b2a7924ee4938281003e009413f8017127625d47068095132627744e089c493270a0413e966092eb0a0400f827d002e271c4ec89b5135a25d404a9661136125d603a8281003e09fc00b82b3135a3d7c04a82ff12e626ba49dc9270f5601d400f80171276258c4b9809512ea25244c58993050a265c4e34993947e0f9c516498b84fa38124bac025002e03bc4c98de907ce262a49dc0750502009413e827f002e10ac1ea83d301de1e4412b9529071624ec4e38285147d24ee03a899707e20a144c34927850209fc4ba892b127627941f883e7124d279649580750502009413f801713960acca888935085603ba4efc55b1385277603a89db84fe26024bac975134e271c4cb807504fe276c4c089b493b7269c4ecc281004a09fc00b89c188560c024bac7ab050209fc03b89bb13b227044ba8973144e258c1f5842b134127663d580750502009413f80172a2203bc215936513960acc4ab83ad1389272e13f8eda938b01d413e8a2d050a3b124e0c3f107da0f9c4e0898312e624f24e0c28104fe10ac4b1954f12ad26ee03a85e30ba2177c13e85d913ee51441398973083627c438189cf075a1b9c4ea82851da926e61f389809317262c0678934935b01d413f83e70566388a4c9c9f71276009400b80ef132626824d1c27f2a21267e49a89d712ae01dc4914997850209fc4d383f107ce26d42158978924f24d4215892693030acc76d497f84e642724bbc9411bfa26c24b9c28109d525964b2897313ae0fac4c5497387be0f844be4965939e28441f2898292c7258c4e78a1107ce289a4b1c96307c60fb44eb496393ee0f7c527495d850209f4a0d85e30ba2177c2ec8dfd1f2d1f3e3d2868f2086479203ac7cf00ea257417a892892bb1f3c4b1895d134d258e3e7807505ee258c4b284071e2925964d3811f004a09fc00b960a92c726fc4d38673138d257613f895185a23b8a487c27f059e3b8a3e7c07505ee1f3a3fbc7a70d6d1f3e03a87cf121e1fdc17a85df0fe2009425e827d2b163a2c20694f32502252a3fbc7cf00ea0bd4ac587f6921f01d417a890f2bc6252e7a1827d1e0a0a94766490f929601d448789649297254403a47cf80ea252c3e7895d121e258c4b2d5e312c925be78a8ef5065a3d124b2c01f04fa005ca738095075e0eb44b289698c623d0a4b2c5e3050217442ef85d91476513c1b68a4b07be3db24b1c5e30502007c2e880250bbe09f42ec827f002e3f7ca79809504e637f484e86491e0a258ca27836d2a2a06140774963872e18c44ea8a3f145a0f9c7d5495d92961f3c20680750fe2007c13e801729e601a404c895d1256277c081868f0f4a09a409687dd0fca2234475936b0d62113431189618876122a4aec02504fe005c4ae84072c152576012827f002e54540778231080625743398a2692bb0a044accef51e0a25561938ea48f9f01d44a58281003e009413e827f002e27ac4a8840d29e602546fe8a372a2a03bc2158403143a1f3c523495193d6007c2e8827d0bb2005c4878a471e2a0f7c1f38a1d150a424c04a864929cd252e17a8074925b16cc414492384fe543a487c28104fe0f4c1ea82590f265592462d50b1bd11fde13f951513b51fc608d86a72ac91b962d7819328d901d64a8828104fa01d4b3089fe80eb1b94139807513590616140818508060d4203aca09072e01d450395e30c623c2a03ac0751402009400b87ab05f2106c4e5892d0f9e27ec201898101de033c72b47cf85fe1f3a372c7f100ea280414083af0dca27ea3f8c07514021fc44aa83dd00ea280414088c513f60d4c1a886ff141a0fa43fb48c580ea28041f083e313025a3c50647f18fe227ea3fbc19313011fc61ef89ca8f9f0a041c78eea8dcb0bfc19c4659812a18b603b8e0c87ff578c10ac6311e3502ae140818d06ad028e17c864880eb248c140827d04fe17842158a05130207ac4ac83ff07ee28341e983d50b2e1ce412882570f221e2c1c5841b13fe0e341d78a09129626b43cd870904be067c05186dd0dbe1b941ac81630c5a08543fb87f30fe2213445487c1118a072c3e78bb120be1c2c055865900ea052c143462d92b20a0413f842b13020ffc3168a0c81470a0413f842b130225641fb83d304a20f543c5841b075e252c13e82570f220e2c4ff83ff141a28244d6838d0bc2281449180a30c5b0fc44e540a3833e097c384879b0e72165c0f58765285646b448789111212059c0b2884d11f2219c12788c50f9e2ec4399905f0e16028c32c86c70c5a0a1a4acc28104fe10ac4c085e30ba227ec4ac90cf141a0fbc4ae87031e3925764ae89fa92b327ec1fd8a0d12b225763738a0892b30fec506828104fe10ac4c085e121aa28122f0c2010bc125561d789519412156c4a543ff850209fc1ff90ce929b12948e04183803209c40c1919924ae038409e4949875255c249fc25f0b3a071c90649258f221e341fb892507ad24e6203880e926f2b0c2a88abe800f1b0400386f0924300ec2fa9070918f0f5c1e988ad8cca4cf2455cb730ce62dda451c233113f))))) (q (q (q (ReplayFast.packedGroup 6 0x107475f809f1db2024c4e782f90c951076014807505660fdc5164185842a18b403a8029004a09fc00b83f7030a264c077841d050a24cc51689870566033c729441d804a005c10a862d030a03bc13e827f133d085631680750502009413e827f002e27146fe893512460a1410a842b01de10744978983019e3942491c07504fe283c4918a2d05663b641ce8a3a924701d4499810100520a04012827f002e178421583fb146a03bc4c38a3f1246098406781eb0b2e01a48b0957a926b18b4140827d138a37f403a89351296272c159841d05f2254a20ec07504fa10724a9c029145a28dc1fd89da929709fc3f449358c5a0a0413e89c51bfa01d413f8a0f050a0be449a9505026e267a49aca1d050209f46fe8a0f0ba2176413f864b012641dc10a86732af2289a10ac075050a09f413f8ec31d7e0e3c10a462d8c5a252c4e282f912ba254a316c94b138a01d4014801f004a005c04a892301de18b41fc89cb0566085449a8957149e01dc1cd8a50939709f413f809f1d7d248e13e827f1246272c4eac2a3133f39441698ebe92a701d413e8953050a27647614953805201d413f8a0f146e254c339839b147e3b641fd82b31459027e13f8ed90546027a4a5c02900ea007c00b83f7080a10344a5809505f225744ea494b8052100c20683f7129617442ec80a3133d27564ea8285146e276e3398a3e93ab01d413e827f1d863afc15989d4933f01d4012827d04fe005c077899f1246272c15982a31d7d27661ca838f129d275ea748e0693ab28b41ca8956939f09f413f89ce929727144a549cf9d7e0a9477349cb84fe545a4e2c40d00512706049927e937f04dc273490f921e13824ddc0390865262e73382d31dcd26162e6898a8b27164c4c249b98e8e44a20d1c1a32ae506161d781848783056c1e049b183565642423c0b7108d26be0d8935a8a13168428444b58d3e12d24d1c01905b201d487149a1a67e14ba4cec26321a5262e2ea94528e5f09ec39749818b423fc24b2c1192969243e27385a909811fa609b95148cb300a42f185d106961c0a316c4070051085603a8a110566273a014c07504fe1fa40148981042a1fa432c42158c5a00a43f480752bc6243c15989a7042a27c2487c7e9139518b601487e900ea276c4f5430183de4552014c28104fe00a48678301126a1fa400f8017136a243c04a862d12ad243e140827f0052433c4da87e913262712180c301121e03ac140827f0052433c4b2490f850209fc01490cf05f2291c521867513ad1fa63f4828104fe00a486789d7121e0ed477a490f84fe3b8a3f4c07504fe45043f48301131603ac487498b93160a0413f8029219e19d4521498b850209fc01490cf1316267403a827f2282291a4cec2f90fd1262e3f4894185f227aa487c27f121e54e2495c4c3048208fc7ec8b751cfd214e08884f68fd3214c014884f0f4e0c0403a827d04fe1fa4494892b05660f7c497894912660a1475f47e980520c0442787a710a61fa44d383df135e553c4ef89408fd30c04014884f0f4e32f4b47885300ea09f413f899d050a262c03a8285050209f44f889e703de1fa4aa789cf05fe3b023f4c0750202007c00b80950fd225124cec28104fa26641ef899d2a9e264c507499d87be01d4159801f04fe005c04a899d1292254c03b8e06933b0a0413e83b106da253ca0d8555142d214e140827f0052433c525828104fe00a4867855b12ae00a4140827f219e01d413e899313ae26d4516828505a23afa3f4c2650fd20ed44294965aa22275a429c07504fa09fc14280771c3d0ffe2d691c286030c041ff828104fe00a48678965212625142ad89f087ff0c0432c89eb134e0ffc4f8465984fa3b1400f801710a6275417c89931256269c32c894490a7214c03a49738b2240b2427d59900e90c0618082d100ea0acc0128017134603bc17c828104fe00a48678a47136a0ffc5254301860201d4140827d109e0be44d3892b020225cc41b82db050a26664ea941b132626e24b9c9a705f224ac4b98075020225f413187e5025925ce140827f0052433c2f185d10bbe17644e5807712ca424ca28484f8602213c4d3493d8e8e203a427c301050209fc01490cf00ea0b6417d89eb04ea1a4484e884f12ca272a427c38d005201d484983a9128a27c442789d486030c04140827f0052433c4e589652126255c2ad8a4a86030c0413f83e51db50c06180828104fe00a4867807505f2266434889cb12ca424ca8683a9127a26741c68979130e213e142819f0e12213a180c27f004a005c180496383ee16948a9492784d65572429c285134d00a603a8281005209f413f80171362268449389a713ee0a143ce896308560f544be87350f16214c4dd89cf037a0fbc0b481971d59258e4d8892713ee1e7403a89a1134e0a14140827d13ae1cec4298963139e0bfc7a9485380ea269c142869112e627c44a2870910a62ec24c5c2b31d7d249e4d089b100ea09f433989c7050a3b1403a89a1124e0be44d88673138e0a1413f827d2a5204dc4c595e305a253a24d0c9b1134227044df49a1936226844dfca3f0ce627524d0c28104fa506c4c989a11373278c4a249a180ea09fc4dc8a4f05663b6c4dc8a4f0502258c1f283a906a2064c4d049b98ce626c649382f900ea09fc4df8a8513d626c41428a37138226e452349c1850209f413f83d507a6) (ReplayFast.packedGroup 6 0x5614b02907d0d6a015c02a801b25024ddc04e883b09c613043a3809d04e6106c89d93b90792138c2bf8754a18f3d043b18f14a1770f4416650b98e8e080a461d3770c9922164ff8f5a801b17c432a84230ac21afc46185c7110a1f2400647b1828a108c32a8f451cc23b3405480370d7e17c43d850b18a66051435f9295176142ae2ab8d44a10f122444782f920f942164e5802d0a1e038c4fb84ad018541f6244864ea0e31eac9bb420b9e82082c730506f895a160a831ce5d05a63b7a82fd44719e615446764c1b8b3a163c60d504983fa07e40164ffd8bf21224ad980411ff93f968598fe49327010c0e681d32942264c078821b2229411e05f84bea087155c6645035939604f2816c1ad04b90b7634882dca037008c0ff880d0b1140160bc818913454006138810f04b9287e50f8e9e9ffb56a4aac4ffb93f650fa533c30d07ee299a7fcd0af09c13fde281948e9fe3140c2d092589fcb17e4244864c9fc30efc80949938bc25284021899301e13f7e0d781de9f77268c1794fb785c6554234fc25920923f6434f84f88db3057c36c92ca9f6b015c0448fa780aa233a7d1c13b04b93e862fa910a9f3700fc9d047798e920fec3bc4f9784de07d41fc82389b47368c6788ceb0ce233d26d1cda31b3e3e5633d8db89f1f12f425d86630b093dde12e89ed27413dce38e81b927be595401689cb03fa09727b6c7950c36214c2334f6b9ed607240e28e9c9ed7382c0e38df89ebf09ac7db81de9eb756049cd44098812551a7a9c03f26413d4601e933a9e73086c9d04f3190ae335261bc5ed0de24bd431e4a77986e29da796c6cf25a93c86217848a82eb0a140ba4ef39fca10c276bc2f707ee0b1a75bc23726f935162a88d449d6b1e8c756c1eb1e413a3624686130c913a2629984fe9d0717343244e7d85ee4252731c4db26e9397e2a8836c9bdf17d46f74e59892a2e3a725c05925d538f601c843691331d7c44c4e2d80460b2a715c4771b59388e23a8dac95372a6c2a88aa09c3f00448f34def865e43ca6eac1932265001e39685f506be001a434c1c700764b244344dcf838e42ea6d7c61308d536b62998bb1252649ba6b0c2f722cd355e01f819699332a1c5cb4c2da63636ca613c58f17a5301e01d910682e700ec0b9906f08652ec6299900c974b14cc9984b0599a2163c66b400dab1e0034aeb4abf8aae15446d74aaf9566163c5574a898c5e18cc5eb4a878aa615646d74707907e00ec96441078e0e1e840834a8583264c02541cb050b1e2bfa540c137007a4adc04c4a7f9932163c6494a7d8036026253dc5230ee929e69ac8b9c94ef29d4616858f184d29d62c8859d1b9d29c6a458d5894df004495b4a6d8ae6596a535c58d20c929a6a948ec4940b0d2cae5498183ee26042238a0494cf0ea44929495070e1e2c4ba4a658026006c05e809514c70764a9a4a61807a34fa52fc7ab2b01295e82991f694ab29545d58551174929562a98dd494a716b40ae4a51845a1d6a527c6c10be21d7c32b86f311de1af482d8844949b045408c8986949717d4266875d0f7610e2524c321063a0cf497847158e2a06cc2a34a478bee4d324e3c4d9274526f6100875325e20f5caa88243230526d616f8785232d269e06791ec92ef1d1c9eb492985a63b5a427c09f050209f44bb45e1909e00a41ee807504fe1eac04f8929020210344d38ee3056626d42f083fb0b9e26f44e3897903d6165c13080cf22f529161359153030e0532521c7a50d6129060808a0c947f147424a459f84c2167cb404a3da83611aa498c59b12610a3e28185468343067c0d0828e947740fcabd4a39856653748ce4a37813e269a2c9d42d0b2528d636a81dc9467018c71e43a78f4a0e9a517c0d1205d28b63d492fe945727b411d4a27897e198c3bd4a1f9e3a0cbc77645ab84de1ea420381f71fee16ac86e4a1d823200b250dc3ab180d28662d6877c942f09ac12b823901c2039c36a4a158b4a07dc4934a138a06485c2d1946e9423414c42b9588941f07ac131856a941b09a489a47158a8a47dc38a831c82e3135c7f9904b0e9e02dc022913f01e641242d295f90a323fd2000c001001605c241ec5d90c2a184c033802c8c831d1c3bb418382ee060a31fc0e302790a3e41e828e8b7319042dc863e941700cc95f4a098c2e55ba503c3ed210d28162d781f71302129407684de80330064b234a0380324b62500c0192b2d27fe00c95ac93fb0064ada49fb8032569a4fbc0192b6d0c1600c830493eb0064abb49f18032411a4f6c01923b927ae00c956893d300648c349e7803255224f2c01929c9278e00c94d2877700641dd49df80324dba4eec01926cd276e00c8d6093b3006493149cf803249524e5c01924ad267e00c9248933300648874993803246624c3c0192435260e00c922e92bb006480d4957803242124a9c01920f9252e00c8d56926b00648ef49178032245a499c019218d24be00c9034924700647fd46d580323fe2316c0191ff900b600c802c8bcf00642f3421596de0db20c2c6d50ade143a04fc09f13e200a42068185042a09f41cb8ec2883b107452f855114a910762ab854f14f1085603a8285030b027c140827d1331027e014840d00ea027c1598185042a0be401483f7080a291c3398a4e813f01d404f828504fa09fc75f409f8c5a0a0413e8dfd030a08542e885d904fe)) (q (ReplayFast.packedGroup 6 0x2fc25d568d9fa240aab44c6450bcd5a163af8e4881cf0384073802cad070f0c19e8966ad030a14662567f8b3a344ab3ec21b22b159e6829848eaceb1d24a2e56638e8e1e5a676cced0a9e15645a95661aa961ddab2dd61f0d6d595670682a31d89594e77f8f1b05523832b23ceff1d8a0a9478d53278f224c9a0c4c18902f200b2b05c1f9139d3e7671984771f3933b65a6855319d957f681d905eabcb038c9cc55d78a7a1232aead02d279637f2aa0c5f32a821a02ae5c1b3287600b425785e6a9ab156c595511f9982447c68153aba7565352667ce5f199d56ee085810d130d512e8298613289611a2adbc5d30bb61c7c80a55478d6e41cc7204a6d8f2e5604536954694af295ca0d55b58926018c0ee4c1b983630842c88db4ab5b32342ce8bcaab4f00a411f8241007e27b2772c9f70b050b3e73282cf1dc9567e12b80c312452f4e2c6859b17a55666aca846a8a5b15f42965597ab2a4e620adc3cf02b60c82ac8c3d903f23f941ea52379eb61492823c9f7208d35be0c9830493070d6491b832088f303ac13694d122b204f423c89828c6f17bc6b78636a5ff456482b92fea35b44548d6558fa0764faaac5c4932949278e4f194d09af3006c2354d23990235e46914d9d9b3a15446d0454d8a9a42cc2f3557b807639329e9c0412b3d06ce0d993d2846b16d411a852aaaf30a94763406380c606bc235406f8c0e01bc90a52df8f1a4b7aabbc02d2ae701cc0ac852aaaab174c2354ee787aa080a703ce0705a23832765d5551dcd020615380809c273b2c709534d868a4d32ab7c0bf13ee1302ab6c4751e5d4e669cc89e4aad33cbc23b8e14aacb135c9ba555f88760572aaecee305a23c52aabc045087603daaa7c45d0059552676c82d11dfd3afe75f82d11d89550e2f9875d2a8535e61428d78aa8f198c3aa553d8daa00b403981dea01f403c28f84e2aa73199416353b3a7663c8aa8fd4d12a3d496e01a925b00fd2756a8b89d52a1d54d635292771ff954a62f39243236e51d2715cecd1dea38547978e2b1e7d542e3608f44a9d319943cb54e586da156c5b5534387964d0aa6ec2a91315534e162921b292d533659a8c858aa632129c2c5c90b964e12a65c1b90e3a09741e88796a97f31ac5a1839f196552d6a7b82d51189523e0d7871ea91b15042954185830a14aaa40c6110e3d51de03389eca8df0b1c16285d3291951763d38776a8ab55f48db8358a8a72e8c5c1824916f15146a5092eca89f490c86f53af84b609540ef4b3b817a4eba3d8c7b1167550b61df831b0bb64da2a15d2430715502e0b4836ca80319a42f353d7817a0b2a9e9c5070a8d4e6602181e0a70f17dc3b4956ca6e717dcabe8702a6df55f4ac0852a910b22143cb49838216260a9b3d65310ed4d6e30990b2a6b31e5c92bd01524ad4c9e33489faa5c306040164fb3a64e4b8493745778f224d621e4cfb3292d08961e48577044927c607089f0a5f7199497d53598cd2490a9a1c25d267f055c7f2533b8ea64f4a998c75b016a0fe41625321807a4ee45305303a94203da90dc01b24354bfe519846aa5f70f1c16352f5895213da977c0cf18094bae6bd82491b6d4b665198468a5ab00449dc8fd0a59306bc93094a1130d4b067e88298a57f09b411d47718ed61dc295bd2430f2d4a563c883c3070d4a4e7868eeb065e3a72948d493037549e6850829ea4db1e5c8509243053d498e1bb87968e2b090c38a52578e9a179a8ded1bd0e32179a92ac59d17f9049e12581269d2b1cc474a47718ee21e5a924c5ad09c9119e5048466a4871c6c38b85e6960f0b6403a82bd078a1b5412e4a9b960e2a6a2c3c9f70b0d48ee0229342a45f0b2c90fc5db064148763318796a437008c0dd51ed838e39328f5cf2b0e523ca28f3d06b0f2d477e8db8fea9f670f1412e44ff86be13fa7d5c0b902393de67bc87310e5a3eca7c9c26b04713dee01c918888e33e4c7d584711f392aae06a80d315553de67bd87291ef147762518e8a8617028418551d7816a231c16251cf816603ba8e6c0290f4e279c3bb4a738c3a29ca8e0d59521cd46fe38e81b92942267a505c29f13da248c12e489184b2095411e422f845e088c12e400b838a49e4448887500161f5450551bba0fa3a928d6c1bb04b9469e37c835aa33318148c4c5ef25dd461e78d847f1c1945860ec81d1294145761b7928e8103013c3038080a2ab0cd478e5141a94203ca89ac9ed04b944a60a9802ca23304e4098825ca21f07ac39c91aca21b0154a05510b9cc23b8c01b929ea20f24bc3ba50f393fe20ea46ec6d511b9438eb31836ca1c327dc2c250dda3ea417a86cc9ff0b01434e01b87ed0fb24e1a843c157037541f619a8f449e23311c2a78c4c9dbf18b42a34e5da1560db23dac0bf017621023d8c54f0aa62cd2352d399210e012c02c86a50a3a144428f928109b6135483e85a1003a006c2d782031d4a3cdc79f8423076605143d88f351d9239749698277006e02a478887b5078a0cec7478edea0fb421c2449115027609cc04e4fe5a36e0c72352c4890c9e0be435249518d66520241dc66309811a969cc908700ae122404e883b1fca076483e86b30d6a006c2fc80410c9a561430886a521a610344a850d3ab0a230c16683d12275254678a895120bd1a9602c805500360bcc352913b219b0f44165483b8912421c02085f90c9a) (q (ReplayFast.packedGroup 6 0x5ce4a8c87a928da40c49bb90b70ed225d2a36d7390f525a3ca36963d0cea5ceeb138caea8db16b421d87750efa1494a3681552c66065ca8b80132421501e43b9367063e501c9675739ae72156c9265739995e5cde3398cb2ae6702d4a4dc2e729355ca63398b42a9bb5374a87571f9fa2458ab77c67516d53af628d87c691032204a82495b8a46125230cc559188d01f6a9290e312b601f45c796ef1e0a109c1ce838f0c325c7c5bf87c70a22145417b839d0c9e2eec71c863306660cc475e56ef96d23c124add52500fa2e3c4ad851327c2541432795852c0a446c2fb86b50d661d9c8de407d80fa5cccb9b96ef171e549487186192e3e5414213839d2ca60bdc9f08bbb0662146c3198ea8addf5cdcb99972896d35bbc2138b95073a2da2b9bc07d2e662e3ca9290e32a0a4f8428d8f6b172a5cd61ce8f04a7c31f1c7dc85450a8e18749f0573380fa17dc32686132ad201f42fb864d0c2654948718f05294a0e3c1ce8d7cae6319cc646572fa8ae55a2b96c6132ad15caeaef829920a60a6c0db90b280fb01f478257299c161204785407d8c3201f2b93c0cf26c14efe9df842716b20e745a356efadde322a30ccb8f2a4a438cb8f8427071e0e745bf94a510ee06e43e392272ba2516c7f08619279610448ea57238c26192ab8ecb7d0ce62e0203ed0e300fa5c8cb8e8fd3171e54947868eff1e120cdc3b083eb07be3a740a997272e4a0bdc0cb95df008e090c29257279c16193c17d8f0b2a0a3e2c24082e31b1e36ec8468c1eae4701f48719525084e0e745508b9500f638741998e0c80fb0be4327972321c64eaca92965304ea0fb47058f8b213a36ec03e8bbeae4b1eac9b2572385ea5c7a9e8d3f3063d4e369e8938cae43496412195beae3f2e3ca9290e32bbe5b96213839d2dc95c76b0a8e0aae373c54752832b1de954ae1f083ef1b35434ea958f0e90cb277c27943f3a1a621941f957199ca2082474b456d8a5615b4297402184be0082b8bd08910ad5c56a148f9a8ae7139c270857310755c2eb858468a94711ec7a1422b8d6e41cca51421f807e08ac10f8d3eae27122429557119cc25c3e16a8f14ae1b132c79b550baa163bd2b33cf2b065a3bba50fd667143d5a9622a8d4ea8731154b529438ae1741b4504570985e65c1e35394acae0b4b5c42b456783d6159ab81c4572e03129c2f356bf84ae5afa2b8c52f0ae214aab7fc03d222603cab7ec22d04420972b2bd65720a55bee9f992048aef1e542bb51018b92440262dc36d16ce0db462d8399165d5be618f947f12cd4eb69d6839519c1442601d9108adef0e546c556f584fa0dd47bb56f38f223f0263ccc6d18f2322ab78d5eb166d4afe0fb92be96cf0e845b352bf8b4a4afab77cc5f073e2cd2b76cc4719e618c467856eba43a12e2b74d13720255b1e9f994aaaacf0db4ab38c5f0c623522ab3c6352acd53aeb6394eb192a18bc64b45718ae2143ab73d21d097d5b961c78b7e8723109c1c88c74a77f314c9df8b2aacc71ea4b31521d8cbe4872909c5a124255b8ea8195a8adc3277cad4562dac5a3c6ab6fd3d31ff94a1e4ab95e890a74bcc94386a310a55b760aa8d56a993054ca644f739ee60a04a0d4b67872e2d9ab68d6d12aa13aee7d48e9104123aea955c3cb25560c82b6dc5d30b96176c7fc56d98e36459ab6bd113287d5b562e985cb0c95510ea2189a0ada71c6c38e9243094e11aab68d22d09455a7633292112d3a0b2aabdc0392af55b36b66929cad9f4b5cadf929ca1a7082486956cdab7e4c32b65c96129bd3a0e2ea8e8295132a2461c863517a95b264ef84f8ad8f32046d086311b3d5b16614863118555b0e83690a0ac9359246874609915e18249424cff99fe332c5f287f519c95b06295835902be292428756bf84a608e2005c47d00153ed600d8fb4941f16445074a4f865a293a4c6c4cf131904d60588134860b00a418249eb84d627aa9d4d487275101c630d807094eb166c53a4a178052285a31fc10b0c7d26162ed8984ad471d34b514ff78e9e3fda7fecffd0d494d4e3679352a0df07fc83747798f521de2523c341148d228e26c88a282b71b5c0ad484385f21782197c32f10850a3613b828cabb717d4aed498d8cae263209ac01b026907b613c81eca2731e8489c497b8b2225eab25c4272c955246a4891f6a60f09a4983556b8b364bf2898c42322614f7e38e93dea8cf09acab55323854e4c8a4edc02913b5267ea33899e926b00a449a56bd90ae414a6f1cb230742378a889c0132225497e92f811c99ef33f42a88cf6a3bb130c8ee56bba8764eeab5cd2f120a9500617c85e128015ade1ab96b5a50614aa532c0b914c95ace05c80bd10810eae1d5916cad6314ac29785a50a1d5abe8dd8f04ad5b138426096ab8b42139a1e0c35707820d6a53ec01314f93be61968ef8ad5326e42d1851b0b015a9e2e9801b20553e1e2da85710a5527a6a3389e89eff3dfc2668f86a95f56042a4495ba95e156c2ab895aa8a7514c5d053d9aa3250fc2a4845d27b15a96b488668ad470c541ea4f839efe11bc7c1417982f2077a2a6c54d171d0c4e18983d28f371e6c3738732ad431bec499569facce3c62b4ec3cd06b15a6e2ed86652d3352043cb56978c5a1522a00c933280105662938159269d06160c2852ea37b46f43cb5001ac2e09c47e8900120555a4e34e951aad23) (ReplayFast.packedGroup 6 0x12445c78e7527c2064c28a85031fce490e59187b69f1b157c03e806110ba064c7c6951090bb0b8c42e4fe7a1ca28b2030c55f1c5e0184a824e758ab2156c1ca8d7c8afb1e5c504871e8a9b104c208854d0036080c7e840618abe3c14717807d1fce10141fb8403082201847b583570afa0dec1878e752942490c24a8b8f294a577c86095d1053a080c8ea5243a94209f4022802d212b0194ac54e759e0a38bc2af94dc8afb39d42be406180fa100c7178f050abe3f9c1a1806110ee2e3ca6e8f8d09290186208841308060fdc2028fe71f7253747c6849127ea2e3c9f0850300c20bd496a854d853e41b493c40619f7209f414c951b053601842e9854c9ceb19cc73a455f9c5e3c142af85f71c6e53c252ac7cf14a93dfe75f82a31c0d0f061ab83c1064200540118157223203ba2afce2f1e0a157ca784e75ae3a0e5c5df457d8afa156c1ca8d888afb2eec1cb8b7c870b490c1c2455f80fa38bc782937b1c6e17e430a95e70c9e0a2c73a857d06b60d4c0218153122e493417d855f04de086c7e891d5053d157e03e864f1c6e17e47178f0526f6578c2be835306b6010c0a9924d05f6185448b8e752bce0a2c2af90952266473c1be8a67016e475420c8797143241ac8f88f7e8afb01f43278e370bf239d4201807d1c6e4e0c1ab95e7051617e4741864f080a0fdc20984110abe493484a82fb06fa0c3c17491d50f2e2684835857d27c14e0e118807d068638dc2fc864f249a42549768877016e3dfa9bdce370bf2579c9bd951125d20b8c9c1537b86463f9ca9d950f03923b44396937b177621c447886730b794256abf909505ea4c222afc0f529260bd48b141498292157a774d65505aa37a41518e509da339a41698ee89c3338641518ed080ff00d403f4fc385463f0c7678ed50d7e53fa5cacb930c622e5273ac2eb249a0bea735c07d06ae5324297852b046e39ac4d0848d0a7a104c3cb4e6ba49a03d26f6ce751bda0a9c735552d89e6215ca8d5521aafe53ca946c25905e53f9e17183f70826104497d928d29123f9c3cb838107911de65c78c1f27c20f9428a87791b1d4b869f98320a49b0bd4909d0530919447e2fc952c81ef02d407b50ffa7c22e3a7c6c519227e4f84b2b8f8989262e3a529c2e308f11bd605b84dc8ddf19d452945bd8dea16f43774f7f891a53cc742d6bd21cd38beb9d95192a4a01f47428b411c5e1cb492694070dfe10ec2d686e5278e2c4459e85911e9938be742973b2a32549403e8f7f280e1bfc21d85ad0dca4f1c5888e2f16793dfe9268e85ae765464a92807d0ab63a140e49737280e1bfc21d85ad0dca4f1c5eb8cab0b223862742c55b2e765464a92807d2e6e501c37f843b0b5a1b949e38bd7195638be2c88f089bf71bfc5dbc5ad080a1df25bfc19525c12d9e17b8b4494d72b642ad8a8e80fb01f49df8f04929f0bdc23cd5df212901f623c8f0500fa0bdc4a7839d16ce577c10a494faa325ce4aef839080fb253c23c82f9154201f45d080d31cc203d4b47867b177d01f64a78f0506da2d041c78b7f08f201f426194f305ee414caef955f091925d617b8b5c92e30bdc829494f88f23c1421395192e720e444a2c2f72bbd194617c85e115da1a6c22a84f90366123408a8443005911e6328897116ae2cac5ac8631277e3c2c32893bb12e22d5c5a38b2b128a4efc03e95e712ea53cc71b93e10bee17e42818b5514d62d6c23c894f29bd25d632893bb12e22d5c5958b590c622d1c9df807d151e25d471b93e10bee17e427e850316aa29ac5ad8bb729be163497b87852d1e58745894bb78b5a14bc3be939d2e7929ae5ac86e70b1e43547c68671162616bca6f49758ca225c4a798b2a92e31944b2489710ca24efc03e93bb2a4254149f0850304ce156c535897506d929ae9f085031a160a0c8ca8cfd14d622cc82282f52bbe546cb09911e92eb342c13384fd15b201dc4ba8d132d1e2fbc0b485911bf6145471749758b1e493c50688b3049622a4385497193c619449dd807d277e5484af195e70ab625c44ba847919fa53cc71b93e10bee17e44a7c94f2d5d25d62ad93bf1a2653cc9f085031a16163c7b585151e1125c632893bf21fe2b624a7c5151efd11e623c89708ca319441b68975176e2dcc318807d129e316c10a95df2a6247dc17a8b6d089a57cc549494f8ca20db44ba8bb716e618c47c495e70ca22edc5b9897500fa085474288ab129e25c4b77494f96e6253c23c96ee9d0b22ac909843b0b5a3a1429786fb2a5b38dca795213adde2dca742c8ab0b5a53cc9f085070a361df4b19882b2a2d2ede32889e38ab60db24b8c43b2b2616b4293973d09ba140c07184c088f310ecac985ad2e7a11e426e80e301d2387cab791f1098119464ba86511e0a109c1ce8bba8ca325d4782839d084e0e3c5bf897100fa5d04b47865104ea427417a83fb2bbe19d45d08a532abe18fcb9e89e309ba04c40a8911902b2149c909952c8ca30e7459383eb071e2dfc5508e85229e166c2c88ba1176e10ec860865117561f3c311950521ce1242ba0c9751e0a109c1ce973f8ce62efa0a8c13102a15cf621d91e2ae530fec93e4975ae7625d403e9195280f19d4b1e4b31ae52156cb9b4975ae72546474189750722489c71b973b0bee501c33994be87230e445a0839316610e461cf8390ae730db42ad8b2ea8db145c246497580fa)))) (q (q (ReplayFast.packedGroup 6 0x10664a2864f00c2548c9dd8e83146e01f4246861308ba115432494f31f72578414e8877283a1c7486089d500860d0c28a91bf2a8a10648f349d58bee01f41ad852f0ee241ac735494fa75a2d641cb8b48928b01849d5848d2a4625c4a794925a6ee179a3e9d2ff09191ede11880f488cb17e471b4463a44e118c232861b07111ec606a80d315491d4617a933c8cc71a9c33146518ca22cd23a5c39918dd198e08d82f28ca331b41cc8c8a88f310ec07a42a39bda37ac15482a31cd90a4e1ca8d84848b14ac297853d298d0186122807d05265464a82806109fe0d4e171885d14ce0b1cb5382c480c301841228293171e5464a82849505f248ec00d84932c3e4702149c24500c20a4c23c835327c2194427f952508761464331963c8ca30b8caef885c86a70914a82807d0e96064c23c95250526018417c85dd06a6549422086508e970914a8284792a4a10ecb1e829300c2198e17c8f6b151a034c730465185f217843d582f70d6e24cca2c94888a9b10142a644ffa9ba545a1a9d5112a2e543c0e4840506a50a4e122806108f20a4c9f0851900c2091423c829327c2251427f455f8a2e0d6a27fc07d0a2e0d6c1ab83f725050a4e17c807d2a0a489ca92843b247603d4059819309fe0d6c1ab83fd27460a4a27fc1930a3a4c0223cc07d08f24f84122806105f2178428293f512660914ae9806088f30914a8284952a49119e745815c86a72a345888b432d162ce2122c07d06a60914233951505c64ba442e801b14ce0b12122c2450bee018417c85e10d6a1accabe8353171e190c2f3807d08f213fc2af8b910919157e2f0806521ce414caca811b10ae4874b69837d070203d446796fd06a113fe7dc957f091a006c91d447986a6119ea79951886a7119c1a987b11e09119e030894f06a609142fb806105f2178435a86b32afa190c2f38f050ca201f437f9515056242bc332957105ee45c483a84671d1649dc291851d088627f46f18e1914ee07240e38e0288cf53ccb1e4353848a17dc1a99525219253ca1e0c0b710750d4e03082f7048a018417c86b50ca201f4ab880f508760d4c23c80c50dfe53cc7b58a8d16722c449118b4286a703d429086f522650916782806100fa1f4c12295252b0a58145c782f7267a14c435986b505f2178423c95df2ae24c2407a8f7f082210141fb83c1032a44cc9dc91f12b2a52843aa846720ea46f42a085f9276213fa122c7d300c21ad417c807d048a55c417b90ad27d249ca122c0611e0a1f4c2af85310c86191423686b30d6a0be42f0807d0cc6179c8de9581236e50ec4f3874b27c20d5c1a9848302c6064c27f82448cc7018478287d30abe14c423686b30d6a0be42f0807d0bb61edc4f387510e9e198c5c882f708f2577cab883c101ea058c0c084dd0a2a13fc1908353048b0f7470a81c916822c445a18b3d0e5a091227fc3231efe0d0c27f82a31f861cb476a44ff9c0a387470b84ff1c11157e32186450d661ad417c85e100fa27548db85e7124a02d4b4d830d0abd27561ab8353032630c48bc80f4924b0be403e87b70ea22e446cb848c8f6f1edc33447d39e0a1f4c3d8c06100fa54945c789250f62294c5028ee88f63561435a907526ee1c7476b87b0924b253c4ea47d380c21acc35a82f90bc201f432286430fa6179c8db83532a2a1ad4359864505f2178432185e7236e281483a82f7124a0b1a3e9c7d30cca54523e9c5db00c23c1403e90751baa1c7417b95150cce38bc9f483570fa60b12717c06122e20be4782865120ea1c7432182f70536545415886b500fa55c432285e1032a378cb1e8e8b24ee147c4fe90bd14ee38640e48e449c332a345968b3901a6462a6f1cee9080a0fdc20882c5292e006c2a092470b6a378c70c4dd58bb65464a408dd506ae0df4a794dd585f22a6ca8c81932a2a199c8b8815d1d16034c28f8519217a16046f18e909b2f365c0c993092b3244ca6cbc3572d6e0c3c0c24c3183264bb49849598972310ecab880f48f6f0be405b923b0f6e37541ad47b78bb6172c2e982f90f6e271c2974a0585ee4bea3dbc2f90326065497680f50eb612bca0047b19dd20bdc14d4779a99a15643d8455f85ee0b12149d2830a5101863bc807d00c21c0437f82930abe38bc04f8f052a0a3dac502965306a20c346188d9723ee4f8486080652b4a0a7428b851304821edcab8826f26021e2c8df80ed14f250e49fe858d1721365e03e8b8f092a14742219301212a27b2618d0bf0e62154461893e12182144c5918f4a98632c841f88bb2940b157c3bc807d00c228145c793e5092a19d4aaf47798abe38bc3bc9504932f15144cb85468ef33ee403e80610df21bfc149855f1c5e3dac42e877909222e3c9f081b30a06144c2a6965306a20c8427d92428a9b0fdc201854c8ef3145c9f08f888527018403e8347052621dc2af85231cb10a4e2af8e2f00c254147dc85230a36124487f406180fa01841ad855f1c5e54147178f050abe3f9c73a807d00c20d4c18682fd2ca6064c85f855303920a4c3bc91f72b4a381a3bccc311bc224fc6cb42938abe018471796531cea01f41a9830d1e0a3f9c0c990bf0ab20df4014950d0f521de417d829305d61e5c497844109293f9e39687311e9d39d62af8e2f2a0a018403e8e7506b53e3684e825128e139d67dc8f050abe0184717807d2ca60d4c0a9885d1f1a) (q (ReplayFast.packedGroup 6 0xe47304ef99df23d3284ac7910f2a46f283bd22d1f72198a835cf151e8a0cdc7525059a1f63ee42454ed7844e4502340ced70d013dc614d90a10e923dc27e4c5c90ba6175498a944e9ee30a6c14c92c12142006c00e90b89d730f941f88d909c5b02f486643cd8cca0f3471696028b1327fc2c44eaf8f4e5982702c04f0c0e38124d3c269134d22064408c469d0f3a1c19a83291d5d3a1e75c83271ee13316497877698df4edc3414a0598de28141b68397198937de07680e50da937c6a50913295eb054c4b34aab95562bd23a5cc970e962cda6bccd791bee11ec6f84d7988fa1204743494f929e4e9225ac4b51af13f1605b822a95572aaca104fc3803a04749f944f1879a13c265dd05d197604b23d8c7b1179a033c55e4f8997c60fa46714f85a9d24da27bfc65725653ba605d84be9daf221c21a4eb584b6567a717cc411c5e31aa73ad5eb2de22dac1ce8ba09cdb421c9fc4e199c321382361c6c323ca32ea735c7910c41397e0bf821b146600b262dc26904c62a2a1c8c3912dca316a20cc419189138be1f88bc49c57199c06090f323793866b55930c984f16746134e0b976615445df4e05a13618ea701d2b528d537b637b86fb0bcd0916295853f048937ae19092832c75378e05d811c9bab4d6c2f389fb295d0e461c88c5a9b2f1be4282c5050a55202e3af880a9b0b0be42f093590f2250048db83d49afb18cc6874ca18a0614f4b754c6d98a231543388c48967b33f4624839719b5220655d80cf17951f4e1cb8b7889e319943aa4463a1425a32151c51f09290a76ac4846283074fcc18e406180c2464c4408061207a2cf4030827305460a7409e8061203213c48498273053a40f43e988810306270c657939901c619d464b418380c207840c1888127d62a9424a8c6d0a463e2a14ec29d00c209cc0f181ab1942104c81e901903c20f743e982a31102058c2f082fb09e2424c6be9517154a36144dc8c6d17ae32bc5298caa9afb060c4408d7c9b0b1da44ec927905e513c63e98061207a060c44084f1271935f607a84f1a32a4faa14ec061207a220459e806104fe0a74151827303c222043e98ca1207a078c0cc81ab027a104c13982fb09e235f41fd971689e309cc2788bd7195e2b0c64e8263019e46140818cb323a60fec0f48c7c9afb06340c58b07081513c613f83dd02c606340c58987160e03042058d7d0aa213c26bec7472d513286440806104e6563c650806120ee09cc20d878b07b21e3c84e8d7d005222040f081632b2e4164a888ab51782315462282690b3a00ac82091a49afb3284440806120ee09cc80c903d083642740f1878b07b2563c0c1888100c207840c68aa5245644042918063092132864408061207a2cf40308029053a5c42638ccaf196619c464b429d8546078414e80b504e24e62618c2730f56106a4aec7ab20e51f4e030827303c606ac3d5903d03062204b2d84932b1d1aa60d791f721660a7a2f4cfc50a663f222a6c68f2ad513c66518bd114a6328214ec27f008602d436a88ce83070a7432795e32bce01840f0888104e6406481e81e303561534344860f28c217a42fc895d023e0bd43e986a9030612342788c3098df314c6218393188130c6327846d0c4606f40c68aa5186231b45eb8c972ad632ba636c551072631c2618ce0b1e023e14042495d853a1534a3085f900c209cc0f181ab207a193c17d97070919153614e8061203209cc0f181ab2afe153415182f305f60784039903d0c9e578c09e93992b2a36bc2468e83031a0c74618454d80c209cc0f181ab053a193caf382a303c225742a6860f05ce0bec82c86a898c7104c97d87968a9b018481e8881167a018413981e103c606ac151895d0a9a104cb88454d853a018413981e103c606ac151895d027a0bec80c957f1d0640f4a4080730c9e106c3cb9211078e1534b01848d18631464715429d80c240f414e888127d52e466458c6d0726317a151c25521690a7614e86b30d6a2204030903d05462cf6629855118990a8e030827303c6106c32182f903c20a8ca8a4937a9024872151c5e10356261caca82a300c6123214ec061053a581435a8273203240f417b841b29024bec83a429d8c8a190c17c85e10d661ad403081e11102058c83b8273203240f417b841b2d360a7497d9551267a0f742f383f707f20fec52f858922e216d449b8c5317823ad462749379e0a24dc5528b3d192e0e4c6374b3d81a629dc7324aa59cbe318a529c7a51d5922064408061203240f4a798fb903c2063472e8f05073a0e3cab48d7c8fa742640d782712bca1f4a160c2c105e528161ce838f19c12206502806120322202502c06104e6078c0d590192a411536309846b2e0e215c06082f2854708c423c429dad360b1a03ec6a71092046cab1406180c20a8cb24952327764eac14e807d2a0a5cac9f082f50a0e140c5358f05140a12448fb85170a3215341ad4a05889a11545028631074257cc5a84a0596b2340c03b826523910a8e030829d27564654a6f82f914d6548c9dd807d0f560bdcab8972b01ea0a8c06889d597de156c58949458ac2182220cccfd07422d3a08cc4f90232458a14ec29d00c24eeca91911f05ee5caca79429d80c22514a9193bb0c9e01f424686130c9217dca798fb9053a4f84a0e871d218210644ea851509ce241ca6f49d586b614bc3b8841323cd) (ReplayFast.packedGroup 6 0x54442f081950302587c71584c308da384a167c1950bc20ebc322840d059e27f42da89071f1f5c44a6f42cf832a1eac1d786450d661034321845d16fe12dc7c7890714be140c29e85e714ee41d433282cf29bd12de28a85b513fe12da372c5e1048a191432187ab075e119c2068cc50d660ea4297852b0a0a140c2f385b50dca449c24683590a7a4d646f546e5898614ac1918ff906b2544494183b321663c52122c467075e1eacaa5849509161774b4586b7081a517488991270d2e5ab412244678f56572c23381930dca100c137852f0a561acc2d28a5f1eb65ac495d93ac88cf1eacae583af07520bdc20684150d66596cb0993bb2a2255442708466acb71eac1d4936f29025b02ae5c4950916016cb2d525f899a3c8a6c9c3e507e2364a735c2652b9d12dea3f84b7237936be4eb82d129ed15de3bb8e6b198915b62bb838b04b606d4ad58dae8a1b15b429585e1091a076404580912b96497ca5184a70a1a179a92fd25f1eb5384e79195410cae3b8a262c4c51c25141e01185072d2d1c568fb8714ad830d641e696c0accf599c78756d38f2e520424a50b5a16a39a2a17cccd199632d4668942f198d3e3e293834d0a493b5e07a80431dad160e7c78582ad8716b429756bd83e208f2b5cc10102122b4208ec0b102395adeaf583ed17b15aceac0857cad53311462a8c430492314a5e4c3eb07be2f2222cc011003a1162263c86b0a62131a573cae706d9049e0938fbcad4f459c7e492669f5f482c7d78dd2ad37022c51a4afd8aa22bf2b46c34b2205522e85082a08c431e343104a7194e2522c2c68d70ad17505c8614fb18b32166c5ec4a83ad162a0a7d7d20b0b3630f2573c55115cd3e7e7c590ed06d93d667b78faf1f3e3ec47118f58ad1716642c68b0a9f575acc4c342ed85da3eaab41cdaf0919401612a825b200a077ab3bc2a51e8559861048ea4a7c73c1470a82a91e85115e22b96c8817702ecb644ec7a7c63b1a7fcc5db1ff10036264800ca8bf4844a2f4f8d87f63e32955c0bd2555594e3c596529303210c4c04a4f85a2293a27dc40309f554b638c952c900b0fe440242c182260b02967c3fb259d0bc633082f0acab162c73f5129850244a252dc5e105f2296a4a0c9410bc14f669ec95248e1b1e94386565180365942505c27d141557f6afe93aaa2f709848bd53278f2a4c9a9c3c6612d35437686e93aaa21f1dbc9c34ff98ba63fe22cbc597221d3ce61288f38944f02dc51356538f265a0aaafd55f171d550e26695428d171a2c3468808ac77164465556338d4e587e22c92f4ac3b23c42de4b4786da156c5a3445988b2528a167c2cf1e31584e9848181037637c2af5c3ef07d63152af2c3e1188957864f6823eaba3335c2ce8bdca657004c9954ebba68a51aa727ce4f1d7556ee11e81f103ee143aacfc0d1189154aea95848e930749044c143cd879a1e5aaccd7050cc507260e381c91c0131765e28c4107ca317262dc26718b5565e0678ccaab1f034c55442f185e250caac5c455109151de7eb8fe328ee08faa3ac5d50e2e51d28aac58d17710cceac5833322aa3a7a199c33306623aaaac5ceff1e1a0cdc74e556b81224b56045802ca1db3c147a283331e29430e245849500b6430a63fd2d518fe0f845ec4fe7a1da16f27c5cfe71f153ac62cd96769d1b3a3424a4c358b36163461a4e8786da3a1c7585563a7e60c628aed49123ee457452b537ba6f653daa96c45b0a891a8e22b86a309e54c46a9693109aa315446a8552d8b1a166c6014b2189ee13d4351846896372c8460c8553163554ae7dc94e6911f016444755218046058428584bea9ff096482384f49f973f343948fcaa9e32f5c2a88bd0a9d33ee4a9654dd8b362aa2a66c115298f277c27b54b9a79608eaa59cea5006e3982727ce4f0dd552be52684f6a8875324a2142298452087488a54a3822a13e2a3fc9f70b1151c62ab855917414bd6016811525e93ace78a820f1cc138c675981c51c6151663f78004a87327ec8fa4e5f844e397a36bc3190dae0f62a10c5af1fc550762a88d669c9f08341078e4ea7f352e42974ab18ab62ac251ece1f262a28f2609c26f06090f8ea958c3d07c6304a9dbccb30b3a2f5a992cefb1e360cb47a74d779aee4c929d6c25904aa08e29d2cc1f2487154460c4d9186e20dcc92187969a6b34d46c894b3184136461f783e11b214b561f792d4a70736ec1f78c1ea6f7439c19690cd1d820a9c77d533f9e364ba63948f1c986f181c61b4b218ab2153c59052d587c62f223f1c7e3168528763d1879f0f4a379208ac11514394af602e84f8a56b41ac98a896ea51b5344138813d2b76077293dd6b920253dde9f99602852f00a41208fe31fae064492882971eed18863c786208a6f1e3429b5095a12a1522926cefb1d820a9c70443f5a57a0fd2923c6d72465490e12e83cf27a148aeb61902a9bcf379ca8452118f1a4252814c6312051479e0fb8582a38300a4b5183d312ae4a328dfcfeb063a06a40ee511fa74e4cfc0ee50ff9df23c62879c29b2582056c85050e79c3a3d3c1538ed4a19b38741968e08a17f034409450b99d520cdc7a74f3d9e7a0c6ca3f95829e7b0f64ac8825928fe060a71ecf3d1c7942d63948e66a1673a941f98e60a137528c7914ee78a960a3c3c88ee687e708241f94ee1a4f603740548ee0a13314ac1218a1e9e9b))) (q (ReplayFast.packedGroup 6 0x40b40ee81a9145600a40228a35016a0ebc36b8a1f24c211a466784931f7236bc55246d78dae46fa234c2710052011451a80b501c607740d5916f20f640b493082f9089617242e6961708d2060c50f83d318e231046648cd3198e53dc4eb8633076a3dd2638cdaf18be31747ce4c3585aa399a52fd51110ba52d252bcc53288a311a515c4b12a3d273e24084751c2112c61d784b0938309749f992aa8963103404984b10a22074412283ad138249fc2e689cf0f52297c3bb8a1f0f2241fc72e49cf805204cc4ee85b4938310340148093096214440e88271088a136c17a8133082e09742f18647292e1e1ea88905e89630ebc12285290126074417c9535081a00a41d684b10486287cab3836d1e961df4285c557183512c6138850b21ae273a122c5fb0a46147412281e1138212c40758f5e89630be42fd8523048a078404984b11382147428b878714561be41a885fb03c22704046827103be00a436a80e3035a06a4190841b0f164b142714a2b92fe295a3c3c2f90bf6148c12281e1012612c44e0827103be06b40d7808d1362147428b8a2b0dfe0bd414c878694570be42fd8523048a078404984b1138209c40ef81ad035e095c4d8851d0a2e295c3bf876f0ed249e451e8a2a94af09c40ef81e1035e095c049808d220240043c3c78714574fac49acf0926323d2a3c3c1af083a491483786d489635c8c7fe42458a3a148c12284b1126a12c43c382450a3a148c2fd827124fe021c04680eb28d228ac1a58a568c8f07f4b0544b1875e12c22f1d07f2cf6321c84a44b18f0e17ec38193ef048a147428b852305f217ec88086470e061b2c2f18c35010e02348708e5d248a12c47a54c358bf61c0c2f1827122de31c23c3c51d0a461e1c61a4935a8ce03ac93247878f0e101c0f9907b026e24d2638c13d04e2499402280e3146930d66388c34990f1c649c5805b094e3db2638c2450a3a145c29185fb0e8e1dfc2c0825704b241ec4ee927f0bb212949c5967b083930d628e8c351e8112c66ee93eb20be18c431984b1183d30d628b851d048a28f4619d07f081a470a52fc2710266060a51eca3d14bd30be6438591179528f62ab8551147930662c88ca894bf297c98d8591294d297e6d9854f1bb528f66d48c18848b148c138809303ba06ac0d4907b0a3a17ec51e82452bf2454c1a580e714af178c3814245947a0914291843b0a3a024c83d8faf075e024c17c910122064004a848c70947b148c049907b0a3a1e1c12286ff06da1474291809320f6145c3bf827122de40b4930843b05f2141452b8a3d185612c467e4a579a1e12c461c4a3d947a19d45f74a3d874e22dc45a884d207e28f433a8ce11a0e069c17a8cc0947b314c65583eb2861141661a8dcc848b0ebc2fd85230a3a024c21d8443048a154483d827124c20be438191010bc6408c51a850514ee440c80095091946329c3388c90848b148c21d851d0a2e1bfc122450581c2454a122c09320f61dfc13892610dba0be43c382451b8e15446198d67185e3414258c3eb081a3c62122c09320f61dfc049827124c215441228551012641ec3c387a304e249841c6850508d612c23c3c4072bf114162a88c250cea2fa2258c3a72c363712235c8b7117223e447387870e6509163188c910cea31320b0c25b02c204520cacf5b081a14140ca85e12d160914a6487ab08d60eb43598fe488d71eac322864307620dcc359935915e90916282968b0c8a190c0ca85e10f5610543598245030e073c0eb83ad1be21234235852509ce241c2588a7721fe3542258c50313fe5aca235c505048a075c24681952d160bdc20a8187039e37c41d6817b03161acc3d586450c86178428a84b10b6a1384b0f846b212a1174257898688d711ac00d84c11076176cb6944b1830e073c6f885a12b7e525c258817b0316061c2f085750c0228cc5268de2896354440c38e8b19fd0916282968b032a0bdc35984150f560ec452b82451ea6352c88e821f00aa07dc91b424585ee06541d88a570a0a5a2c28686b3082a1eac32286430bc21234258852527f2297c28795bf048a11ac51e81f7146512c617b81950762295c28284b10b5e08cc742d39502b912c624682f7032a0ec452b85052d161acc3d586450c8617849958e1f2b3611ac12285b51c264eea122d5bf13fe091425892b698274decb54421f843e4472372d5eb178114162f085050f4e3a12286d16b24251416295852f0bc20bdc3d5840d082a517480a83ad0dca58fc282850321b606bc93089330116024435b802d090e2994a5091f518264c9c28685b48dcb1784ae586430d664dbca4085e720ea221490e874f22de1b94243966ea02b0654a2e87ab05ee42cc1d893df0e3a40548ae545d8c8a17f2859c195076210343d5852b2b961acc8598a1f042942ce82a856d20253d6e3d385e11d0b5734715c9e72a95384e8b895512a21354678c8bfd19960fc46ac4b0785ca2c1a372cf5b283e143a2b6d01106e656fa233cd5106d90dae35a921c848b3a142b6885711fd06562f087ab07520ebc23381950326100c137852f0a56141412286430c8a1acc1ac89832506088c9ac8a612bad0b3e384836a848b1eac2f0848b0d6e1a5c9fb94e0832b1aac236840d0dca065407a90ad0986557470941958dca06540c085e1048a191432187ab08ce103466286b30d560b3cb0f91711c56) (q (ReplayFast.packedGroup 6 0x3832074c57f097d02ae05e93f3079648ba049c2eb24c5023605e83cb25c64f42043c16f026e03a42f18187257e29142d785b104e205bc043808d060a3f7c04980ab05f23e5c209970b0c9e3f1c6d145e382de023404380e9030e09c409b8c7082df03a40c390a9142e0782074c16f026e4064074450b875a37f48b6878d0da6575420d40e982de04dc07444b1a19a383218ac3b7096106162f88685110e20fa074c06110a600a40b780ab04e206f417c811f02620c542368495091a3ee4309903101d206340e7818b0aca528498189870986012c4b2845d05ea142caf3933d0bc6061442e925b1c0e333a42eceef1e56293c76e4185acce496c86640e982de04c413880ab062a125417c848d0c2640c4ab98853005249840ee818501d20ebc20b90990eee4ea4122431582de04c442980ab04e20be418a818d039e062c0bd94a10aca193c17a93fd133626c49f78feb10ba2774ab38d2f18be34541428f5c93bb539c46549b19cba417c1f593a4933702ac17c864f27fa0c544298029039e09c40b794a1130e012c0c59303098606f408f85e290bb3ee442e8ee68bc73c3c92d8e0c862b02ac138926103ba06ac489816f10a600a4074907b05f20ebc32782f5062a0a648eb85e31b5e417a489d3fd24e24ec2074c0e301d21b52465cc4707d62f2a429c16f026e1882323c647106716644894647a4aa3562310c40d00c10916a0e836c80ff01fc01a92a882df09140b780290c42096c085810d130e04cc868462194ae05bc014824504e218840d6902d03be191c0c68093011a00a4138841b05ea1e34b5390968c43295c0468245136205bc01480ab04e20be420d82f52a7a1e349338621035e207483f921703be191c05e8515031a232a310c24504e226c452b808d02de00a4a9e802305ea499c20d878b05f2024c3278833031a469c1a88f3b0e02077c1908257258a0f6416188530c42179a419c24504e226c452b808d02de00a4a9e802305ea499c84e809301560be472e8833039a21047d589dd0c8e02fc98e88ca90674264a55971a896712cc75c8c2107ce3042259cf8919e911be831846f2a7505be0b7827114ae04cc12e81a9103a210404382f50126023405582f9154a29a45909551146e1b54259815910661dcc4cd909320aa504c72e4a698c9e29a48ee94eb1e852a961388133103a0bd404980ab09c25544534d51520bd295e12280608bc7178c6404a3d866a4a9224eca3d14ad05be24e816e947b5bb4a228d7c893b091451e416fa2b2096412b827105ea0f2451b86470816456404982f90c9e456412b825913ba09c417a83c914d2024c043824501560be424e877302de261c05f8e8b29d6262c7c58cfc82df095c0b7449d920e53ac4c58cf917ca33ec65c8591093929a68ac825904ae02ac13882f523c60f242058647146f545451b4a3d84ae09c493445e3991219d46234245881a00a453485e301260eb41d781d103ae09c409982f504ba191c12294972e3628f250dd62f1e35232ea88890709ce232c50d4a698bc60ebc04983ad03ae02ac206909900520744138813305ea09743239497147b54445154a1b9996318468b8d31050a29a24dbcbe30aae2fba4c2d6b71c5d178e20685e2919732e467d8be519fa336c6728cf90d221e9438483e111951eee1f094f68aeb15d4b4845e380524a322e8c61325fd12b600d955488d31e343c8930f238510768ad82f30cc63d921fec5f50f750c560ee81ad130a46fa122c25927e64d4a055c0ab030e11a4122813703c1091613884690156464c0498187011a021c1828245148a077c2d781a9035a49fc2e6831507fa503218ac27101260c52055cc87026e321c04980ab083a11a4122818d06b60d5c93f85cd04e2286c0ef81a907ee0c8220ecc87026611a41388c87010e023404980ab24fe17442e685cb048a0c540e6851f0a3221044ee8647208e4c5451e907f1eda59ea18ac41d03bd02ae6438093011a11a41228271062a147c26a81df035206b420e835b01560d5c1dd82f5154910760d796af1cb90c566438093088a0c540e68519083a41fc3c685e3013e26dc2ab89c2883b321c18a81cd0126111404382710266097480780bf083a261a18acc87012602340438469048a09c40ef8529035206bc0d684ad01560d5c941831527d24212256c1af27d6027c36a8d51095a138a6a8c1ad048606bc51ece5d147a5a1a648d2f327161c6483f4c8788d20182552c3bf243e508a234caa5026e2a940468469010e09c40c38c71881a0c12552c469030e09c40ee8a17881a285a51ac5eb0be23d3a4e7d18f2559244e2cd8c088a9b273c70d84771e65142e13882f9075a0bd420b854c88d311a40eb840d0052062c285843b251a073c13893028a170914234851f081a075c014928d0efa062c0c681cf04e20be42858a3526060eb432782f5082e46fc48990f327de4914a8493ea8a1711a40eb840d00524a34122851f0efa062c0c68519039e09c417c9303088a193c20b836d1cba42547fb850b1f9528d6206824512dd28ae66489d78aae0db23a7d25921120b2c3a785809227244c904454d9382056c79e44b1ad46179a234c40d005209c425881dd035245bc83d902d048a28ac022913f146a038c05a846926ea0ebc36b8a1f090652a431182f92aba334c5ee8ccb0a9a3332234c40d048a09c4258907b22de) (ReplayFast.packedGroup 6 0xe1412b8275023e4c0c07185a1005a0794101804b07664a9c7928eef1e5615447d944c78bbe0d2439b80170302072c1d2833f098e1ee65eb8c5307e219d465985ad192d131e13a802913960974043855b2a3218b431f8c11098d1cde04382f92e75131e5888b3307ca2caa144c1cb074a177c1a6833f0646021c28f85150f72383c70e8e171c125904a8c85f50a623ecc937889d0511072e2ef834d067e0ea42c583f302c60e340348007026e147c28a8087098e546429881cb23d61ca485a80390bae3bec39b8f46898f3cac7348f491dfa54642638e3c8397021c17c8caf168231d40cf81ca874b177c1a6834906460fcc0b1838d023e15bc28f851527c20e940038f171e3a3b1478d86bf25d230da1d2ce0d1e3a3b141d2804f13291f26b4184948bbf15bc2e8c0870a2a1f1c1d8456f810e546205ed49707a202f4330938087e711b41f9438584ea271481a4017870a005c1f9c0872a490e161f98017007e010c0238275089a0e1417c8c51027a415c24a80fb1896188c81c441998e21e5a1c2c0130086011c01f840d070a125200bc40d007e010c17a80130832414c00b94b5070b0bd417c95112bce0b2200bc419007e010c13a80170ba200fc0238087092a33b206cc0872775005e00b80130022021c06c871d0709036601f80430832105c02380130a8215bca68854908aa0be4af385152d5a328473f80d88adf011c01f84950a83021c9d5441985f20fcc32783f3081a00fc021801700260044043838523ee1064a5a840d00860bd4009801125b6544220cc08719d90fce01f804709190e165bf83b0801b181c006400785f2001c1afc4870c9d009665a96811881001e04396df026e4e540034021850a3382003c021000e04dc04394df004a0c262149516804b0be4043800702ba06cc8fb94df05ea00942fb95e7026604dcb6882c709ea4b3ca9997112dbe0fdc20983f91aae15ba012c2f90c9e023c0038133026e0be432486111d06578cb6494612bce193c04382f502ba03647fd8025216d036604394de8043001c043813705f20084af38e7505ea106406c82c707ee5c4206cc0872a2a537a012c9fd04ae12e40618c632e21008609b80872dbe4e52003c0872dbe04dc2708e110612001c010930d010e04dc78440079c220c2406c8089004a001c04396df027604cc09b82f90042579cb2e84c104ba008c0dd82f92bce3a0cb9e89a10bee103488183451c6e0e12012c5df004a130206cc08705f23b9a010d1f71c220c249868021000e130c04396df027604cc09b82f90c9e579c236808f2cba130412e80a106be144c2a096c30f920bd4709953303ca21ec20b83b114da0c8c1d9811f01b23a0478783f31d410366abd843110d621d435e87db05720364729487b810e376c1ad8b468573195c15c47c985f2579c98680872dbe5b0c17a9533026e104c2068a6d07ee0e44a8b96af168d0d7e17c95e72bc6001c04396df0a8a27ec2fb852a86131684010c0872dbe26fa003c0871d72008409b96df09ce14541a1834f06920bd48b583230986001a0bacc51189e294c5e0400782ea4ecc18480071ca23b047678ec926ae26ea184ceef1b663c947958e891e3d001e1848ef7000e3d22184c7c91de23cd41af872d06111f265d8887b0c161f244359355137639520bac17527663c0c72b8ec31e0e2e944dd41759ece3d5c7be8f811f0636b2010c2f51d72021cb6f81371e660d3417c803f02663ae409b80872dbe384417a8f330c9e0224af383a9067e105c1c68029027601cc0b1806909ce13842c58515092e5544ab7951104ba46b41e981990a8a1e443bb9649298200840e58b51169205d45a241cb84ce072c47d90649e67021c27384e10a2a55444cb8f09aa224eea773d3c52daa1302763c039263e46ca75cc0872dbe04ec09981372e29384609982f909f24de46f195ef0266023c09d8089010e5b7c17c95e32aed378e17c864e9bb7021c19183331fa64ca42d7925c984f309c2ce8591194e140c6564c2797a22f642818c269b9b02740304dc58f2e0dccac14db39d8e3c026d4caf9019e307a6bed581237a143a6a8c5b304810a8694792bd054134c600a801d013133e61d7809c88bf117c2a5416184b20582672c45f28bd0dde1bb829a99b70a9ca204c6da71a31b2272d08909c9336622180488043021c17c8b2b18a631146218c55178230fc6288c4b0f421c2439d81e9033e00820a8c08702a132e62d9877c98bb1e8c62e4c87808e2f22640c2c9058a19947ed4c718cca0b2262ec7a51a1d304684f95bf0b6915be297852b26de16d42b785032d312f262fc844a954b558c0c181f50e9a178c1ec4a89a3ae07d49394a6989b61df252bc0b519a9185e1369159047103e630b80f8948b5afca4b96bf246902361b8808d04b928de91f8dd30ce63742304c56109921822368c10d02225554b12461b999233d466c824919c513c68db84f10f2d14f629e861b0da21c7a2bbd4630aed285e1d6829a82f306a40bc49dd87065b6486f49b1a7ae0bca4cdd4332c6a525a465d2e728120a9c9de90e6910f232c62f485d805217f46624853aa023c8a074d63b17ad02fe05f80e90f2d02f605e87970cca42ea41fca891796307c3188c1c8d0b5c5c83b45e3a67a475c2ed81828aff02d4a4d82f5082e22b43cb43cba81e0d6a138cc5d179257945e0416f85aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26bc6eb456f85f215bcb258caf072a2f922b7c087027604cc044808f17c60e4421389c318fa412412e81b90add2f8e043838d2a1a2f8c1ae83952e6e253a5f1c38d2a1a021c5f18be70ce6253a5f3c38d2a1a299c5f1867319d126be47f8be6933f008c4d781b123b6267c3c6922a97cf00b497a84a91d6a57a25f2cd9914ce36225f1cd9b14ce362a29ac38d05f214d46578c5317ae5a3cb9b4535826e04ec044808f013e109c5f18535021d2f8e1c684272a1a027c09b813b0a6a021c17c8c390ce659a25f0c08f011204dc09d853593da14d25efc25f28f12f76b9e8c9697b7486c90743778f221e34850837697831e341b98fe4974b12648a1903722712d2661882fa8b07095412d85829677096c76b9141007a45ba15ec02300260af47dd4b13ac3a21c2553c209021d29b6193814310d129861c6806094a7083400249fb866a1c1a04bc05b090a025a325c6130906192a4f5c007090e554a4edd2ed13ab02c442049c580b24d024dfc41504b905460a88eba82ef021c0bb9344937708c40a8939c81371acca5140998132021c04d49b7838a11f460349b1a2c2444a4cace1f00aa004479c822722291f5e0998fa28677135c3d940dd814e0cec3eb88831d1e03741f495dc8c7717ac31d918f1209262601e93b914fa21f489d498383aa073c6f8497d84da023c0448304924b38046f992d31c91227644e8d5491f750fc283c5072a9d23863c68988913b4d8c571487b8eda1d9cabe8924907b09640f8883c90530be46e6465f8cbe4aec18f47b98e924fb232fd4b90481107620e88488c7f4da459d823a8bbf00a4a3b45dd88761a6c22a848b09e650ec32286432e0117465648cc900f631020c1c3ad04e6060a2c1c03f03bd14fe13080cf1ad1137e1fb8202898f083c08744af9292260a1d2c03f074a0252235d3cf16190fce12c81f513610e960e689ea870b36440c142db8b9a172496842898486496490441cb971e261c8b7419585f206520bfc13714c105d6648967a821f2fbc16d8bc102fe0a245898087154e05d44be81cb17e209a4087855117ca2fa41c28bed13662f9c22a84f90366583c08a4385835e16b421d87a904e6021c3fb84dd0c8a3754b9e84af2612486496441cb82fe0a245898087154e05d44be81cb0f561544134810f17d22f940d782f70d6e2f6c3228dd502023fdc0968beb1ffe22e492741cb97820a24589817f010e2a9c5f68269136615445f38be92a62409c5ef872517b505fe0bf81ca834f06bc03495c882ff0a2458981af00d25724034806105122c4c0ea818d02fe2f8c0d38bed17de06bc9f78069010e043c6f88be5232a10ec32281952e7a1c0a0d3cbef02fe2f8c1448b1300d2021c553838524c2069c5f383a5089a4dac44688e122722f021d2c17f17c60e141448b1300d24984b3d85190919069e1448b13031605ec0ba897d2c3e069a1c2c28904e62c4a0bfc2891626021c0bf8aa682eb2fbc0ba82db8aae2f8a0bfc07b178105d65f789d505b62f9c0438aa7020609a40ba817f02550b6e3ca90eb03950a262ad8bee83972fa42a88bee82ff09a406281030ab605fc58941a7821e2f920bfc7a30f261e3c344879512fa15445f4907f23ea4fbc281844d17d64dc42c68d0d17ca10ec8a892490cbe53820bac1030d121e543ee888d09de156c2268551162647d45f4410f97821e8c0438273154e09a40bf8bed0f56043c5f8859902ea16dc20d88b7116622e417b838d075a0ebc42688f9208a3ffc5ed89b717be2f740d3957502021c245f48be7025a1e6c22a80690303188c249410fa126043c2c5858d17d60604087858d17d643040e541818302072e2a88be883032f7c5ee93ef0a0649645f0831b05fe3bd20bfc087154e2f04318867117e2043c2c5858d17d615443a38be90a06430450992590b0a16049f08bdf0f2a0964844882f05e62f6a087cbc121262f741ce87a3010e2a9c13485b71166411445b884d0f5225f4087897f075a2f7c2ab8be302fe2fb417b8bdb0202069caba828517d22f9c16d83670bba1a6c1588be113ce56420bfc8b911ce1e8c318913908d615445f386dd17d22624875410fa1262f741ce87a3010e2a9c13485b71172239c45988590f520f741fd810f17c22fb4318913908d615445f386dd17d2155c4dc8be317d654c48fe8bde821f1e8c08741758f461664553810f84d216dc45c8fff081a0bdc5ed8101025a0436034806081cf1e8c3cf8d12802f064c00b8137081a09d407385d12b4d039e00b82f504ea44540fa80e6802f005c206802902fe09d408680e12069043600b840d005205fc4e582750c5a59f412e40e7810e4f7c1d8404b881a0fcc02580e702175c4462340e787e6012c0148181002e04c40438b3504ea01cc9d08f3901ce44640db8c84809700a40c0804b002e09d4043810b00e64e844ed80e71e7244640da83b08217005c01489cb02aa042c08691290222043c12c81810096058c17c81cb0b0604c47eb963707a6544413881748397012c09888288303005c1a481810ade021c02595250052272c1a6827505f2072c09b877d18da45e431f954e8397021ca92802904ea04f4003808916fe1df40e5843b12c2149426f853f2c85072e17c8c6c8097177c0c9804a81c71e94a0a404b8bbe0d2419f83a50396005c01481810e6e1ee426385150a3e0a241a6832307e6) (ReplayFast.packedGroup 6 0x219c2b68cb11b2e168c2d885ad19522f5464a849912f515b617c8c9b0562315c8da88390d2a31443cf971105f25544043813128ca22b493987970e0a1e2439c8ca92b7e15b48c191370b4a4fcc4e085030b424a426cccedd05a23c3a6cbc40d082e0bd43bd8be92a7204260848d690301364617c811f2e2230fc6258c51171246d4133914b20c935be2d68be89ad31034aae4d2ba0a6458c2474181809604dc08f81811711185e75280331c29060675281c51c290426025840d05ea0be408f9511187e312c6288b8902121a3c3d282671a56311c00b8617021e393c2c5937125fa11340c04d2b8ab22e2248cc4091965212e822884b123133b6a448c6282df05bc6f442e18d220b8266ec395050a0ab2662c5d5289a0a7a31ec60508ea18f2650c92f0ef5321626d93a298f30dbc9a94c37868a4c2a608c1430d824c1243cc145066e4a5c43c4851835e528442849ab88fa071444a4995a40e4a2c0c989948267096409948438be626aa20ec11b0839060e1d781828bbb210c2ee450b84e6142a5f8c01722f12fbe12c8f3897db005cac94bc18f2a2f0204bc041012d2fae02e95fa97d30fec7b0445f8e32117a189c1f906250bb602e82ec8d43001c04e42c18d420b0214bd4c3052d2f9e6f394f68e1b09a43864be580265942197c5f5065d2f8e191909897c3010c72f49f186464ad2340c5f30d0109b613689f090a3021c4284bdf805257822ecc5d91f912f760148cc497132cac0438ab480ff17cca7d807e93031694252898123ce140c6d585511b6d2e06131859b01aa50648324b7f84963ef25b1c1871fbd2d8690782c896a7061c46e4b3399c2154466e49af935e3322597cc7918bd2cb63d8810f2b3e2ad205dc4bf017612e207ccf7901f12c6603481e294ff0acc1f2919e9487146476f44df8806137a476c12d11da290a53cc02f01de3f3a4d7cae1019e2fea4cfc5af11210dae1b595e692fb016404c495585ee0eb493348ab807a5672033c06720912176087859b2065216e1548eca909f488c6894831a24e01820dac1b50705186e30d8cf28f1f29e42cc91548db7148c36d43998f1e2d0c63b839919651e3e3c796f7177d1e3e1d0839717011cf69b297250f1e3eec17d43078e7a0c1c84743c984d6077c0f083c9089d15de9b493d7047112de13580870bc23e4c920956b20f5116e13580870bc208f4120907b016607c401e92d48793021c2f0803d1bee4e4a1dcc58d14fd0e1604385e1129627921aac4f305e213d209dd5791e0104ce12b83c8820f1ea404440f986aa3a1a047c5f50de5022613a841a802f04cc0838087026e0bd4206813b0112023c003848b20a6005c1d48f732776384c7424017810e04dc0838385081a11b4003808f011204cc24588312776116c00b897d021e365c014811f2c9a4fdc2f390d32af610dc9ca8e6110ea537c3ed8ff9253e442c74c4017810e4eec17a8029082e0be400b834d067e2dfc2fe885d0772130c4838e8b01f212da1dcc08729be1384aa88f151e8a3b8c5278ef485075c647624133820e0bd4044884f07520a640998087020e213c1dc84c3026e4f4c2068029082e04ec044808f000e54449dd8e611ade3c542bb88ab021d04ce0438107109e0ea41dc84c3026e4f4c20b82f5081a04ec0998089011e001c141885b0aee0e14087893f9e2a3984455c20f1e81217e206971090b7005c52245778a3a00a422089fd0aee16d2427c087020e04dc9e9840d106247dcb8880d89063021c1d881068adf393c08743b9810e4f4c00396cb070b041c206970f026e398216ed1b707090a0e01494d317b641247369636820f041c78241c1853e17549704107810e04dc17a838d027604cc044808f000e0be40e081072a1a5a3c84e93bf07224e841ee83fb06ba213c2b78b2d167e2cbc5888b3303d20acc1dc883105ba46d41418b392df623fc4d78b3701aa394a2b7c2f5010e0be42b7839d12d22dca2b7c3dd010e0be45dd8b6306da2c9c5c481e92cee0acc16e88310773216c4aa83b8820f070404382f9020e2eecb9f8b58820f021c2b781c1072e041c5c0899f0aa22eca083c0870ade070417a82f910be4efc4a78b4516ae299c3488b4b133e1cec083485f810e15bc1cb81c105f2217c3398b7c90bf22ac2b7893f07e20f9c4cf8087073a217c533821490bf021c04f81c1026e04ec044808f10be35bc58c493f915615bc04f81c1071a04ec0998089011e001c5a9885f17c224fa5a9c41b0f1641241ec83d72cb2591a455c56f073a021c0e082f916a60fdc45593be96a7021c2b781c105ea0be442f8403127e253c5a58b4516ae1cec348899f020f041c5a9499f85ea0e34aef493f872e021c04f813705ea0e3409d81330112023c17c867316c22c945c38b7d1472267c5d489af0cf62e7a42fc39d010e0be49df867316e515be0e0808716860be459f8673165507062ad8087026e0be40e093bf084e592c33994bf0cea2f720e0c38d05f254340e08caf0a6b5cdc62941c1871a543429a856f076604dc17a813b0266022404782f9013e0e5442f893f1b16344c696899f056619d46e989af1bb246d441b81c117bd24fe17c808f011204cc09d8137071a0bd429a856f2a1a027c1ca885f0ce6021c4a7856f0a6a0e3449f82fd0aa621dc683485f8766343c6958de51b124674159899f10be20d433d91b51ba2)) (q (ReplayFast.packedGroup 6 0x21dc4d18f8b26260c345f24f65acbe302c6158bcd072e30ac1398bcd010e2ab4045809100d217841348f6518525b144d98c2308aa54c43548c0b105e2fdc08d88490cc620744fb92d69ecb09cc4288bcd21b60bdc8b38bf71eca577c87e8c0a9ecb0bdc5fb810f179a0eb4762c40d18160a1472882d51d890536128814c9dab021c2f0945f0c2650e24ddc03f137604dc97693b913a93a1e1528ed49d0b1e2c20983d69c9309cc0d6935098ef32cc63b839318d5380e04385e1035e40ec83f81df00b629f45014dc9999235343398d48823b017408e44c5898a53e26e2c3a927bd36767a390789803037c0ae4b0ba7223ce47d3920695ab13e412d854a94f7147c53d4ad19b3a153c2ab8dc8958f16b49a7459395b62b1c56a859315a12abe2a28b8e81e3010c0788e02932b264c4ca44cd899a3d024abc4e32aa2545240dc75d1c911f5e557859d0b222c2a1c0c38104b91b2e101913a8d931b2c36490748edf225c9f8471b9eb6259c0118f7527e5103e05a921886ff0db42a88c00868b026c41d4281810e0d040ab86cf0f52105417a834506e20dfc2fd82810a2e14742b687c7101e2fa47b2844308761d1474293032a2203621bfc6fb082a1ea417c83410d9e0a042b680171d190a0614089df02220b721a2c34107610c6e030800705f5055e1a2972902ae3d1c1bf83730d9e0d149e5840f06361f5c030440f868a1dcc1fd94b682af1dbc36783450ed2103c1fd8795063e00740ab8f7d081a0e22207c28113b10c6e3b786cf068a0fec3b4831b1b8a0c7c0ab931310361b3c1a283fb063e0c6c3b787691b8a00549e584111a7e018218dc7731f0217ec367834507f60c7c00a871b0502277cb3680231c823e8c4ab876f1d0e0c6c80987c7003a52b47ce81570926103c9434fa389c6112a7cec71b0ed21dbcaf6471b8d9e0d141fd831f002a17ec3b78769050224cc7a38dc50e36112c96f848900c11c6e18d871b0876193496f4f93881a3e26a9a80609f074a040304f8187f61b3c1a28f67268a0c7a7bed0a120553d9e2038f669eeb0b941624f73a14e01827b6c37d0c3a0a7c00e96029ecf16c47b2c6cf04de1ea420d8be90682471418f426d830e2e3a098c13104d93d860438187048259cc22d8a6f268242a27afc2f90bc224ca7aec2d900ea255a7adc2e729113d5e0e781cd00c11ee63dc8f849e9319a48de4f478ede1da43cb4f3da8fa332a79cc057240d3cd67e8829e9e671b1c83047b18f6203440874f259fee484278fc5a522bd3c2616e8a1e9e0f17dcabe85e68abb33d4689855d16b53c0e1399260913708c40148be08f8b034c08740f181e2073c0ea94a08baf015c02a889a8b8317d42eb90f910da17043e24f01a422445a676c0390be64b1a1bcc37900c11f4e1638ced292e174c2ed81ad291d0a4e14983a10fa50a4e1498ba09de3061c2274edda752334c6aa867b1ae9397eb46876f1cbd239639895168f9707d41fc823c8f371e4cb0884f68e83004400d969a8dd3061c22d46e184d6021cae2808b0122450418244b79f2607cc25b465b807a088c89d45639dba04ea1b3c2610b2d0a1e01e939883471c2431882690f421a3c3e7913913664d8c3e5803111ca23ac035884d11f2224c0d187330f36450c37486e10152158c32d82870f7a0d9c3a04e9994664b92726ce4d05a63a624a6c69b12993bbe7738f049ccf399c72b413b82763ca2773d6771d993b7678284cf1ccf399c1528e509d9f399ca8e8f1a9d970baca814ec99aae447400b953e9d8700fc98b801721893aee3d3874726ed3ae690b85032a5d3ad602d93409d1f32346448673188d3a262ce8263234a4104b064d2799e6307c6c78db715f246346934e87adf2008c7e14e819d0233c2272d36909c93a1690782cc9d03033c60e4e7f810e0bea736c79124ad26c64d894bc80ff071403f4419867e054c5e084150832105c736441986e2023490790f105ca106435a95e69cdb3fac8ef86b31d05397eaf687692d19394ea298b6a9c7b483ca9e4e1784d644d200cc1ad0031384ea3894ce9073010441c4e11ae06531a700c9ed2c0d0c161358304830b0cdc267875f030918060a98043067e18021aad22d2aa20d5208cc69b245a04626f9c4d72b39192e2fc864a99cb33945904def808e4ca2231c2e325f61044209813308c5379e73482d51e390c9619283311d3527065ea80cf18a1220624e883f019e22044e08da888330bc420c4de5828605aa6edd0532dc5375e1a193ca9bab0ca49354dd38e2a49ea6e8c2d11d3136ce08a84f49b57105469f4c1185a20ed45658b4b00ee3112019c1c5006630426cdc47f054e588a6cbc26f04711bce50e85b6830b1bcc2e181849b232f3c64dc137136115562aa8dee812b005c04a447188da554c2384c57a4462d42598d5531f8d29160a1910887fb0ff42eb49c18c622bda47bc41520ae15b2379c5f10de643d447b48ada5ae56fc84448678ebe17c432b95dd11b2211635e905b0d82211241cc05b090a02622bfc4d52d9d15b66f1856d05f212747a1456d8212103417a82f92e2215b4b6a933d2ab915b609b840d05ea3c54a7382d106ee15fc771449986ea4b02084c1090932021c598952283034eb4522410985ea126408482b1081a021c6cb858b0b5a3644a03818089330424158840d082e0bd413a82f91936315c8da88371176) (q (ReplayFast.packedGroup 6 0x221c9ee8e9e949300a4715880e817b483c05e963693cb021c5a449c9802e15b2227c36f089d244e045817b163a36ca1ddc993077613dc590945b13bd1e66b68951089eb00a485680b50436089c894802d23ae0b9403944eb90ca13d436686cf02c1113e04581d905320ba4531880b03810a1e74f8eff064e3bb20d5cc351e3503e6139841b0f1a30c401484eb050e113c07c934109d503e613981e30356078481e826d01f206344898e5d0a4643b2143c013050d13ae1398c3109d61e64b8882732bfa13acb888c31010e193c4f289c9166127962758273275e053440e944693935c44139841b0f1a146483f905e8f3300443cc803f008e40f4489479983c24ebc0a6864f008220749f58fc722b63bba275cef101f1113e00d89e50c9e01642388eef27d503e63cc827308361e3423893eb09d63974030879904e6106c3c680f917ca00fc2278a4913912f96423833289d730c4327827302f206340f08e492c8e13ac8d3926705c62fdc19047998f32544c1398799179a021c53e8c310c9e1e64139897f05f612cc90c900517ee0d4c5f2881d27d62ff616a8e6697ef09cc20d878b07b22f960c6814c8f3325fc3cc894a979b526482f479984e6106c3c6897f0f3211c45e647999a9a2fec1f88cc8889f30c4327816304e6106c3c6879912fe021c01f9553227647d40f3844f129635145e6cabf149b0fbc921494ba7060db2227cf79089d11c60d78e030a9503e607c818704e6106c618864f010e03e401f9553013201640148a7d1a62252c0f381630f3225fc2278f790a46146c29084711eb1113e6dd8c1f0b3a267207cc27308361e3486f8c310c9e25fc04381e1029a29f4742844f1a6a2cbcb2390a3220203e2227c1e10052113c01e88dc88f73a7cb16847b1e1d27260438855295634c40f04993949a4eba41ad5ff1391200e0438992812b200c41a82de803f025404c401d8022007c00e949320692c763da898688e3021c04c80590c9e591c23895ac949340644be916c922b06b49c7484784e639249d796c69017022c04890488fc7021c2f08a4d2b551f5e0e781d516c11f1606887c48ec3068cac7810e8ea3566417190768d4b3b2cae946a382fe01822a7c6871e0914a619183b088f3147474643c384d6061c93043b9835e46ba18bd06d26ed0c3e2a78bb282e3294c3b08fe682730ee46498599195903de18c9247063903863cb83c312cd03661918f090665026e8358f451d4a3c544058f3e80f301e404d831701c20be424180450bf203dc01484790272557406c413985f2579c3a840f780f21224310409b80f2122431080790876524c9588045062e04e4981809b02e203dc2948029062e021c03c84830bf2147c288835906b60dc418781ba8a5301e421d94932562011418b8139260600a404382f9091217e43be8061075219240dd8611122a3d0218bc079062e063424484f3875e078223cd5e71ff50c5e23c86b50d6601e421d80452726190c18b84890bf2157407a92bb00c236140c983590752580a23cc47900f210ec18b954d01e911e603c843b265e01e421d83170bc2026c2418045018a17e4311835906b60ea43248e830c2211e44fe952d1bd614447a087cb14ed11e69f28a5515350c5e03c840308f10c3e9938544813701e4241804509e6178404d855d1b66100c9a2409b80f2120c2fc809b0d4659bc324409b8bf2011403c848309e6026c26b884703260d64187831702be06cc29485a5204a174c38f836a81371784a51809b28c115760228df289e701e424195a90c1e17e4051407980f255942fc927709e501e62ae840d00f11576352806080f31a943278e630aba559402282f90d6a29243eb80790eb613ee0fa8a8480f344dc17c877d09f601e23ebc3af1e7501e6a918f411c0e30bc3eb80790fc5292617b82f91cc61df42fc87b32aca49cc326960526ee41b4aff8b1d06b60d641d48a48963b14640c9906f22652ab63ae8fa88abb54d4030840d0ab9282e9a2875b1f7515766f195351e8a17e43d98e630efa1574072819314165574b4e864f20e21932505cf150ebe33d456d807b1c2915766f180450eb63c54aae875f075e1572279d5b309e523b613488ec940704040969121237126d6aba90ef19b9248677a8f231e8a2484752400d84ee00324c8c7291e851f2e13787ca863f0efc9b480b5285a176c7ba831f27964f4400a81b122322942368c039006a37a2032c61f00ca282a098c4d7008a02dc032861f04fa44fc079813102721b44505493385f2178437c87011265263e3af8fcc87070be43228dcc820b1ad41c69571071a0bdc082916b00c1041617b86b5071a09bc1c881050d664dcc17c85e1244e263c90294750706095c03095352226252cb58498f8b9e0be47b9896690a3001c0304849802e40d2417cfa52a62384a2bdc1e9056626d2186c2f72aa1068e0d18c250aa230aa0d1c1a3182a155c61541a398563ae45e681a321b60c34139885105ee406481d810f17ee285c76241a397ca2ab4615898f132230a45018b1d035e0c341398bcd203240ec0ee96c518160e341d7882f17fa2fdc0d18c2308aa046c424967b103a591428c857b0922579c25f4eb98ab62c725f2c087163a280e2ad8c2a922b162c53b8eb90a0654b44ff430d9856022c04890db010e17840d78f652056245435493e11c920eb49b384871406) (ReplayFast.packedGroup 6 0x32ba103c2cb040e5c92165c21d192e314c203867b19650ace24b8a22852b01a4310421d98a60a5465782f9040e1eacb9282f70b9e316463e82b3043a03b49988ee2843b0a5465782072d1e5c941ee87ab0b9e31f4ab8826f05ee31642d782f9158609a465982cb043a08ea165c73b18a6079c0fb9197195623dc430429586e632ccb478407052a03ac0258d50852b0dcc65984070b66470cb4787a90d5609bc62982fb083607cc0fa82952a220b9c16587450f2d0a5617d85b32386270c076821b13da0e1417582950f2e24bc37d8cb88837270c11f823d01da03944fa89c304ba0754316941116810dce3398c52840f0be45618207192e09a43d582f7081a314c62c80d3020246a43ee8fff208a22e41b98cb3197a32ac2c685b70f060b7c15882b3211a31f21b9c79f2989081e17b8c5318b2081c63e83730b5e45943dc42078e16081c20d470b881a1c2c2d781f5081a0bdc3d587cb100a231ca3284190d6d1c2e0fa87ab138648cc8d887930e9a309435b464185ee316220dcb410ab2322a10ec191040e09bc10e87ab04de106c1d882f727be54621b9c3df07ce24641b6420798a6270c0c3895306e60f744cf966b18fa0f7c103836c86e7270c4a9826b030e077c16bc40d1e290a861508b3e85572d04a058bd685432d043178b34848f4a6c5ca4235848e2e8c11a8b9f0ce62d3a123cb37046a2e7c12386311741091e5d08247046a2e7c150838d07522de416b82f516ba212c142881305550b5e1508557171a1bfc16b42a185420dcc202824686e72e8411a810715321ea4b4781a304c62e7c3d2863113721ddc3be8b9d0e6a162cb0d8a0f26c6468424b8b9910ae2d7216bc235173e2e8454c86310f520b5c0d187a1081a19043bb877d173a1cd42c592f7141e4d8c2a88691092e2e645cd958b16b90b5e203954c85431bfc123c24705425c445a742a185421ea41238b6b166e08d45cf82d70e161e3c29087670f2e57b45d083b10c620dcc50d478f8e160a843d4824716d62d3c47092cf17063e141ef8edb05662d7417a92bb25f2259c50f470b848e1df415087a9048e2dac5a7895f23862fa43bd870b17063e143a2801507be259c76d8eed05660bfc5ae8b7920d237b2385c24705ae105415087a916d62d3c8e18be92cc62e0c7c28b9d144e0f7c76d96711e260acc2b08b5d1e2e0bd428d80f52ce64502247c7a9259e347c3bb42a1848e4294150851d28c50a861238b4f2e221e4c1238b6b169e0a841f583df03462e0cb9992328543091c16b87a90542518a16bc7a926ca041c07a42a19e1e1e4c59b82351b2257b4a7b918705d6414c2478b8c848f2d3c1fd840708222e0c0d18247018a033c54c82f516ba0acc77182c5292e004c00d801f29a1091e20381a307f6103412382f501ea39d472b4247970607a41ee8b6b169e2d7415982d7105a209c3fd904510b22fdca6d9601048e2e6410888ff064e3b6211ac2f9153208d415083dd07f6101c5c181a3169e033c17b8b5d02020acc5fb882705ad0a861508b4f05ee2d7411a82f915321c2c3c78b8305663b6c1379273058e060423488f48e17068c07a8c1685432d3c11a82a116d60f7c1f58b830f1e068a11ac2a116d62e8c11a8b4f07da3c5211acba3169e0a8417c8a99046a2e6408189a703460fe40ae8e5305ee4f7a11ac23505421eac34d957d2b7a1c0a11ac41117460a845b582f915322d3c11a81a301ea033c9118b99174239d4373882f076239da11ac3f917062d3c5d189ff0b1616945ce81ef12121c2c27e89750469242639d82a116d622a44848a07174127fe4ff8191043b087417c8c0b9a7e18824ffc52f12eb1034499465fa62a197a3c7d6751ece47ca150ce13186a1acc150806113fe121c5cc84f904aa30d4150806113fe2e64243966f02ba56c45a782f915321eacab881a3019e03d459b82f70836577c20282930f1e58c473942a1986a05743598643166e0ea46058b790f1e25d45cc8455204e2d3c150835516ba10341428ebe92eb2e843d182f9153209a44ba4c35966e1eac17c8a9904d241cc5cc89ff07522e840ae8b790f46302c3c789758b6e22cc822957512e9302e3d584050dfe065422095450a2254b45ee49ff85f22a6408187ab2ae22d3c0d182f7019e269c5ae918b17460ac41598f8d17051e3e4af858b0f1e4304281952d24b227fc72984410e0214924ffc78f13fe48f2499cf832ba61acc49993e312661acc34e869922ce3bba499c6b3192e3e2c2918933181625646304c2faa1e545c0e18e4c95fb2bf45814c2b9c9e0904a88810e985302d4a4f47b9856610347b145d78b62061c44843858f52101c8e190a5048222443dc82f282ef039446e826b043605dc1c244f5807a103c9a585d709e91c5e6fe871726292cbe1948e5495eb12442398b2e870f1e4494a838706862bd2612c6432d11308e3598f06983f3d3479141d5839e075412e46d18da2383c0188e5a83131ed40c44c15839a3ce222cc0170bc2116400f8b1d295d302e2fd86cf1ebd00de72d80371d412fde82288590af512e617c89890c4112b625c84ad09752f9634e869b283d21f600d801110fa04dc9dc911496935bcca1b4b3181da01224ffc9ff1f8123de45d924e8ffb1cec3fe802a8adb07a48fd45418a82021c6b482f50ada55440888a571e624f1447b4b21a0a6546c27c488798be)))) (q (q (ReplayFast.packedGroup 6 0x21c5a184598ab6022220ccfb10b3659042c58bd30b3611645e584190a0653c222cc557011110664bc92dd0e8e1614128825703c602242a88c3317a1078e0f181df01162c721b4d0a72226010402c802c86cb00fc22c424d8b4245a2095c12b0b46126c55a812b021e31541268c4107de1064146c79f16fe4882126c10f18aa469445c8fff116a40fc45b884d0f3e126c55a812b135216846248b2d2442167c85f824b049a03fc08080fd00123114034948507ee299cadf816318860bf42798b2b038605941b483650e1e0a3224dc12b05f231442d18c550ce210662d08c48825704ac0a3cab5010e548a095c11f028e043c2d68b2d01ea04ac0d2c7a3011104ae2d68c4f03d6098c4d289a90b16246c2db88b3117222a47ff812b0252479407f810101fa00246258c3f2b32215c7db84971cde159c8ba86572a0e0ad20a3cc4f021e31542da879f0e72283c0878c55092e06943cf82630b1616dc45c8fff028e04ac91181011896215c61f4147892e03148b881471e2106960a38c4d08322ad20a3c2630b16051c55a8b890c320be4628843b002e12545f6862318961a3c89641478e721e7c0a38101020630fc6258857092e283a0a3c4b5234a11b40f58263134a26a445988b9117e22a47ff919b22ae13f424b87c7188657dc3e08b2b028e0694adc8c4b0936488c82e80c90a0112d608f879f04c616dc45c914d00d2098cb0a808904e649840b1818d28f6310220cc531010e3c9a136c087130508c62e984b4823b2ab47d641158462089c11991c5032600a410d8187008605fc136897b016227d408a89cb17c2047420c849329ce59944b787150ef11066118802912f602c45f0819304da061c4cd896f0e2a10644cfd55d2775266e118802912f602c45f08193030e0ec41b691f716dd25ee13682270436061c0c9823104ba0ec40dc837112de0852136c2270436061c11882330326010c291826d04ba00a41d881b91246039405b8c0084db146c29182270436061c0bf82310052010c0588be11dbe12341364975891a01e4249473d84d605e4043840307921cf24b3c0870bc209ac3a0896713da4c024b3c09109e51d0604385e10e8124a628981608a7748d4ab143298a763b44194892892bf48048b642f184b20bc47f2882c8bdb10842f693328e2f1c5c1c44867865a219a49bc5db126d1e0e25484e0845b0b545534177845a05dc3c180608b87550c2e18a4a842700a4109456d87c215b24a6c78d1ed924663d0902892131e2c73648f7826e26c243dc0351b35126612b84989027021c40947b984ae1ee205fd21d017d172609b912688af172422b4037aaf600da05cc0b91ee9212e0ab934c82670944099483d8a8233e2055c259015520be0218bee90530be45f244af84de12ba31fd1b7223d0cbe01d832e8aef18fc2bb42d19052193a06ec2d101b920b64cd825c904f4d0c7bb481384aa2cea3f8c5f710f51ee60f9883c874b17841d2478f835a277218ac0290629115e2ea84568f0704dc990477b826e2622055c251015509fe13f8faa86fb1fc4b1940e19fca0df4070470b86520cd474d46419e1a3a1c7a742a59d3a3aa41528e96864f3aac77e832725250a7e2a0809c84fb09f42ea829f0bb61b3ca27462d9c9e241c0d145bba5c20d622bdc40d0a77395c5978e6887b7021c2f0880b01222c1c1ed4535ab2e2b8a103c7610f8a035456440e9946e33f2044cc53040e02249db8cb317ae03a465782f91586106e4d391a5049628ec45a40e98a6a022662980e90112162c5f44373819e450c0dfd12123c9022607481bf195e081c5eb80891586453c1f5836d05031bfc967408981d21ea413a83fb0112150408482f5002e044482b8a57219e0a0496740e998fa06fc657820717ae314c0748b81192d0aaea019041074d03a62d6820717ae31f462981bf195e0aac074874723de106c561918d18b20dcc0df8caf040e2f5c629918d18b2033c3d485ad055603a43a3915103d2098c4e1810323ca474c3ee880f0eea22344ec936b1e8e14ec7928ca48837314c63e82f51a663162155c20717ae314c1f281e9037e038c65783a7229e267445a8ac302c640fc04393ff055603142028e4e86e7452464e42cb83d63ef2109d4630dee5a820dfc20717ae314c1098cab037e0fac1b6821d8e8e168c51641bf842632ac17c8ac3037e325c629820717ae166c517883710c2087484982f718b204042bd8c7d07f616ec4de421d85f22b0c0df8c9718a6081c5eb859b01ea033c10e917b03d231f41fd8e78843b0be456181030202327462c9525204e5462109c2f9158606fc64b8c53040e2f5c2cd80cf03d6084c8bd81010c81084e1038bd703d60be45618c53019e098c1f583e506da31f48498a67168231d40cf95cf0c8106fe17c8ac3040e2f5c62980cf04c6087464e810323ca1f7c81f82cb195603a40f5972723a6084c1f581bf06da424c5a042cb85f22b0c1038bd718a6033c10e8c9d23ca1f7408187a70e8e169c3bd83dd17d231f45fb8640843b314c17c8ac30f4e1a6c83982f718b20b2cac2837319561d1c10e437398a6081c5eb80cf04c646a47ff88b90fbe40fc3ee88a914fe25ecb938c7d092e0f743a4922509ed0b2e17b8c590f4e1a6c17c8ac3040e2f5c06789c31c561e5c10e8cab14fe31f41fd83fe843b169c4a6420798a6087464b82070cea) (q (ReplayFast.packedGroup 6 0x10449f986e51c9247dc18885711a7d1b961ad83f706ae0f2cb0185cd28c114fe12c8255275e34fa011c4a313d6001c0348623004614fc3a9922d081a10543fe906b1aaa2b8c68b86910dc91ff60eb8f531c3e352c34f910c8ea74a040038d4f0ea6075c7a98e1f043e36ac20681f50a4a404c4b747539a9e1cde206906a8a7f008c2519281000e188c29f90a71b56103439b8d57043e55340fb81f50a4a404c4b78a7111391cde297906b0b16227229fc023094627ac94080070c46075c297852b0b162274a09906b1fc210346e94023894627ac00385e1250201a4311873708325abc87694c902c60f74114853f0046026458e81a312261d4c13187fd1602372c6e0935f120241723fec7a51d5a36fc32f8afe8ea744a440685870a2a406a39bc5e100d2355457194e50cbe353c916899309f2345c34486e5820223b232fc1030d1e23b2011c4a3000e1784940853f16a6061c13589ed00464ebc40e8e832d6114fe045864e8947128c29f80910c9d14fe11a803f1e0a071c75244a38c9e00f4048840d1f1d106e0a88e9e86cf38bc4c286e485ff09bc3e5811521150a3608a90ac81c7038c658808905fe156c2a88b3f194609cc1468fdf0a7e06341f78c66851b0a34044855b167e155c6448551194606bc0718cb105fe08143cf8737158209a41d683af18e6319c12483ef0dce31ec1b38ca91382165a1b3c201051e1d4c7f892f1200e1154251428d81121544651855b167e0bfc10280e319621e7c39b8ac107ba14fc1d683af18e6319c12486e718f6270414683670836325229fc0890ab62cfc13985511946038c65882ff0b3a1e7c39b8ac104d23f7c81d8163031a01a463381270ffa51ec64a8c7b08373fc465442ff8112589c5ea826f0836064c04483af1fbe0bfa22cc1871c91106e044962702f6038c6588c6717aa02240c3867b192a16bc72487cb18e6092463d42ff8aa2328a0d3c59d0835038e22c8b3f21261cdc22c8b3f109a116c5ea80e301122b046338273034e212432f8d6f18f607a417f817b081a0184034853f0aa2058c7ef8ca285ff31ec633884912fe0eb4407877d18e649f43a382ff18323dba32fc737158209a464a80df01a2197a0d3c73708b22cfc426845b17aa038c0448ac104d2162c2d685a3192a32a406885b703d622e4a428fff02c615440d38ca288b7061c2d8840708b521360448557191121261f58c508523004400d829113d11e3e4e28eee8aeb241c2ba8e8a8ef3414c08c476199364862387c11522651c2e3328e2c8c331e3c9334229807e007c1148e1e8a6f4eec913894e865b27dc1dc408f8d820cb43af808e870b1f2c08a880482f705ec1c28d0489573844b6443858aa2343a0bdc70b16ae12ac1c28187021e4fbc28c851f02f60634291907f0f8e0c74669870f0c3214dc2069686870b1c2c5ab8761070a1c3a3b0c70b16ae12ac0d7810f0e1e18641398f032126077c41c8cd32cf61c5420685110a2e5a7a38cca31217d1866255870b16ae25042cd859119f634242228f25286d12ae387870b16ae12ac1c2c5b1070912ae3858b570e1e021c56b810f0956168c2d68d0919f618640f58c5d290a586c0b188b91ffe069e0d390be8957043c3b0870b16ae1c3c2558d090e321de483f84fd10925b0c0b1877d07ba4d7c3f988a928920fec67348498e162d5c0d7854b089a41fc3b093ef0e1e021c28d8849109a1d14407484d8e1e343c37d870b16ae2504b15855719e1212662e86ff0df62b5c13489411b3a159c34489df197e340408093708ef31c3c3c687910e3a454466f8d0f28e6470c3ba8cd310960e4c5f48ce705fe10347b44719821e1d843858b57010e2b5c07a86191d2112ae087870b16ae021c56b81af12820ee4a1b8503051e09640ff871925ba149429388cf1bda261c255846908ba016c30c910f1af233c23b0c70b16ae1c3c4a0858b070a043c2cd859119f63424a1b8ff7278e1c646f64385835e061c1358e7f03be0eb47df83848e1f3444387810f1a1e1c2c5ab82730ec21c748fb87c7075a392480c8e03090e146c7c547618e162d5c9f782731a22021c56b826919be155c67887611fbe40ec0b1818d274e022c669827f049251ec673933b1a111d863858b57010e2b5c66f8d11075e334c373828d049233ec6738ff121aa3422387c70b16ae06bc0c3870f075e0eb46878cd319be09242ab8ce719e21f2c1fc85af0dc11c3e3858b5704d62d8a385c1bd2c91197e2db91811f790a361f7828c8c331f140678cfa8b3f16b42d882f9040e2b8c07a82f71a2e16b466585b10346168c6a98a7f1a6e0fec967851306da54442ab94e508ce0ac46a1967b23165a92103c761040e14d22cad3a3143d16167308ee31e823d1415b8595121510669e18f04864f4a4c38583268273008c0098275109103a691f80e881bf162c26184190272101cb4787a904de470c27980df022a08fc0f996e72caa101c5ba40df8b16106409c84072d1e13cc8e1802904de1ea426196730482528451380df008a3d849ec456785b201d44ec8f468273166409c44b5873e022224dc19312cd04e624d84190986162c09c943d03ee2a141378c6b096a061c50a87cb0cbe10344ac44f384de07dc49d8115047912d624d858b0832130c09c81f704de12d40bf826f00c20454310823c896b09bc0fb893b04760644605449b8b32) (ReplayFast.packedGroup 6 0x386c9bd966708fa311a178c3ad0f565a4c35b4289804a0a249bd90e723be090cac3869b2e5d0a260448367280a3152142c5d30b96176c14d8bdd1fd600941db8c128427060403182f70f561f5cac282f08303018c17b840d0f560ebc1d6827301ee084c311828503021adcaa58697270252220c0cd690301084e10980f7075e018c20683ad04e65c6c142c08726a65b1c698916e8427018c1d7836d0426155c62f4213875e0db407b86dd00c60bdc1d6838d051234bc68a8709050a084c40c873284270ebc1094289875e275a109c7a306d9060607b83af00c61eac1d68273030244048a3821326a65b1c41486b6842709cc07b83af03020bdc1d6840d00c601241099101228e021c95185e103ba29f4aa9905f21ba3b7c3c885170609084e0d7905e8303018c82f808700c603dc024840d04e649842f08a7d2aa650fc76f85132385017614c805d164103de07b83af00c610343d583ad04e6084c0c08273075a0ebc2068063042603dc17b87ab010e074453e8d310511084e1098a2b143e090c82f967b107249820c0d16f24c239749f580d90d66297a07bc3af00c60bdc20683ad04e6021c07b8a8101ea204c9308aa5030103de1d7804900c60bdc20687ab075a09cc04380f70ec24d148e7875b24c21b5c0c0ca1f1cb903de04385e11bee42a489d95530cb609640fa8aa5292e287c07285e11cba50fc29787910f2a15742228f488093018c17b840d075e0eb413980870022004c00a82990092075c0e8803d0082060407b821397c628aa07bc04900c600f417b840d042656142fb8ed501ed084e206821304e60eb41d787ab081a0124043806300260bdc008829903ae074401e8041002a06049a982f10d6e1e4c71f8305a7023f1c30d421384261fda178c6970d6d060617b87ab05124d4ca88949b0302554463882c90f2e561495183ff20a20bc4745859f03460fac23d42f1aa2255445558e511d16348a144d5111bce526c16482f12b0a03641b68729035500961b68c41199200942e886351c4101260248305008a09cc0c5926105ee0eb40088299002a018c20683af20f645bc2f193eb20be0a246d79605228e446c75d8ac6860b012402282730316498417b83ad00220a6400a801300c610343d583af010e03d450a830526a6320421584a32e1644048a38af508e636bc30d4305881a01240228273031649841d68063075e0a265f18e5c809309cc0c5926105ee018c20687ab0092110407bc0132b0a0b243c340498316012422480150026018c17b840d075e0eb407b95852c0a0b24381831d2a22287c51540f783160124223827324c20bdc1d68063081a0ebc07b91c7002616d44de82c50f0d03de20682f7075a004414c818b0092111c1399261075e0904283406381ee018c048818b19b1018e0318195075e0eb42068289092a018c0ca83af0ae24a8c88083ad081a0a244ae80f705ee09cc0eb81d101162d841829511021e122c96192df20fe144c7274571881a018c3d583ad075e0654144844184261ada144c7ab04e6021c2f086430d663c1cabe937311ea2924a4084690a264984b3d809113d5018e07b83af081a1eac1d6827300c6190c3599535090618fc8e3857126e60a248e3843b010e17849308741143e191c1038e650882110c21d85110b6a51fc3cc8cce8ae3292428e91cc80c710ec07b840d00c6075c0e88f150dc208b6730822d1d49018e07b83af05ee10343d583ad04e6257403145078a0e297ca7883670dd5141e0878cf717ce166c1b38f18851310ec07b83af05ee10343d583ad04e6073c29185190a3e1df4b3d85712a22043c144885d0b3626f467f4289a1fe333a031d1c7088210ec04385e11442124caa586b725be2824109869729c256d40318b6128be1b6c28f9511051233dc686810f0b26539c3d88e9081ef0ebc17b840d075a09cc04385e10a0e10ec221855d01ea29bc95d8813272627b408a95ab142a3d8407b8e01118e162c2ca955d285d141e20687ab075e021c2f081950c5a1b9488092a31846257424a848b25be520c0488c9b0a0d1b962d68a488c5b065420687ab075e021c6c880f5092a128c35993728ae3525cadb8b608a7f0f8467444a38b6242a40c3967287570bdc3d583ad04e6255424c90a91ee10e961a086d8871304dc01e91f52dad0d9609b840e8047008c01e9281000e03d41378d9101e64aec537914105f65a3c88983a5035a06bc87d8e830e7a446cb584023a5024e540114311882e105416e402389460c440039113004617dc4f585e12bce3fec0ae431180460c4481886110bee518471b95e7000e17840d68389075650ac0eb8e5f22063d9c3f881a311ee393a188c02320621844327808b0bee5184af38e83094627ac00385e10a7e5b24432831106ca528ca7f825b1dd2548420b83af202249f229fc0230bee001c2f084a313d6579ca1c86dd00d2188c29f85711b8e2bf437283970f421c2439988fd11ce44e431646e58cbe370a316cdbd0aa2370a2b8cc95157a197c647453f8ae22bc2188c9932d91008e0118311031a14fa2b8cd830cbe360229fc53f094627ac0ae963d23ee0a4c782453f8622008c003834903ae3d4c7c7811525110c4601184a32502001c18883a91d0614fc8538dab081a0d6419081f5259e23dc7c3862c8a7f008c1d78311800e128c29f802313d64a041ad83570826))) (q (ReplayFast.packedGroup 6 0xd3429384432abe15142a389fd0f22095c53a83d71e32364ca6f41b7a23650ec0ae41b3824a103401480eb0bee144c28e85b502ba54b4a1d81b30a8e095c0db8589215e1234500951129bd04962fb864d0c22184c0928513155d049614b81f3024a17dc32686132b0a10340148b8f1c263c0426e933709cd0a5e2fb864d0c26184414b41f38bee1934309861103e60a5e28b8aae83e704942fb864d0c2203ac32784c305f203d483a8e8b1002241a092c5f70c9a184c30885d5081a00a4b64825b29ad03ae09280eb0b62196488092a3039e440a092c40d01d617dc09286490052073c1e292a2824b09bc075861507620bfc8e2930b24a20a5c08a967281d717dc1a58341005203acac2864d0c22184c307812503e61fc428985a50a8a09bc1d4907105ee41b414289d283e707cc07585f70c9a0d341a582412ce622449ba935b04de13cc0ac41f381d61a842fb864d069a0d2c2d7818f0559049632780eb86960d34092824101d60dac09286430946176c1a5834d275a5afc12080eb00520ea46cb8f9703ee07cc28982f7058a54441bc854927750de62fb871f264e444425d436b8bee008c23c412581d60d342fb81250046192474680450a3a0ab63dc9300824b0d341a58125055a11f422a946d2b610ab607582f9069a0d041a5826f05ee29bc54482312aba537c21585a52096214a118c029008a3802092c26f0c860d2c01481cf0bb603ac1a081250a3a088c0bf848d046228cc3e482ad04b6413c416899e855b1acc35a879b045e41d41bc857c824b190c1a58029039e176c17c834d2ce656eca50923b0a4d03ae1a6834b28d2039407580c5087610fc1a5834d071a1b7431184b70b5e149c26e84f3261a1304af3836b0d6a1c144a482f70a7a1234034955d14d6548c010c021168a156c6604021ad72039c13481250fc2205447c82ad0e66008225bc0e5069616cc8e190a509ba0dacb3184c089470d2c237c029039d10fe1a58029069a17dc251846f090610fc27584d509ae0902251c34b069a001c243922d05f611f62438aed22563d449d6446f869600a42fb834d06822cc424686131d1a1a6c2fb86b5039e55f425384ab12521372224cdd11d3d10b63d583a9126d10ae92f8f40878b470c47a43838d221e8435842d19c2a3cbc9508ea4827b3fcc09e4175a7ca19c46f0855b1765046623681750c2a451c0ba861505f211b45f581190d0e585c6e6411985a20be408c80f51432046423684b8823305d423690c90bf2478c23682f90232097413984151b9904663d3817508da43242fc86b3070659d41e2811887071e9c0ba846d219217e4359958527ae04661c187790232215c83b915b0e3a02fa1c1c46d2b1215d422442d182ea18543ab846d2b0a43248a38beb0bf210b4474838305a210ac135825d088258647ec8a11089311bc2ab8cfc8883130c7ec8e8a885717e417c86ab08da027436895152c2a40846378e0e87071854b0b81050a9d0b46b7e822f0ef905d635982d100c200941c182d102ea11b42158e632762110425c88e0888310ac03087712016581417c82f7082a1104224847b07624f449ef944a88f70ea42dd444994324be2220c6132c0a096405892d90e1e37141d88deb06b110ae310877c87070b44236958505f21784b9681ce85a305d43d3846d2b0a0be42f08a7d2a6a00f4aac82d10bee073c3f888c31d7620ec26e8bce85a34d0402a82f914fa02742f0803d0daa26243be822f143252f20bac46d0d66112421582d10bf20e0c8f1844105f2018453e958508f61784b0287a71372149429584bf0ee2074c3f18987031a05d402a95d52901110621582d1070611b417c9605089211ec2fc80611a621e9c4dc850f08821e443b5847103a614ba220c50f035e1dd428a841103bd0b46236844908561e9c461876b088211b422487a711861dac3a3874908f610ac23682d1190e54d40f094f329d90b4617c80610a5e0b4453e8d31007e074c0c386ca88f71e9c2fb876911851126215846d18620b42220cf8909cd10ae215953524ee55a2215c2f908da4f54012809c87ff061c25b43b7834e1a4a0f8c0ed02361a9c1be84f703e2136411e43ab8f3e16642f2431d8e8e28b2187c7810f0a1ac2182cc99150e0c3a178d3092976458490c42a984f63bd2144c11504da0542142cbdb18e1090e1bb849929ae0eb41d790f312de3972109c2410add083e89188b91ffe09a482e82a926c5073e35a8c2280cf206c722404985d240b479a40258302061c1398087039e37c40eb83af00c610343d583ad04265444024852300ce00943599373228e478c2908613120e4ec4675402590aa148ca88810f05ee009410790cf27fa311c3dd8ce2841f148c0878521048635e471c820f2a120d9a121cc472d2a33d2033c2f7075e0eb414d83ab220101260c08187075e09cc04381cf1be210341099511021e075c03183ad05e20a240248fb90756019ca1a836c80cf15346798cf507de4cfa024c3af009206040c38273010e073c6f8840d042654441788289075a1eac17b806303ae0a142f08025060a3fac8fc815323be090c3a692250dae1a6ca2b8066860b4dec0448c470e5212048668e3a85e306041d78063081a0eb4b028feb12de28aa144c3af0302061c1398087039e37c420682132a22075c03182f70f560eb4178802505124b3c3be91f90a3e) (q (ReplayFast.packedGroup 6 0xbe435a86b30bc255f40b0846d184a05cc0309113090e05d426181b10cce0bdc28681cf020a486427381b30a2607f49dd86b50d6605cc0ba82f9004200740b080612226073c08292192afa178461281b10cce54520fec3230a62489c4cb8edf129e212c1a7802f2a76418c726843310d229b443581450c1640347aa41f390fa3d420e7c01d1e0906ce8f1937283630be488984dd09c23d4402b8055045e48620bac17502e606c4745801d004206cc78282930e9506ce0ba817303623a2c0b0801d00c2121c01091f702b906c60b0801d00c2190c6b082f90bc21ad4359957d02c23094333921d02ea00740b98021036206cca8b8e7129bd06ce4a783912a220d3c72681c7272a08d20d8c71d03620c249dd41b1aa2a14da0bac01d00c2008417c96fe82e700747c4416185f2008400e8dcc827b007418d41258d665182010c0870bc20074010813d024a078401e809914fa237498441258042193c09e80430042148c04385e1003a17dc35a86b32b0a193403081251186184c4ca8d3114fa1fc475d834509b904f62fb813d0042184c326413d803a018400e80210bee25440b0808714fa54d42f095850c9e50e409e4161810e55642c184f8827b17dc326861120ea56142b984bd1d162b42010c02104e6021c2f0801d0bee049484e87a900c23d5c3b4808b03c61bdc9bb827f280240c2092c5f7031a440c3648702804300740f08091090e1224045846d0042190c35980870bc21ad4783957d003a05349d785f704e60bdc7248c312e3e2074a9e95b7126e212c3e994810186221429393a309863c1479181251d8229b474b41259dea29b47538dad1d45008600e81e10122122404593af010e17842fb8e370046518413981df2a7a254c17d8a0b05e60af49c4401d803a0ebc01085f728c2008488181250042007404385e12bce1fc2092c0210c9e008400e8125075e440a092c0211cbe203c2fb801d00423a0c092845b0dfe008c72f87471d1a148c8b78f412622060cb8d4125803a17dc010808708760494881845b1d1a1d842734125875e0072075c7a30e6637d42db4021804a0076092840d005203ac01084c3003a1bdc09e82f9184a0f1428e80f5272904f609e85f71c6e007409286ff081a0ec4af39491133d04f62fb8e370042130c011801d0f52049437f840d082a0ec4af694612bce3a34a4887490a4608547f682dd2e35007620681b10042130c075801d05f203d49ca801d01d6008426181250c86103401485f70a3a145c09e90d902b329dc7a0413d8a3a007417c80eb0042130c07a840d069a0c34615401d8df20d3452380210986049420680290bee188c01190312bce184c0ac81730886145ca96801d027a05d40b08456827b09d4b70962502790076092903102e6145ca96844302b2184c2fb80210986008c1d486f9148e103401480eb0c4621940ba82f504ea0074adf841714ee57b49dd82852ce105d69f28a9b02ea17a42688a54803b09d420b8317003a3b920b9c5f70042130c0118e8d0249056601084c306d60492051c2971545008609280212062184c051840d02b2579c5f8843b0c2217dca3081f303660d040148e8d00d2444c20b9377082a05cc0bf84e72d5a162c56a845715364f9407d8a0c82e70f448e082fa804310340ac8341036604943218253005217dc48483d703fa09640f3831505620be4adf834d0646028c23680eb071a1b7431181cf0d6a41d42ed86670e0a12ac1d495b70a6210ec37f917109ba0314207858b0a2629e4246844d042e0ab4010964102e601dc55841739c1e37e4a7e8172855b3a7c71881c50866389c71a886b0d8e1dba010c02114d60fc414bc55b161d00862ad808900ee00841f88dd91b1626d46964217842e0a5c15683f118ae29aa156cb15163e462c545429796ca2a8c8c58bac842f085c5458aa3153a098c167421798b60a5c41b82ad042e1fcc81f888d116a4c1c5d68ba7059f1e7c2cb42ad962a46d458f42978ff61f949ae91e5163d094e01490cb039d07ce0d98159068210342fb861503e60b8c18a41f3824a028c21d850c836f0ea473e41b382b2028c0d995e705ee0be43558653075204940db834d081a03ac311843b0dfe07cc2ee825324e65b6a129c29704a617242739511025629ac2ad8d0319c226d46604253852e094c70380c51c1a043c7e78209256637fa14bc1c51d3e37449bf855b00ee0222129ce0714d6043c2ad884f1a0507ceaf387ab05f20ea4a8c842d15364e1c9dd917100ee1d8470341b7836605641a080a3024a1034075838d0752579c17b81b705f21aac19186ff1fee177412981f31671094e591825315162a3c5518a9114722a52129c1030552094c5ad8b2917162d945dc80cf14fd094e3cf8627018a5c44087894723562d2a0f9cb7b175a2d445d58b5f059e2e120dbc1b302b2579c3d583a9081a4e1c4cf41b3882e056409280a3069a103401485f708761be437f8c250bce57b418b85a10a4e15e426e4159814610340ac81b1a2064a8c880846e82b3049421d840d005203ac2fb85ad0f5242948e18be91942598ca5b86130c2a0ec41c591f704a6096c0d8815928d6139a051c0a3081a03ac07a8f8e814706cc30985f7014506ce0d986ff02ba47dc1d841b381d6068c0db851b0a2e06cc092840d091a172472741b78366291c07581a3024a103401485f7036e) (ReplayFast.packedGroup 6 0x3d0c302804100b2007c0de809908da3c1439880011e7e00143f688f30a2e3d1451e85bd0a22126c21d920b1e8100160208059013211b400f81bd2a6a3d0c7828731010e20e47528f2f0c0a000479f8005040a144421d80f5041501b602c88390082007c04c846d037a54d47a18f2f0c0a3a9478a806d1e0a1cc40558f3f000314cc84188a1114e182c3f7800108a502ae2af85171f3d01b602c88390082007c35480872a6a3d0c7978605084201b40ec8a631dea27dc2f5865702860ed4403932d0d724e6c79f405d9e460044019806b2a6a3d0c41c8f2f1dde3b34206805d1dea388c79f953507160de47a1405d907248b44e4806b2a6a3cbc020805d037a105c6d580f71e2a0ea41a0815b01563d143bb955d0ebe0a5a02ec83900d654d47978ea500ba20e479780f78e2a3d0c1c8837906da17ec3678f3f0c623d7438185330fee359a02ecf152a6a3d0c23a83411e8a1ca4858817100ba3cfa035d53500d63bbc206806b06463a940209535107241acb8d85fb0d9e3d7407b8417003e105402a82dc81ef1b3c7ae8f431e5e11d47668323037a076407b89a3295602347dd40f79e2a0b6409f815f27e63cfc1728bb11dc6557443f86570fde209441082b507c205b2035cea500820b6403a8059003e021c0358f152e360cc40368f0480d70b6403a804100b2007c04c80f70646103403540f7ad5e113ca0940d799364df205ec40d2e3501b61b4844f111d01ae423895880673c8c1eb80111e46103405e806d1e7e01ac70a80211e8a3c543af906b0be217e417b864b0c925184308803301ee374a05ec06d1e7e01ac0108ea50c2e01e405e97110a22084a05ec33d1dea050c154802100f239841918f450be2385416c92771e5e1084028830d1dc6118c766860d02721fac486406d80d6008427e840d1e8a38541168f1480d7385430b82d929ce0b8c771806d00d602f479f81cf0646035c82682db078a130c26d84d71e82251479b40d7a82617ec28e8f410262182479b406b9dc609e47528e612a2a0adc05388230fb202f479f8425028a1ef4035805101ae3cbc105904d0a3a504a05ec3230db2145ca09406da9ce0b8c77182791c2a3a9430b82d9039e083473082b7014e208c3f682991e7e02f4036813f02863bd463c85110b0901b63f6806d0f7902f6a738e1508423cbc82685111dea082c0e28de480db01b405e816a85331fb470a8425028a1ef40368000841b3b8c7a185eb041a136c26b8f411e6e22bc35e88d90a861034863420d9e86539c7528617081a3c5412185fb0a3a0f147a08517209a3ee41068f3f1dea0d7479942439e2a385475281c51e8a08b4394817100b9073e1718d68826304c4249833a8273050c360830b0f5903de20b8415079a0b941d4808c80233c8c00880f700820c5ca9a81388303118c09cc40d1ddd03de310801081834f8c0108f44817b1444105405d8a223d02008c09f1e460c6c0c083d700220174a73843b017a579c17d82c9267a04e205ec4830bf2008432180f72aa202f42f381b32d7502f601080f7239a105c83585db0cca41d405e835900f20ea425780ab2e223e6410940bdac72085202ec3d706ee105420b8345093202f2008c0c129ce4e1406094e7039e017400892da80bb0f5c06094e706ee073c12995a5013e112ca3482430a2e1474a1f8e4f09c64a7492c930d00ba0eb458d4253ae6631c420b879684870f5c0e780c129ce0ddcad2809f287e105420b8242839f0f5c06094e700360a641ba8415241d030601085f91e2a073c00980b50182112c271851104a608b47a243d79f124f8a0c0c31b03020f5c01093e287af53cc8298f151c2a3d143af85f106b641ac1168dd3006508b675288791e7d060618d8f230302008478a83d7045a1d7c7a2422d83020084835955d085601e420a8417075e0ea414b8f150eee4394920822c88570084aae8cd7085a4734215442d8c961c5473f82148857046466443d79e2a00848358f450ebe17c41eb80339d4a00cc77a43d79c4a293c71443c589261eca1a2c36f082a105c87941818302539c829849306ee105424c94d686373c8c1a2831a87773bbc30c8059003d0c6e18d955d07760606043818105f50eee02095351072007c14f8057002e4eec2a592df05f50c6ea9a831b1ddd0d161a28f2287233d1483592748717145c1ac437986da145c3948f44868b54d404f834505f20de49338e4906d10de617c8eef14ca0dae3d5949b0d6d0d16a9a831b1dde0d1473f829e868b005c17d431b80820c5e93380591c92007a18ac34905110c360538d73056d0bfe17f840d2e1d0bfe206841518aa01dc03d8b5b19ea0ebc1d68cd72a5600744b7806318aa01dc5ad83ad075e3a0c8df42cfa286480c89142c38776264c66a88ff05863392156c5130a91080e01f809900b2074c0438a7d1a62061c2f082ad07f61ea410185a30e8e0bec3ba851b13b21d3c7dd42ad83a6075c84e42039a6244ec53e8202852f344c2ad8b5a85270454a35428585ce0f3213fce0d1bf20cdc70e4253924a390a10bc029008e1464b4b854928424caa0fec2410322177a0e7d585059106ceaae933d2e2105d63a395c682c3006c009801e827b0114079402182c2008400e85f728c21924af38e3700c23e2409e8613000e444c011922d2d5a20c401e826f07e634fa0b9c323277d0586010801d0bee))))) (q (q (q (ReplayFast.packedGroup 6 0x247211cc6232ba508ae36686231e8200ec2f5843710de220c43a87ef099a1aac7af87f70e060c8c1158f15218e294c33e85bf0ab618da115c84b06963bd45368f0483db3d040e485170c463d0417c855d1e6e132432a842f000206842f586ab1e7e07b446692ad123a3cbcb2b8ecc83db1584312928509423b8c050836a839306842f582f90d563d140f68f230aba072479b41ed9e8a058c01d95430b86195c191906b28260c7c77141c98eba195426495430cfa000446d87bf0e5216e20d0c1a1090238520d0d56d08da3ad20a1cc850a3a0d6c7cf405380a65504066c42f05f20332029c0531e45033642988a30999025e1c681e103921cc45ac4053871a10bc311811d0a4601b47c58d1280830184019c0332a6a0104029803f13d64eca029c09700a60be4019804108da02740de958514fa54d460f8f2300420bdc73080cd1d4a1aac7a281850e0e3c547bf81431dc63bd41df82cc819b00cc17c804108da34c401083232d5e41aca099653178241d204bc033008211b4ac282f914fa0bdc164951480a700cca9a9394808300cca9a8f230042079417b86ab1cc23d149ca8ced10e221bc4788883120a238c7718f15081a3c1417c872d1baa3bd435986b5077e04cc16280b90822444c8168f7680673d0c02082f70f561adc34482f9004a0274236907310be01a43558e610bd6025c0198ab500a600e406682788067027401990c2812f17ac02082f70f561adc34b868905f20094889836b013a11b48398415081a217c03486ab1cc252cc02980011e2a3a942178209021e10dc487823910ea08ac22087db1dc1014e61f89a9156a2cac62596b904ca32ec50187dd208a223484882df09de24740d0865d00a623340f687c080834b7c17b82f90bc21aac129846d05163c8c0008041111e0a34a8a8f431e0a3b34aa882770c0e17ac14c805b012e0a6c31c872b1e8a145c2fd82c319210a6e17c809705ee5454aa88e612e2223343df86252e1a3cdc49984230caa4b344ab88c109d251bc97983bf035e0ab4a854299aada3d0a146c25305160a3423692df21b90a3641c8f228517094c2178fc708da38fcae942539cc2094c26782530516130c0008f2305f2398441c8b2d01125c94137869f1f160044b04428bae1a3982129c2f70d563984129828b2e223d0caa8818108c63b3413b86071ef63c8c4998f370bd6108c32a891d119a202435c92df05f2318c1b58f5f087a29f2145d2df2a961aac14580390be610d443788831e863c1434088430d0616fc79b8757231218dc84481811dde1cac93391671e8a5254880428b8d563c8c0008f430bd60a2c46d87bf255a20e4797428b97ea0a1eaa88f3684f317ac0008f2300ea04742428683139e3cba129c2f70d563984129803904f1094e129827980023b8c7a1863b0bfe181c8b38ecc84a717cc21a886f11062414771423b832a0182116cacf19d601ec6244217882655f210ac42f0001066e2d496ab03ee066c137823a841b39241e5420b800202220fec2d11e09073e57592ef02f506de14383251d3a0cac775419d87de3ab20cdc42f00e905c60cd819d0f7905b673084d11e8105ae7918f151e8a214c390889882bf542c3af83fc82b7414c77741598b4244da001cd770005053e3aa84f1078e0d6209cd24b1c1504c63178633011101b6791801100d9047609880111e46148c031c063023904c628f8f2280eb0044791800100e903de09b84f4815755741469710813f55749c9971080eb0224291851f0a321df49f595252cf6061c93b8fcb0aae56b2031c763131d015e30f8bea808f29dc21d8c1a80230004791801105761ca4044402980b644a2008cf931e8500067918001002210340008f230066004401480470bf2119403190c8808f00cc0088047036e1192023c0110066007402386150d0e015c4b7851927c2085202bc15306de4ca448b826f0a7500a60008f230066004400e80471e2a00a47a285190ebe015c036851f00ea37bc0cb896f029e2ddc04f84830876151c6ac8d6b106617a204fc5591a9901d600e806d008e045403a8bc9060a58e410b4075822a147ca9a8483082a07f202bc0330022007402b806d8a3e1df202bc03300223c543af80290a3200742fc8417004a0eb493b946123be59ec4b7805586da15446b54029831a004401980470a3e064c00e877d00f25c449d59277005217e421d806d13fa0562019c011013e00cc41c81d7081a0a7c00b8047003e006c02a8057008e233cb888a43277501b6b8893ba8067004416b801129ce00cc035c153067e0dbc96585d505360bac20b8fe480670044a7383dd00d6148c019406baaba5c441a98288806738547a18f4507ba25bca7385eb1dea542c3af803300d63b8c32b884511b223bc33f86310dd901ae26182e32d9e0ddc79b84cb1cc2017605a825280671d7c77a82a907ba219c77182e32b4a153479780510c0a17b4329865505163cdc94e857f2d9a0ecc7a084e91d660fd422840119f124f8c7778ec30022148c0c68f9e80233e249f180471dde016404c8ec3030e074c019825917d60ba496085d50c3a0eec91c93150a32148c28f843b24b20042019cf8927c6011c777805901323b0c0c3809f108227dc291851f087600467c585051e810016b428e328003004416c80751e4600cc035805d05c60ba4771806d081a3a9441c8f2f2a6a) (ReplayFast.packedGroup 6 0x20406680c50196001487680c1159200f41ad82332b3617248e789d4800b02040378067000a01b2066c081008201bc033806d00660304002c025082a0012065c0670b16020413491a311723ffc3cf804100da189c094810100d201dc060802516cd030678a875f01810206033858b0102032c06282f915b60bdc66180e70c55032e17c80670b16020456d804100da00042178e610066033417f807718622d6a020c0670b16020417c82f7081a032c56d8cc3020201042c580c501ce189a065c06f00ce103478283dd00420be406580df018a08dc08782191d1241f456583f71591037e20680408197019c2c5879f081a09a48d188b91ffe010417b80670b160be406289c70c4e1b0c07d95aa80cf01bc01082f90bc2032c03480670102402408c874713ce5854677858d0b2208b44cc810e80cf032c034806700da0004217806f00420be456d807b047633d2065c06700de008406580df0efa009414b40df881a032e03780cd00ce0084065877d18620a5a066c0331c29032e033806d000210bc037802105f20334b5780df01ea101c0658cd681bf01b4000842f05f2178426e80b71c2a00f40bb9218819b0be497686f50f6d019e036800100de008417c8063019a037c033803304e604847ab9450824310bc29740df80de008414a8062819b01bc010806300da025c20680c10eba3d0204bc1f3006501b60378021012e01b406689a905f22ad44d286b50d56037c1098121081a3104202957107ee315408791ab188901b6036811d18a90486109840d2d5d037e03780971e4654d40108079188200840308621051241aa066c06f012e04ac79195232a6a00948c9409780de0084044855b1656009404b812b1e0a032c0c391bb1881025e04487a305f22ad417b8c3f020210bc04b8c4901be241c04dc0c50c4d025e03782f90112156c5958025186210bc35a802109ce137405b92ed2d5e0184620957126f9020603787a70eae0be42f080210d66046417b92cf01025a3c0878263012e190c3228f8913ce47348838f230822101478293bf140a1f4ca9486690ca6271c01993950f5e385204bc2f90d56311c65b8cf32b0a2b3400087a3058e04042db862711723ffc096898d1dc5020620a8025081a0be4757877d239a0204b0a8e14800b0204000842f081a008417c8005032a585204acf450ebe3c52040c2f900661d84111817e80df000c7a14053844e086c0bf400b80162c2a028c5e10b0e457c984403b8e6e5aba005c187182a04d490c4003801600cc70a8481000600ec0088ea500023c8c0058e610066385401882f70bd61aac037816d2e1a025c28888cd1e7e10940a295511dc65764028804f00a501be001803b00223a94000800b1cc200cc70a803105ee17ac3558097119a235c46886251106241477184632aa23b3479b8277009e020403793231c0a108c0548655093e003c0918121033e1a540a080948077000c00580331c2a398435584cf08fe21ec4c68ecd08c63b8a001c00b1cc2188c0198e15006217ac35597111e2a00ec75282090136133c0c2847f2c5221ec0018f450d0221d476685bf1ef64f8c03b889528b207b479f409b801600cc70a8481013502b61438ee2813700047918f1505ee17ac355809711a2220c04d90c70ebe14747a2409b9e2a002c730803b1d4a0824b8880331c2a00c42f586ab0d0605b4288851d013500ee005803b272a147c0b6403b80165c4417b85eb0d5600ec0008075023a11b434188db0f7e025e956891d00a73cbc8298ecc80773c5400597111cc200cc70a85eb0d5611fc458886f1106238c3418f450a42431a005c6230d5606840058ea500763c1404b80f71dc6195c056955d00a502b604b86230342002c752803b1e0a26ec0088323069e0d0c0668f452a16576a04bc6230342002c75280610077010caa582f9022a0a2418a90ad01ea4c248e7834d1e2a0f647a98eaf232a12ca005c1a10c460be435581630392025c0a18f230076002c26184d91e6e195434081fd1c2a08e405641fd99363adc1b5955c80170be431181630392025c0a18f230bd6364407a93a3040a002a056c6231c2a0be40b181c9012e050c791803b083e068406285eb0d563b34a738277009e02040379323123a381443d819f05b239ac46a88532aa205043de80ad1dc5002e70a81631356002c4db8f3f29ce41ac0f6c3a52e35050e64284db0a3a36448358242812f07240b1862305f2025c0a18f22812f025c3118f05039206842f586ab007607b4261962910da1efc13c41ed885e00f40d082f90d5622ac9d1939310a61c8404f8680812f188c78293e3012e3c8c0f684c310a61eac7e240978392058c17c8045190a136c04f809683db385435581a102c6185c2f581c31c0a3b348cc89711e5d07260b181a10bd61aac7a081c90dba07b4791803b086e21d443687d50f7e08ac7828253051603044b881fc85171aac31185eb034207b4791803b086e21b43df822b1e0a09e635282538c46094a115c623045607b479184cd2a960be413c8e15193636443b084dd1fea105caa342798c461aac43d8ecd0473574c311954b05f21a6434e9465068a103450b8ee31dea0f546088f14845706847a081ed1e4600ec2f5843710de220c43687bf099a0724355822b0b9608e434e94651dc64ae40d9840d0c4617ac3558f0500c23b2c129cecd1dce)) (q (ReplayFast.packedGroup 6 0x220217bc0cd194102ee06680ba85eb005c6d542ed802e29e216fc017293d0b6e00b8d30839703340e542d7802e36a2168c0cd1af90b3600b8dcc843f005c10f42c9802e3b5a163c01715cd0b1600b8a82858703342c342bb819a587a15bc01721850ad600b82ec8563005ca6e42ad819a5332154c0cd21290a7600b93448537005c6f84299819a37da14ac0cd1bd90a3600b8a6e8517005c9844287802e429a13cc01714f909de00b8a9a84eb005c8e74253802e20aa121c017272508ee00b917e8473005cb0a4233802e0cba116c0cd140108ae06689ec8453005c95d4227802e44ea10dc0172aa5086600b93b8842703344ec420d819a261a104c0cd23e107f600b90ac83e7033449741ed819a248a079c01701e503be00b80ee81eb005c07a41c9802e0bea0d9c017153d06c600b8ade8343005c577419f802e2b820cdc017152500b6066802c832b005c55b4185802e2ae20c0c01715b505b600b8ac882d3005c547415f802e2b620adc0171529051600b8adc8287005c5514141802e2bea09ec017157504de00b8a96826b005c581412f802e2b92096c01715d5048e00b8a8c8243005c57c411f802e2b8a08cc0171551044600b8aa08217005c5624109802e2c3a083c0171515041600b8af281f7005c58640f7802e2aca073c0171611037e00b8ae881a3005c54e40cd802e1782065c5a509e502769b486611f09001e003809c8183172403040ad8656382204bc4dd0782139a04acdbb0ab62e5a043c6cf0a820eb4a558d31237d012e04a804b012e30749e080ad19e203040438d4907d63c62060c0ad00960304aa28097015a03040838af71d0225fc5c98cf1012a4f0460e804b1a920fac0b4841b1cf503066788097183a36e41f880ad012a4f040258f18810f0ebc04340ad812e032c57b8e8102f602b46a480cb15ee02546d88097183a0f749b087f91ffe47946d287f31152216404393c1009603046dc8be91b1a1cfc8cf8a7f0ada405c8ba82b11a4a35ec17e8497075a21dc20e40c1815a352404a8db1012e30741ee93610ff624449e08739140e36da056c08704e606341d78fdf1bb9025e02580971b3e021c6788f61080e3e5204bc26f0096296c04b8db9080e2fa4a138cb90e8a37b40438745030e254c73f85d728d215dc40f80ed1c2d025e52d826f0096021c0c389530f96363404b8d49150a0ebc0a6409783be0eb4975407fa3e610047b3877c8097012c04a8db100fe36e439c879f0b162bdc13480971b3e0304afa856b1b4a125c42b8d25020202b2060c269049602b61d580d302f5025e2d78c1d15ee01fc0568db880ff01fc2d88c1d0b5a367c08f80d101ea398204ac07f012a36e407380c1019a037c6d29223081a025c60e40e7812a368a06fc0951b7201fc08f80ad183a025c0668e6113120182066c07f012a36e40568c1d018a066a060c5a1012a36e403f8a5914ba260489e8c1d076e363204ac07f023e16ac10e8d4901823a0406680df04ae09447309451012a3c1206fc40d018103362d1877f0a063772060c7470b46203a056c1a702f5025e50a8087a7922e4a03fcaf70097001c2a08060806b10ecb564017809600042178017000e385401a807f272a021c00e8f4505ea15042068097015a11b444c8f14810f012c03f800722b2539c0258001085e005c003827505ea15047e88d2a80ff012c000842f002e001c03f80c129cd01fe0658017003a012c00082f90c9e11b40438ea5000e385408f906b00fd021e00b804b05f2193c236801d1e8a00040038e15006a0c54066833f1e2a0c8c0af404b802e001c70a808704ea0bd420681090096044482b8a571d4a55740e28b2a815b195432b80ac819b0a2400b40cb881a005a04ad1bb02ae256200bc061000f005c2a08095019a032c17a8017000e021c0ad95248197001c0348fc7245a032c6ed8eee812b037c04a800705ea499c07381311e85039e00380691dde032a06fc017010e0a74a5240cd885e005c04380012a49032e0658e15002e150478280870ca1032e0658e15002e0ea404a8c472a1a5cc2065c0cd0c42032a066c0cb010e005c09b85410452317ca9f8c470076256479695148197385400b81370215030617a80c0812b0be40bd80e3012a025e04b8001085e0bd4b88813727c6539c060d6790a81025e17a82f92bce06ca04ac40d10a20be40bd840d01c64f8c0c087e88103555c24a4079822a227a037c03f026e002c7da801f030e07340e98df080db3f44097405d85c60ddc02e40679a06156c5a84033877e1c6a012c1d308e1001620b83af075a3f92001c0031e86019c019800505f20084036955d015602d48358025085e04f403c800109b629a40318c6a804b0bdc012800500da008401982f9015655740d995510ca65614236885303ca3c8c30b86ab086a21bc44180950cf90096002806d2aba019c01995351b220bdcaa88025036101b6206803280cf00cc42f80048067000c7a180331e0a00847a2872d011101069a4806080670014019951500820be4030803d012e4ee44ed800500663c14020806f00423d14a8a8001085e0184396877b08da025c35a86b30be65abc75289211b9e0db48db813f041900ce02082f90bc20184019803d012e03dc05a86d514a2077a020c0031e8601840028c312aba5c4417c840f020a3c12002c2f900de008403680670082) (q (ReplayFast.packedGroup 6 0x426c008800b1e8a04fc4c8401180163a947a28fa110e223c4a93842f027e3d0c01d85c10b7a1d743af8f411e2a103411b85c90f1e3bbc7249058801700a47a88011085e00a4047800b1e7e3d142fa805900b6014c7668f2f29262ec42618ef2811f11b41da93b28053002c79f8011085e00f40de81d703a6073440194a1098600a49d989eb213500a67a28f050e5a1afc2fa843110e223c445286f1210610640148f2e8017014c15c815500a63d1400885f5085e5b7428a800b1e0a23dc19f834909ba130c77a8f15045a023c02d88f327664cd2005c32300223d14396800b1e8211b4266875d16265882029c18700a500467a28f230002047400880752a6a121451a8f431e5e1ca431e88d311e216f419190ed03ae0eaa0c5c00101c505060a085ef1d4a3e8443888f110da1efc3938335255e1cacad14141827e3d0a075c5af0a4d03260a186730365029e0418673009502560d0807b18d5020e6dd80a7157e02543e385031b6a020c22c8c20814f36ec6bf80a71afe36ec0a0804b04d232342ad86310e4a2e5c6948abf019201a44d98da70d4e046c27c814104d22afc0d78d7f0e123ad410d8839031603ac6da8083184250a43a840eb8712140c36e85270b1603aa064c1af0282012c8548c21010636d4147844d1f720324af98da68193198c23081af04e63c0c907820c814f0e5c646408380961e940a085912c3622d445c903f1ffe33d4067914f1fde400c1f5816300d235341c58b9703b636ec0d78abe809b1e94b0d88b91ffe22cc42c9045117e07ac2c882690d2224c408083a505c2419c4818a4123424bdc0268607014e03242f5808300610a5607680e5069d04c61d7873c817704c407140398b5a168c05d85b10a3a194c96b875701ea0a547308f230072133c18542958ee6544205dc6fb0ece1db437b8295141202ea001c003078d0dae001836a87eb000c1fa404b8006012a0e7c003039d0d4e00183528407000c10140238006008a071c00301c503a600180e882f7000c0bd42478006091a24fc00318b912760018dc88937000c76e449980063a3a182c00306090be600182f8891b000c3794489800631b2241c003107d091600182448903000c24e447f8006287223ec0031d05094e001825288f7000caf342ef80060bba23cc00327c911c60018dc68367000c0d9446f80063012235c0031a7911960018b8688c7000c68e445b8006357a22bc0031751114e0018bba88a3000c6ca444f8006361a096c0030259112e0018b728883000c5d7443f80062df221ec003164903ee00180fa8873000c6ba443780062ed2219c00312d510b6001896c8857000c6c44425800630ea211c003187110860018d54883b000c5de441b8006377a207c0031ad910066a6843b1ab10e0696787a9075a560a17ac03d11ee088c17a430b8be6222c21c43079e2a1d7c79542cf8ebe439a164c59b0e310ae60e981cd05350adea2a847a8127024c17942b586920a4a13cc2b51fa20e04a454243a82e0ada113c05905c6118c96d89e502c1011e023846d248906d69be8e6082e3011412140dd8646102a012c0251c920b32012c2cd01ba06e4164871d030e0094001864f1cc24f8c18540dd971e09cc80c80f9007e09e404c822712fa27a40da86d31bad020eafb87c1242a05c440840318cae029c01880830a021f343e886bd1012037418382b881370b3c24b809b14450c360818626837f06fc9b540c78b3a448c45a88df207e22cc42c88bf0f3e494c0f4960d0e76218c06387650d821cbc1d287c101fe0c321fec0f51cc10fd600e802303c10fc638685b6854306b44af4247848e0a821c3c78b070d0f9e08a86008793061c1e441c980060722136c18704d903c608a80f087c31e544a643d7830e1b8213ec5cd04f90f561f28bf6870f1e4c1c343cd853208ba1e3cbbd07ce2e1a02fc49500bd0f162c8914e878318c4b3f43bf88260eee17580e086bf03d41af43b7804212521dac05b2b5d0d7e1038e608407080c00342d79b4233cc06981208497246c125862684670b5c6794149add220d209fc0212a6a000c0118149027e0c8ca09871528850526001835e827f54d4791813f03ca000c01184c32a4e2f0c435860b1e8a3a949d98f2f04660524298900d1d9908cea9a8f23027e079400180230986549c5e1887111e221ac3058f451d4a4ecc79781491d9a4034a218f452a163bd42aa86f0829354d47918e4b21f63bd41ae8232827f54d47918f052a4e5abc001802309863d1475281c713f60ed4396813f21f2052435c853113410ed623683b38006193a1d5c96f20d6054c14943a582021ffa1c8d59526f9007e01f801e8717323403b81408713140c14788390a550de6a7394ee8127024c93c4377a6da32d21b5d71b2aba3cf4666817b059e05b2066c0cd2ad5005e00b8a6a86d3005c9cf4079802e01e20e7c017039d014600b805086a7005c23540ab802e02aa04fc017013d028e00b80a2869f033447d434b802e4f6a1a1c0cd07110bc600b82f0867b005c4d741e3819a078a196c0cd065905de0668176831303340c4433b802e30a2198c0170a690cbe00b855c864b033458e431f819a202a103c017040d0c6e00b8a0a81e3005c078400b802e002a18bc0cd1e490c2e00b8b2c860b005c69342ff819a38f217ec0cd24d90066066801885f7033425542f9802e) (ReplayFast.packedGroup 6 0x37c0288b49199d04060288b4681bf014408795d10b3616446688051199601443d489b90df6333c18b8a1281430144515409b82f601460e48051025a09a404d845b01420db43d185570096156c22580df11723ffc82e91e500d20f0c0e740df80a204b413480df0b6e162c374846f034e586c21c893d081d0286028824481370db4028809b204e091204dc0510aae012a028c0a100d2026c06f80510cea438ca728a1908760eda050c09b01be01441b6867521c62dbc2ad94e51432066c010826912c2066c226845523922db204dc0a10136275c0288101018a5cf419e410181be0144050809b1cc20a2c14e81010b5a2864010843b038e4652080c28b01be39740d785ad1432470c83f851b04e64d040ee40a186be026e33a809b00a2275c6a180df0b621ba204dc18701be01441b685b31aa259cc8e1809b1cba086c75a854a8137037c02885b30dd1014602889d70939014633981a1290e01442d780df0dd20ae204ac1030f4a026a02ac0292849014611f80cf230a01440508d710b224db48018d21012a020c8138054814301448c284a5014205646a040a180a246148c691491a4101468c28a29144a033c3d284c301be358c3478373020647943e781bf23b2125c313866f0cd612743ee87e70c4611342c58591111a10046b881491446124489b803d26fa350402880a107ca1cd41b08eed0d8a1e2206fc3dd02320814080867301be0684205914f0b16191c2c88d71227a44dc6b1849706e5037e209812f01be05140bb811f094a25dc2d395c125b905de1fd81450362040408c820505620aaa0a2c0df02320f74080914f0b36162c067812f040a1034030814503fe06d20a2cc69046d037e09783fb02021e9408c8263082210341ee80df019e453c2c88d3b03d2463468d811b028a1f7c81f821102c60db42ad855116e235940a6881c828b033c086812881bf0f740d880df03d21cfcb0d8a0f1166125c42c919710ae0512097c10102320f740bb812f0d1e067c06f81950b220c0c97e419f819e453c3e7859106063192097c12f078a35720bbc3fb023205dc06280cf01aa0cc409781b10b4e07bc1b681450aae53d4159819e82ef05dc0e481ef8826040433a811f12ee0664163417782320f74080914f0b360db43a384130b161dd41fd840d02ee07bc3e787311e0907be69c918d1a3105de1b68551081a01840bb8d4f1ab606662b386fb062d05de034836d02aa3c12080c11904c6081420983dd025a073c0bb845b034e04048f2843908c61f7c1fd903f08d608b48a287470b1606642b38774820304b40808205039e098c0d391a908721f741fd83d508d505de08c8205039e04b41318413081a0724353806100d205dc0d3812908721f7c1fd9663207e11ac8a281998e8e166c2109151062e09120bbc40d00c201a408c8205039e04b413183dd081e07ac2c8901c823310340cc811908de5a3c21c867b084207248a48119081a11bcb478439081e038c1fc846b0e7619ec210879f049e066420681ef02ee072208cc40d0ce60a3c08c968f03410a3e339840d05765a3c635867305761034b4782d9057206640e483f908220a3a16cc40d049e19cc15d968f07f235040e487a5033235c40f7873f093605de16c80ed02ed0aee3398199081a0f7460483fb17f20aec601830117e60b84353839100c10b8612782bb07ba19cc60483fb17f2300c1808bf3178a0d7c39f81ef0f4a066416cc8570002125c25484a7085e15ac2c59124857719cc604835f0e8e066420984a512ee169cae08580851f046c0fb902d0d09093e2068269049d06662068199049f04b408c968f0ce606820ccc199049e11bc5ff867503460a3c2d3823e851f0a3c237867503461044206836d0aae2fec1b6837f0ab62c5c51181af03c50a3e23787a5020619d40d180c523ca1f3c33981bf23b2188c604844d17f605d49be82df0921093e206968f051e0aec147840d2d1e093c062849b03ee1034b4785a922a619cc15cc9e316ed093e147840d2d1e479433987e511d6093c635428f83ee1034b478411087219ec210919102ee1034b4784390cf610842d481f722a6112c2ac917300950666134840d07ba0a3c0cc968f057211ac22d840f08721cec0f781030f3e493c2c788b30c4e0b4c91442b985720aee3398d6285730aec15c86731ae10aee3d2826911761f9444985b723ca41749b591430b1629c40628477092e288c6a342b982061a3c3d2826910c223ac33986b1144a28a46a0866f0cd607bc39f917d202e232416986c50c0606fc8e985c70e4614e41b1871283330a3c208840d08de2ffc6018bf903de2f140cc88eb049f44e41b64199820609a43f2824f23d241740cc8b19162d0a3e1fc83fb08de08fe3398c08846f119c1dc94e4845b073c2379361081d086e85583c321c5082e6fe916d02ae42f205dc6350175071e26e822d09cd05067a18f052376082c7c58a351e0a11b41b6835b07ba3c8c7528f45028243dca7186ad0d5e071c3ae87590d76301c89783a684173e2c217820a83b74164724934882ab1cc432f411d89164164b84408f88560e5422940538f96422201cc2d9039100a6203954d0b56101cb47826f007224e48528011125a0cbc0768115012e5af415d4011880e470c85285ab0f5209bc51380bf047d002e008800b027e3d0c7a2872904150046005813f085e)))) (q (q (ReplayFast.packedGroup 6 0x17c0dc8b8f2abe125202fc0d7053a4d4c1e9833b00da017a01dc40d000a00ec01883a9005e035c0e4808507b21e443c982f31f7255744ba90dc810b00bc14e828b000a00ec01883a9082a09740dd841703920d6419d948d050900ee1918a1f07620dc44df4005805e035c14e83af04e60eb413680310076103450f86d72e66001201dc3af075a09ccb6383af006209b405e402f80a609bc1fc8385022a00bc01d8031010a0eb420b806d2e66019406c8827079a2074531801d2c0e22b450d848901d213143188470810b00ec018802f016a04541c283f904de05fc1d88065045e02341ba81b903da287c076801d02ba5464042801080cb0b940e4403b805e072417283850b5e00bc137806d070a08bc1d7817f022a0fe40b8803b06b2017e00e849527fa0de201dc229075e0ea414681bb02e2105c0e4828506825232017c26f00760ebc1fc83a903920e140bf89d306820c4c9198793236200bc11782f31fa2421c9f085111faa55749d5402f8236268c9cb802f008a55740b5846d275500ee08a803100be008401d405f870a0fe4919878b039209bc3c989d305ba046c8d8939700a6072408981170062045401d811504de581c88080650b5e144c1d682f50f8e072c02f8492810b286ca7b8cdb015a37e2032d4ab0b5e08a202ac33306b600c2029c3fb0e920da44074051a9ce5574095402994ce00c2004c011046a00a42d78009018a0144001802d00a61f3c59c867300022eb421785ab012e509a029c011046a16bc0148009018a000c0298b390c622eaa029c003002208d401681030d1e47940df87dd08ea2234276849709ba10bc21d800116690146001802d16a22cac0df87cf0c66000422686231e422d32014c011046a48c42d7826f001203940e4922d0236215c032889b00a6198a004c011046a16bc1379173100a47fc273842f00ea51a4206840300625abc61b89588007004411a817b00a210dc004843d0b5e00b41348029083a1e7c2c7924f116a237c02a8fa9083a0fb400184fb0061015639c83dd08061d9401886e708a500a6008817b00a210dc004843d080e05ec008823500a210dc004843d0b5e01fc232800f1972470c01084530aa23c6c2208247087600a414a9248801f0f741ef95450061002601680cf03d6164400484570206488c8bd808508390026274802d019e16440f58269086610b411a81a7083a16b40428be926c245ec817901d08ca1fcc07e80ff0012218439f901722fa22a44b980af0ad222240a5800e80a3004411a805100aa0a7404a8509049a1294222844705590256008823500a2015421e80c50b4200b422b9223083a1d1c18e87a917d2203c018815112ee1034b36895880ab07dc076820908f1014600882350b42139c217818a8023014402a841d0022166c2c6843d0b5610da008c05100aa10740bd84c3012a16c403f846504de1024b47840712720044018954d0e8a0f7c4958f91051a0454118409580a2015420e802d02f6034c261843d01ea021404a8e7b08a6168c3d182cb086d0256028817b005a015420e826901a60fec206846503d2043480e408587d60f94018828108c90156028867b02f50146016805501a602140288095005a015406985ab16b22cac5aa8557174a2d345a893bb0052562a04ac02d00aa034c4a1894700a209a43d28b450ce22d6c20385ab16aa16347f483f11695015633a8055010b19c45ad405580aa2d342ab8b5880ab01443d2802d00aa00a45aa858d26da189c5a2810310ae2d42028c02d09861f141fe402d805a041c028823502d203d406a8e6080a305a4016810700a203440f581b304c61e942c8961b0ce622cc45a814310b240fc2d68be902b61cfc1f2914505a60ef2028c16903660144339814280a3087404d81430b4601440d98169005a04442ab8137087619bc0ba84c3012a593c8bb85270e9e07ec010946b032e00fca9d950f085213fc04240958a0609da016c095022206cc0168631024500b6203954d004216c403f815b005a00c478d83df02d1026e3ab8094805b01440168095819205a2016c40304de56342d994272d1e1ea437e834d00fe470c0be8241031e07cc0e4809d01ca207c0164051836608d433a8168809f0fbc78d404d8b5a286437d82f6805700ac0b2899c8057448c45a903f04d2031c0b3802a806301445a3805106da410c0188051009a334406f816d0136013c05085a5093602548a48ccc809f0144018804d19a20db40b6809b01be448c45c88e70f4a043c6208631227233348a4849b040e03d42d187a90e8e092c749877502c60fd2018c051009a33441b681bd02da026c06f91231172239c4598859208a09a44e689d10f4a32d41bb8691148246848339091070655840628607009e18a44b187c5006101361b6805102da026c06f91231172239c4e689d10202043c08c8cb52ac2013208cc36d02020144087816d0136037c89188b911ce22cc4548c410c6244e41878ccd23c225ca080c36d00a205b404d80df224622e447388b511be22cc4548859030e028466b87390cda04041ee83f92102331c24d86dd0dbe51248ba917d0b5e13f43888cc929b255843469130820302840c3836d04e601440b6809b01be448c45c88e7188228ac48c913907fe32d424d81f1199902862d880a081bf01442c580df0202046458280a1880e1ba405041198202) (q (ReplayFast.packedGroup 6 0xfbc6894095830e472c20683af0306286c0184093800239842f98ec7014a02a42b5408584d20b2202cd55b00b10206347936b206e134a015c1e90f3a16743fa802a80973b4472683352a2d009e130825f0059003e00781c8804b23944c5400f801e009405d83b31e8500960258025014e25fc1664025810200942028026804b012c782808116d22e4401280a7002216b4105404b881a020409e800f00961e84aae971105ca031400280b526d2422433284991e62203c641858b0619020600783b312d2012a039c4050061017e0c98030801f017c1d9840d00e6003c41e82f1006206ac241807f87d63c52007c07300be10341d9800f00220224a7b8daf05aa231419d93fc80e7022403983b30022539a039c05f053e20f416d83ad030e00c402083190179017e00883b31dde022202ecfdf040640ea022cdfb006101060028f96801f029c020858b008a003c616874700220ecc044880f081a5412007c045014e01042c5801100fe363c00783b30112101ca7b4045814e01042c580450022072420380071272249c852874507e5011602586751b420ecc05380410b1600441198c2d0e8e05d49be87a917d2203c4dc8305081a066473393ea80830ecc02280411e850116090804b00225a3c11980891da6400a020c6230022103404494e70242012c03482032006031417c8d5105ad004600895a500890046008971100820116008951480830b8c1aa92fb02661044177841304f2318a008c041008a004401d840d03b60182022c011138a1882008c05d000a4d1c039803b00b21b3c0228021008259340028d992a92112400884c31c0e4ff40e188b110ea1f0c02f832328b2081414e832106ba216c1d1405f800a00ec809930b01d60a7202cc351036e00c2022c005007601cc02c9349039225fc13982e903be39240e0961706a24402008c005007601cc008822901ea0a349b2878b008a4d244e281c904fa1ba400c83211e3e162ca74835106d5011601d84492a92381c0e181e100a1010602f8041008a017c04081e1044e557202fc04500bb0174aae4045881a021407a8073051a02042fd80450a3a017cb47809304fa1c0a049c08126923dac028408580c210ec4e240818a4601ce0e482530076001417582e900da1034209841100de0f843cb93f30776580c1bd91d50442528403982df0a5a137a039c225043101be1ab8327006101b602a8417082a01ba02fc0f301ea02cc98040118022017c05b806d00b24df401e9349039209ac14c822b13f101b67db8a6100d901be06c82b7006101b633c955c80bf3edca8a404380b200fc00f80cd0131005691681c8802300440108fb700861034209806100b25684184898b0e6203a42028769002a247c02883251c91010e0e482e905d63edca8880b72b4203d4146803b00c209bc5398417012602fcb08823c802b00c421384b48023004405b80f5051a0cbc00a85fd0086103420b8a7303924874b7382eb05fa58442794043802202dc079804300aa03d420196af0061005607a95a10c2a11ec5f58fd904de09749da806080233edc00a80112a22104c2088ed10612262c39581c905d60ba4039805f080a03a202fc309071a544401880e1065100567db8309071a008c03040119f6e0c241c68ed12a22393419a803106ae004430a81c917d6104420983f705d64fccb0183e1017e4752008cfb71da23934184833500620e34008814112fa001c02c8015198a00941e540119f6e262c184838d2a1e30bc0f080111fb9014e0748631091101460088234807700ec1448051105e054413786a280a3061c1398f57053500ee01d831503260634060403b832603d401d834d176e0ea4136804301de02c413a828b039210549fd820900a2188cabf831b0d1202ac0bd80171a1a4bda028c05104da090c05593aa80a310bc21d8074807701bc030402f85e60722013d73101c5001600281f501664df4030840d000a08040fa80272a6e02cc9be806104a2095c14d907b05be09640178323143e0ec420b949b003a532c72c402f800a08040fa80272a6e0f44059937d00c2094412b829b20f607e40188359005e072420b949b057e1c0416882a9171d00be00281f501664df40308201004e54dc128825705360d6400e8080804f00140fa825104ae0a6c12c81c9004e1e4c1e782f3005e13e401d8fb8805f001412c81f504a2095c14d828b01660b7c9be80270f260f3c0e482f30f2241ec0178fd50077299cb8d8030805f5624a6b4027800a08040598251004e072412c81f505164df403080930d4e390412b829b01ea0bb416f84dd03920bac07a84d900a200841d9846d00bd009e00281f501664df420b8060800b0014030802f004e09bc2e7817f0f160f241ec4027805e001403080c106ca09cc01383d8805f001403083f907ee17241a5877b10fa03d41b2827301620974420902d103a0724017802108760472017c031064e050423e8914800b1034017800501620b7c06b825504b60a6c0ee805300760724174811b00da00741a09101010a1254a738886810b11b4a4e847280db001403283d90f2202c497891b10392046c260803b005e095412d829b01ae0bb416f80f52886017c2a5846d1d324ff202fd55d02d500ee46382e507a50016017829d000a00ec0fe82b507ce0f4a01dc005005e03d426180d700760074206841504ba) (ReplayFast.packedGroup 6 0x145428f83690b5a11a483f939515a100de2068007004e0c8c3be8523006e0a24273403780ea03c403c893f0345003601f83ad000e10340138083006e003428a852127c2026424c400d8646003469a83ef2e42120c60d8f4a807f001c20a840d004e0c8cb8d808720d500de0078083006e120478d4037864629344a5400d9e363c642ce8482800f00340138323081a00dc01f82870012011c1498215000d011e206803f00120a1c06584150646011c7a8817f00b6088c10a934f2c720d0a023c40d007e00241438f9706460854a58971a807f074437485af07ad00de0068027064600dc0eb8ec8806f003406b840d1e2a5c4408796611cc1003601b800d022a00fc2068415092a10ec1468230807f00dc0068115081a009c1918a1f008e01bc004800d081a00dc08a8417082a0eb4035400d806e1034006895b147e0902006c037081a032c1ff8415004e015c01f800d0929019628a88052025003621d84430a32147c2ef8bdf1fc6259422e84ad1d9a3d0c7a28f3f1e82003479b4057806e103406583ff082a009c19180470012287c258819100ca12448748fb900ae5bd2032ca1f2a9a0ffc21d8f150a3e3be4162807700a100fe0378008806f00dc1518064806f1034032803f004e00dc0048a3f00df53dc85c827f21ce0a9c19b8e96806f105c20a840d007e009c191916f075a41ec03596c7006e3c541b3909f04e101ae0ee81a920f645bc0138323143e036436b82e70391019601f806500d60724206800929ee009c19183b100de00eca0d88c505aa4eea035c065007e0eb4206802706463c54136806b2a12297c26388c480cb103401f802700ca002401b81c900df10340049695004e0c8c1d8841500de36bc9dd829717d2407a032c03f004e01940e44037806e53da032c40d06463c54032806b86ce2fa41384065a2de0c8c2858415081a0194b63803794364934195803680cb10540ee81a920f645bc191850b082e103446580d905ce1b5a01fc03f054600fc013840d0646011c51f8a1e808f0d1417482eb062100fe2068011004e0194035804720320024087803f02f64c943be83c121fd011e7dc84910a324f842918f1506464c943be90ff008e5c8463f83e30c621544052841a80cb1034013832300ca0ec41b7971a80cb1054008832320f607741d692c1117a0b8c1e98a1b1e2a05ec08782710c6214fa029c00f00b900de6fc82a71d2d009e0188071006201f441e8027042a090a013c031075e01f441e8215004e4ce47a84027804e0854026840d2e2200c4a608041040a00c4b2683a9081205ec018809d0682014c04f4027806201f40588215075e05849be804d2c9a10340e483a900d220f482c8027082e5444173945500ca4fd417d8e18804f130c01b817b021e005c76790d3004e0a0c318843516b221ac2a9860b1a0e4034813808c816310341d7816126fa01a405883af02c24df4b8840b182f6043c767863102be3ac467e407d806201341d78215092a003c03e405d8902017204fcf291df62914754409dad6a0d6204bc3af006102368e48d0280fb33cc2ad8b4c80f3130c483807901b501c61d7800880df0b94046403f9d7a4eea019c41303a6073404589bb007e054c1df8097225200cc0f189a3063e030a036c0870902286a003c007050e355c121917300450156003840d00620a1c010848708fa287c38a89a0804b01340078c46801302242ad802d00122c4400d8b2a803b0ea4018401ba3a2006c3108005003a11ec9b4955c803b4744007801b0c4208140584015890e005200dc0690036003c06782610252069c7ff88b908fe1234b0d8205003a00441028e610076035c09f8eee803b162c0448cad0aa2156c6138ca7168659ec22e80910659006e012800f019e08143d492cf003a01bca31877700aa00eca88848f01721c2c00d8841003d015602a806d00ca035ca88406fa59e1014206807100de0504809971280e31014018840d08221ea401d803f0af600cc8fc804b265100763108025259e1ea410288e10efa018401e807100260da4a884013882a1ea43bb87430e8a518c47092cf091e02e4385801d002615940ea809e80e31ea496788e1038a5c4401d809d089100f60b7809d1c0d0096059840d001e004401080611e0a01a4067803d1cce02cc3b4877307ba2fa42028411004a3d6c84480b91e8e085c51180b50416022c04881c905fe01c40718089034a0b0c03e81551d2a049c2c88dbe816b08147cd91ed00a100960108025011100f60598621040a004401e81c904260c6a059c20523a2008400780b1aaba0d9419d8494815f1bfc01840ad830e0102054c0e70aa20422052c0a50aa21142052c2490aa2113a025c031002237f40d682a10e2e055c14e804a8143100c018409f9bf60142015c3e90055026e13482670059007603680d9259e40440a7803080033e2400e83b30bf254d4092840d082a105c00083af075a18fc4b78030800310bc000808929aa10ec221809e811f038c04783a1072e10fa04cc2cf29ed025e38b91f8812b0634018407b979a00c202cc05900a901362ab804c80bb08e4723404d8392022423683b3001e4eac0bd8481288e057c13981af0f4a01ec32f93ef1a06046c22f881d012a043c7588cfd009a10345e681df00ba00c49e681631a260674685404d801e12041d980f91e36105c1d7804d0062))) (q (ReplayFast.packedGroup 6 0x19cc04480210002188c20b838d04ca01dc15788170fca417400488e1259e1df401e808300aa008a004c003002e3764a98924a80070024782800b001e000c0088007073e0e4c1ce802d030a01847248dfd011a0244045801480133c14005800f00060044003800900c20224048808b071e04147248dfd011a005601f91288013000c003802d07360022001c00b0036000c0078011000e00540308f0507260e74004808b00325a3c2e28bc71c9206b405e40198012029c00c8bd8802b002c00d8003001e0044003801504e60184782808b01120e3c00e968f0f5225fc2e28c0d009602c46fe401d987a00646c540158016006c001800700123c141cd8bbf2d1e2c9a001c007002a000cb9a80e280070054005801b001e001c001806101c63c14045838f084600642154003802a001c001800907363c1200ac6730015003e007800b800e002c00a840d001a00e4010815f003a0604470877d0ab615440168ad32b8600da00ec00b002a00340af8021000e00e420686e70ab6154478e802d15a60fbc00f83c3021d00560058007028e5cd40af400b800e002c206800d004211f400a92cf13e1005600a800b081a0034003802108fa105414b83ad003e01d44b7400b8016005400380611e0a05cc0368273011639240d6801902c600ec087849f003a1ea42e2897f00de02f41ee8387009229ec106832503ce07fc924885d13390076689839d18a9005e1d9800c802b05ec0038015001611b400b8415001a188c000802108fa0c1c0f2841f003a0eb400f80750962287c0c3810f07de19c478e833911621b8c3ae827b10d61a2c97b401f801a008400381d720d5007600a80070016005c006862302f614a49dd953123ee11340408066802f001c0308f0502e601b40458019021e0fbc78a400b800e013401283b3090233cc006800a802b005420684110eae001c0308f0502e601b40458e49035a00640198387016a037200ac40d000e013401283b3090233cc005c39d1e15001e0038417081a0034010800b0002007404b8017002a007a013d2cf0145007e051877d06d25c4200ac031012e007400a801b003e4b3c01380298ab62ca200fc01d0002027401d9710802b005408480fb0cea01c200ac01b002a4b3c0138c3c802b000400a801b187a2c9c4708077007a01140114017802e19cc2ad8002802f005c3398352802f006c00b8673004e108a00bc01b0ce6108c00ac05f0139002e003800d00420134206801d012e00c400086230766005c00582970efa0004022836929be014401180772041002e00b800b002a007c013c05f0081007e9dd875702f6007c02d93c71a1a156c0bd936316a100569dd817b002a007e33894de802b027402f810f04c6058c29883070eae079426193c70862018c686851510d6225c00a83e9241a49bc78b40158ab62d2a005c17b002e2d6403b85530cbe341c02d8d02800f001c0078061001609cc043808b002a0004010847d0046007c724809e803f00ec01340158022003c139808700c20334035809100fa013c0de8f0500d211b400a8095029a39240a082a50172207400f86730cf619dc23880530876011c059813b005e02648828a6d09ca0c842898ef6803f02a400d8c0e802b003c07180890e62122433980790216197c64f400b800e003c0308161003e0084011847b002a002c01a401f80123c1400880290ce6007cb47807301822ff4b23402988f2489c047401f8732017409c4007800e000401080610046007c13980870766033409f800b0f6a138200fc0611e0a0584143813f008614da003c061003e5a3c039804f059a001c052401f803e09cc043807d005200ac7828095029a392440e805900ae057a02cc3971665015e03082151e0a09cc04380cd00d2392402b810f015a028402c405782f61e94b3f80852006083c59e80c50f06340a015c27300f500a6030806902f6051c01280891e0a02440aa8c4b00f2122200fc061059a0a5c00b800902f6007c4b48b58803f05ec782894f005211b404d80090f4a156c4f789f319d200ac39d810f04de015c050878d01763d4400f95a71b2e162c0fb8d0b0ce2024a038c0450269009e05b84e0800f001c7828ec300120584b238071004e02bc29089ad126a1d8c1cc407188da28d47c586410ebe16f44798873042a04ec21884c30476158a032c32300c900c60388030813b0274018403383920c8c019404b8646012a02ac32300a902fe191901e817b0c8c38b40bb85220722024c049039102e60988030816f062401840b587b60722059cf5d039102c6191871a814f0c8c63b401980320722052d3e70061027e1e5803081330af40e4408d8646142a043c1790061020e191821e80fb0724802803080f30df40e44075864646fa037c3230bb101b61918a0480d70b040e4405dabe200c202dd0270391015eab8803080a74fdc018404fa12600c2023c6f9006100fe08981c8804f0d1c018400d809a001c006800f053e009c1918047081a014c01f4047801a001c14f81d703b2003c0138323081a011c0368036808f001c023400d809a0032023c083081a009c007810f0902013a006c007081a009c0068047001e0174029c00f030e00dc2408f671435011e0068007004e0c8c053803f0472385201fc3ad015a186a01bc32328c60e0450f400d801a001c029400d800e103401f800d006e) (q (ReplayFast.packedGroup 3 0x2400a80010016000c0068021000e00442948005259e02fc23c40158016000c0068021000e10344f040018016000c0068021081a001c00a83ad000202ac5f14015800e002c001840d001a19cc01080110a520014967877d017e1bba002c00b0006001c294801b00120044014800502710026004800b0006001c008801b0846003c2948479000b02fca0d87c7000a01940204009800e002c001840d001a19cc010801b001206f40078c3d002700dc009826d2a21003e00183ad001a11f40108007081a061c0569299143d0026005801b000610340068673004200245df805119722c9a004c003000e002c0068529081a) (ReplayFast.packedGroup 2 0x600040058673002a03ea001c00b000600340108007081a00140de800f0026002c001840d000e0014007800100fe03da002c0010006003401080270006001c00585290002004405f82768003002400a80010016000c0068021000e103400d8005037a003c0098424800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37902 : (runProg 6 (evenMask 217) (s37902,get4 s37902 0) p37902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  intro h18 h40 h48 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6205 u18 18) u40 40) u82 82) u104 104)
  have u95 := (R (R (R (R Z6206 u18 18) u40 40) u82 82) u104 104)
  have u47 := (R (R (R (R Z6207 u18 18) u40 40) u82 82) u104 104)
  have u111 := (R (R (R (R Z6208 u18 18) u40 40) u82 82) u104 104)
  have u44 := (R (R (R (R (R Z7273 u18 18) u40 40) u82 82) u104 104) u108 108)
  have u54 := (R (R (R (R (R Z7276 u18 18) u40 40) u82 82) u104 104) u118 118)
  have good : Claims4 f s37902 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z660 79),Z4322,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,Z5109,Z1536,Z1536⟩,⟨(R u49 Z2595 49),(R (R Z6741 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z164,Z3661,Z164,Z164⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4704 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z1838 44),(R Z5268 u84 84),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u54 Z2776 54),(R (R Z6994 u40 40) u104 104),(R u54 Z2776 54),(R u54 Z2776 54)⟩⟩,⟨⟨(R u15 Z308 15),Z3866,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1238,Z4873,Z1238,Z1238⟩,⟨(R Z2108 u42 42),(R Z5394 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3011 106),(R (R Z7228 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u106 Z495 106),Z4130,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1387,Z4990,Z1387,Z1387⟩,⟨(R Z2342 u111 111),Z5617,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3232 63),Z7646,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3522,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z705,(R Z4414 u124 124),Z705,Z705⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5156,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,Z6776,Z2645,Z2645⟩⟩,⟨⟨Z194,Z3725,Z194,Z194⟩,⟨Z969,(R Z4749 u124 124),Z969,Z969⟩,⟨Z1896,(R Z5298 u84 84),Z1896,Z1896⟩,⟨(R u127 Z2847 127),(R (R Z7043 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z354,(R Z3910 u86 86),Z354,Z354⟩,⟨Z1287,Z4915,Z1287,Z1287⟩,⟨(R u106 Z2181 106),Z5430,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3073,(R (R Z7249 u18 18) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z519 15),Z4186,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1414,(R Z5027 u124 124),Z1414,Z1414⟩,⟨(R u106 Z2379 106),(R Z5759 u124 124),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3269 63),Z7704,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3559,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z722,Z4468,Z722,Z722⟩,⟨(R u106 Z1752 106),(R (R Z5194 u84 84) u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2673,(R (R Z6849 u40 40) u104 104),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1065,(R Z4781 u84 84),Z1065,Z1065⟩,⟨Z1923,(R (R Z5325 u86 86) u124 124),Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R (R Z7175 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4054 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1318,(R (R Z4935 u84 84) u124 124),Z1318,Z1318⟩,⟨Z2231,Z5531,Z2231,Z2231⟩,⟨Z3149,(R (R (R (R Z7274 u18 18) u40 40) u82 82) u104 104),Z3149,Z3149⟩⟩,⟨⟨(R u44 Z575 44),(R Z4244 u84 84),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1479,(R (R Z5057 u84 84) u86 86),Z1479,Z1479⟩,⟨(R u49 Z2515 49),Z5793,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R (R Z7751 u40 40) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u15 Z760 15),(R Z4584 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,(R Z5226 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2739 113),(R (R (R (R Z6910 u18 18) u40 40) u82 82) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z275,Z3826,Z275,Z275⟩,⟨(R (R Z1154 u24 24) u31 31),Z4816,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5350 u86 86) u124 124),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2969,(R (R Z7194 u18 18) u82 82),Z2969,Z2969⟩⟩,⟨⟨Z455,Z4088,Z455,Z455⟩,⟨Z1356,Z4963,Z1356,Z1356⟩,⟨Z2300,(R Z5564 u124 124),Z2300,Z2300⟩,⟨Z3196,Z7433,Z3196,Z3196⟩⟩,⟨⟨(R Z615 u108 108),(R Z4284 u86 86),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1506,(R Z5076 u86 86),Z1506,Z1506⟩,⟨(R u113 Z2537 113),(R Z5862 u124 124),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3467,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z688,(R Z4362 u124 124),Z688,Z688⟩,⟨Z1545,Z5114,Z1545,Z1545⟩,⟨(R u49 Z2607 49),(R (R Z6751 u18 18) u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z174,Z3670,Z174,Z174⟩,⟨Z926,(R Z4732 u124 124),Z926,Z926⟩,⟨Z1860,(R Z5274 u84 84),Z1860,Z1860⟩,⟨Z2806,Z7001,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3873,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1259,Z4893,Z1259,Z1259⟩,⟨(R u106 Z2115 106),(R Z5409 u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3025 63),(R (R Z7234 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z499,Z4140,Z499,Z499⟩,⟨(R Z1392 u95 95),(R Z5000 u124 124),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2347 u111 111),(R Z5650 u124 124),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7670 u40 40) u104 104),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z709,Z4419,Z709,Z709⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5162,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2658,(R (R Z6811 u40 40) u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z201 1),Z3733,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z990,Z4754,Z990,Z990⟩,⟨Z1901,(R Z5304 u84 84),Z1901,Z1901⟩,⟨Z2855,(R (R Z7050 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z3982 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1292,Z4920,Z1292,Z1292⟩,⟨(R (R u106 Z2185 106) u108 108),Z5472,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u44 Z3085 44),(R (R Z7254 u18 18) u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4191 u84 84) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u96 Z1421 96),Z5033,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2383,Z5774,Z2383,Z2383⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7714 u40 40) u104 104),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3566,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u15 Z731 15),Z4504,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z1758 106),(R (R Z5199 u84 84) u86 86),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6868 u40 40) u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨Z258,Z3773,Z258,Z258⟩,⟨(R Z1072 u86 86),(R Z4785 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u54 Z1932 54),(R Z5330 u86 86),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u113 Z2940 113),(R (R Z7179 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4060 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1326,(R Z4939 u86 86),Z1326,Z1326⟩,⟨(R (R Z2238 u108 108) u111 111),Z5548,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 Z3154 127),(R (R Z7282 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4252 u84 84),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1483,(R Z5061 u84 84),Z1483,Z1483⟩,⟨(R u113 Z2525 113),(R Z5805 u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3335,(R (R Z7819 u40 40) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4616 u124 124),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1815,(R (R Z5233 u84 84) u124 124),Z1815,Z1815⟩,⟨(R Z2750 u118 118),(R (R Z6916 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z286,Z3830,Z286,Z286⟩,⟨(R u88 Z1161 88),Z4821,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1977,(R (R Z5361 u86 86) u124 124),Z1977,Z1977⟩,⟨Z2980,(R (R Z7201 u18 18) u82 82),Z2980,Z2980⟩⟩,⟨⟨Z471,Z4104,Z471,Z471⟩,⟨(R Z1364 u31 31),Z4969,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2318 u47 47),(R Z5575 u124 124),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3210,Z7574,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z621 15),(R Z4296 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R Z5082 u86 86),Z1510,Z1510⟩,⟨Z2541,(R (R Z6714 u18 18) u82 82),Z2541,Z2541⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z692,Z4374,Z692,Z692⟩,⟨(R u96 (R u88 Z1646 88) 96),Z5128,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u113 Z2622 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z182,Z3684,Z182,Z182⟩,⟨Z960,Z4736,Z960,Z960⟩,⟨(R Z1868 u108 108),(R Z5279 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2815 63),(R (R Z7018 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3878,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1265,(R Z4904 u84 84),Z1265,Z1265⟩,⟨(R u106 Z2167 106),(R Z5416 u86 86),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3037 63),(R (R Z7239 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4155,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1397,Z5016,Z1397,Z1397⟩,⟨(R u48 Z2352 48),Z5671,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3253 127),Z7689,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3538,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z714,Z4440,Z714,Z714⟩,⟨(R Z1733 u42 42),(R Z5181 u124 124),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2665,Z6829,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,(R Z4766 u124 124),Z1023,Z1023⟩,⟨Z1911,(R Z5311 u84 84),Z1911,Z1911⟩,⟨(R (R Z2884 u24 24) u40 40),Z7107,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3996,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1300,(R Z4924 u84 84),Z1300,Z1300⟩,⟨Z2189,Z5512,Z2189,Z2189⟩,⟨(R u44 Z3091 44),(R (R Z7259 u18 18) u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4202 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1444 u84 84) u124 124),(R Z5045 u124 124),(R (R Z1444 u84 84) u124 124),(R (R Z1444 u84 84) u124 124)⟩,⟨(R u106 Z2393 106),Z5780,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3319,Z7727,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z742 79),Z4512,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,(R (R Z5205 u84 84) u86 86),Z1788,Z1788⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z6901 u18 18) u82 82),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩⟩,⟨⟨Z262,Z3795,Z262,Z262⟩,⟨(R u54 Z1085 54),(R Z4791 u86 86),(R u54 Z1085 54),(R u54 Z1085 54)⟩,⟨(R u54 Z1944 54),(R Z5335 u86 86),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u113 Z2952 113),(R (R Z7184 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4068,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1335 u82 82),(R Z4944 u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u48 (R u44 Z2248 44) 48),Z5553,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨(R u127 Z3165 127),Z7296,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z599,(R Z4259 u86 86),Z599,Z599⟩,⟨Z1493,(R Z5067 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2529 113),(R Z5814 u124 124),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3353⟩⟩,⟨⟨⟨Z153,Z3637,Z153,Z153⟩,⟨(R u79 Z789 79),(R Z4644 u124 124),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1821,(R Z5241 u84 84),Z1821,Z1821⟩,⟨(R u54 Z2767 54),(R (R Z6975 u40 40) u104 104),(R u54 Z2767 54),(R u54 Z2767 54)⟩⟩,⟨⟨Z295,Z3847,Z295,Z295⟩,⟨Z1171,Z4829,Z1171,Z1171⟩,⟨Z2015,(R Z5379 u86 86),Z2015,Z2015⟩,⟨(R Z2989 u42 42),(R (R Z7218 u18 18) u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4114 u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1370,Z4974,Z1370,Z1370⟩,⟨Z2328,Z5580,Z2328,Z2328⟩,⟨Z3219,Z7587,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4306 u86 86) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1520,(R Z5087 u86 86),Z1520,Z1520⟩,⟨(R u54 (R u49 Z2546 49) 54),Z6721,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3515,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z697,Z4400,Z697,Z697⟩,⟨(R u96 (R u88 Z1652 88) 96),Z5151,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u113 Z2633 113),(R (R Z6760 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3701,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z964 u84 84),Z4742,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1873,(R Z5284 u84 84),Z1873,Z1873⟩,⟨(R u127 Z2837 127),(R (R Z7038 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3882,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1282,Z4909,Z1282,Z1282⟩,⟨(R u106 Z2171 106),Z5423,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3061 127),(R (R Z7244 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z512,Z4178,Z512,Z512⟩,⟨Z1404,Z5021,Z1404,Z1404⟩,⟨(R u48 Z2362 48),(R Z5705 u124 124),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3264,Z7694,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3543,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z718,Z4460,Z718,Z718⟩,⟨(R Z1737 u42 42),(R Z5190 u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2669,Z6836,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1048,(R Z4771 u84 84),Z1048,Z1048⟩,⟨Z1918,(R Z5318 u86 86),Z1918,Z1918⟩,⟨Z2912,Z7127,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z393 88),(R Z4044 u124 124),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1310 u18 18),(R Z4929 u84 84),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u44 Z2197 44),Z5524,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 Z3127 63),(R (R Z7266 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4224 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1468 u31 31),Z5050,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2509 49),Z5787,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3323,(R (R Z7741 u40 40) u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z748 79),Z4577,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1798,(R (R Z5220 u84 84) u124 124),Z1798,Z1798⟩,⟨(R u49 Z2712 49),(R (R Z6906 u18 18) u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z270,Z3810,Z270,Z270⟩,⟨Z1129,(R (R Z4797 u86 86) u124 124),Z1129,Z1129⟩,⟨Z1959,(R Z5342 u86 86),Z1959,Z1959⟩,⟨(R u113 Z2958 113),(R (R Z7190 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4076,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1339 u82 82),(R (R Z4950 u86 86) u124 124),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u48 (R u44 Z2260 44) 48),Z5558,(R u48 (R u44 Z2260 44) 48),(R u48 (R u44 Z2260 44) 48)⟩,⟨(R u54 Z3182 54),Z7349,(R u54 Z3182 54),(R u54 Z3182 54)⟩⟩,⟨⟨Z608,(R Z4268 u86 86),Z608,Z608⟩,⟨(R Z1497 u95 95),(R Z5072 u84 84),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2533 113),(R Z5837 u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3378⟩⟩,⟨⟨⟨Z159,Z3644,Z159,Z159⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4686 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1828,(R Z5248 u84 84),Z1828,Z1828⟩,⟨(R u54 Z2772 54),(R (R Z6985 u40 40) u104 104),(R u54 Z2772 54),(R u54 Z2772 54)⟩⟩,⟨⟨(R Z299 u86 86),Z3860,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z4866 u124 124),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5385 u86 86),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u106 Z3001 106),(R (R Z7223 u18 18) u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z488,(R Z4122 u84 84),Z488,Z488⟩,⟨Z1377,Z4982,Z1377,Z1377⟩,⟨Z2338,Z5608,Z2338,Z2338⟩,⟨Z3226,Z7640,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z656 79),(R Z4312 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1529 96),Z5103,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2570 113),(R (R Z6731 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3463,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z669,Z4348,Z669,Z669⟩,⟨(R u96 Z1538 96),Z5110,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨(R u49 Z2596 49),Z6744,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z165,Z3663,Z165,Z165⟩,⟨Z917,(R Z4724 u124 124),Z917,Z917⟩,⟨Z1847,(R Z5269 u84 84),Z1847,Z1847⟩,⟨(R u54 Z2777 54),Z6995,(R u54 Z2777 54),(R u54 Z2777 54)⟩⟩,⟨⟨(R u15 Z309 15),Z3868,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1239,(R Z4874 u124 124),Z1239,Z1239⟩,⟨(R u106 Z2110 106),(R (R Z5395 u86 86) u124 124),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3013 u124 124),(R (R Z7229 u18 18) u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z496,Z4134,Z496,Z496⟩,⟨(R Z1388 u95 95),Z4993,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2343 u111 111),Z5622,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3234 63),(R (R Z7653 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3524,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z706,(R Z4416 u124 124),Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5157,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,Z6782,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z195 1),Z3726,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z978,Z4750,Z978,Z978⟩,⟨Z1897,(R Z5300 u84 84),Z1897,Z1897⟩,⟨(R u127 Z2849 127),(R (R Z7044 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z364,Z3915,Z364,Z364⟩,⟨Z1288,Z4916,Z1288,Z1288⟩,⟨(R u106 Z2182 106),Z5464,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u44 Z3079 44),(R (R (R (R Z7250 u18 18) u40 40) u82 82) u104 104),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u15 Z524 15),Z4188,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1415 u32 32),Z5028,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2380 106),Z5760,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7706,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3560,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z723,Z4478,Z723,Z723⟩,⟨(R u106 Z1753 106),(R (R Z5195 u84 84) u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2679,(R (R Z6863 u40 40) u104 104),Z2679,Z2679⟩⟩,⟨⟨Z244,Z3767,Z244,Z244⟩,⟨Z1069,(R (R Z4782 u84 84) u124 124),Z1069,Z1069⟩,⟨Z1924,(R Z5326 u86 86),Z1924,Z1924⟩,⟨(R u49 Z2926 49),(R (R Z7176 u18 18) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4057 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1320,(R Z4936 u84 84),Z1320,Z1320⟩,⟨Z2235,Z5542,Z2235,Z2235⟩,⟨(R u127 Z3151 127),(R (R (R (R Z7275 u18 18) u40 40) u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z579,(R (R Z4246 u84 84) u124 124),Z579,Z579⟩,⟨Z1480,(R Z5058 u84 84),Z1480,Z1480⟩,⟨(R u49 Z2518 49),(R Z5794 u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,(R (R Z7753 u40 40) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4592,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1812,(R Z5229 u84 84),Z1812,Z1812⟩,⟨(R u113 Z2743 113),(R (R Z6911 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z277,Z3827,Z277,Z277⟩,⟨(R u88 Z1156 88),Z4817,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5353 u86 86),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2972,(R (R (R (R Z7195 u18 18) u40 40) u82 82) u104 104),Z2972,Z2972⟩⟩,⟨⟨Z459,Z4092,Z459,Z459⟩,⟨Z1357,(R Z4964 u124 124),Z1357,Z1357⟩,⟨Z2303,Z5565,Z2303,Z2303⟩,⟨(R u54 Z3197 54),(R (R Z7437 u40 40) u104 104),(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4290 u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1507,(R Z5078 u86 86),Z1507,Z1507⟩,⟨(R u113 Z2538 113),(R Z5868 u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z689,(R Z4364 u124 124),Z689,Z689⟩,⟨(R Z1551 u86 86),Z5118,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2609 49),(R (R Z6752 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z176,Z3675,Z176,Z176⟩,⟨Z938,Z4733,Z938,Z938⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5275 u84 84) u124 124),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u63 Z2808 63),(R (R Z7009 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3874,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1260,Z4897,Z1260,Z1260⟩,⟨(R u106 Z2116 106),(R (R Z5410 u86 86) u124 124),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3030 63),(R (R Z7235 u18 18) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4142,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1393 u95 95),Z5001,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2348,(R Z5652 u124 124),Z2348,Z2348⟩,⟨(R u127 Z3248 127),(R (R Z7672 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z710,Z4420,Z710,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5163 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2660,Z6812,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z207 1),Z3735,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z992 u18 18) u24 24),Z4758,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1905,(R (R Z5305 u84 84) u124 124),Z1905,Z1905⟩,⟨Z2859,(R (R Z7052 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3986 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1294,(R (R Z4921 u84 84) u86 86),Z1294,Z1294⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5506 u124 124),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3086,(R (R Z7256 u18 18) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4192 u84 84) u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1423,(R Z5034 u124 124),Z1423,Z1423⟩,⟨Z2384,Z5776,Z2384,Z2384⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7715 u40 40) u104 104),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3572,Z88,Z88⟩,⟨(R u15 Z732 15),(R Z4506 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1761,(R (R Z5200 u84 84) u86 86),Z1761,Z1761⟩,⟨(R Z2696 u84 84),Z6873,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z259,Z3774,Z259,Z259⟩,⟨(R Z1074 u86 86),(R Z4787 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u54 Z1934 54),(R Z5331 u86 86),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u113 Z2943 113),(R (R Z7180 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4062,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1327,(R Z4940 u86 86),Z1327,Z1327⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z5549 u124 124),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 Z3162 127),(R (R Z7287 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z586,(R Z4254 u86 86),Z586,Z586⟩,⟨Z1490,(R Z5063 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2526 113),Z5808,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3341,(R (R Z7827 u40 40) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z147,Z3632,Z147,Z147⟩,⟨(R u79 Z785 79),Z4620,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1817,(R Z5234 u84 84),Z1817,Z1817⟩,⟨(R u54 Z2757 54),Z6920,(R u54 Z2757 54),(R u54 Z2757 54)⟩⟩,⟨⟨Z288,Z3831,Z288,Z288⟩,⟨(R u88 Z1162 88),Z4823,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1990,(R Z5373 u86 86),Z1990,Z1990⟩,⟨(R Z2986 u42 42),(R (R Z7215 u18 18) u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z480,Z4109,Z480,Z480⟩,⟨(R Z1366 u31 31),Z4970,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2319 u47 47),Z5576,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3213,Z7577,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z622 15),(R Z4302 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1517,(R Z5083 u86 86),Z1517,Z1517⟩,⟨(R u54 (R u49 Z2542 49) 54),Z6715,(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3508,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z693,Z4384,Z693,Z693⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5136 u124 124),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2623 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z185,Z3686,Z185,Z185⟩,⟨Z961,Z4737,Z961,Z961⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5280 u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u63 Z2824 63),(R (R Z7019 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3879,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1267,(R Z4905 u86 86),Z1267,Z1267⟩,⟨(R u106 Z2168 106),(R (R Z5417 u86 86) u124 124),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3042,(R (R Z7240 u18 18) u82 82),Z3042,Z3042⟩⟩,⟨⟨(R u106 Z504 106),Z4156,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1398,Z5018,Z1398,Z1398⟩,⟨Z2356,Z5679,Z2356,Z2356⟩,⟨(R u127 Z3254 127),(R (R Z7690 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3539,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z715,Z4448,Z715,Z715⟩,⟨(R Z1734 u42 42),Z5184,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2666,(R (R Z6832 u40 40) u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z225 65),Z3758,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1025,Z4767,Z1025,Z1025⟩,⟨Z1912,(R (R Z5312 u84 84) u124 124),Z1912,Z1912⟩,⟨(R u88 Z2892 88),Z7118,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u88 Z385 88),Z3998,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1301,(R Z4925 u84 84),Z1301,Z1301⟩,⟨(R u44 Z2191 44),(R Z5519 u124 124),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3093,(R (R Z7262 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z551 79),(R Z4204 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,Z5046,Z1447,Z1447⟩,⟨Z2394,(R Z5781 u124 124),Z2394,Z2394⟩,⟨Z3320,Z7731,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3579,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z743 79),Z4556,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,(R (R (R Z5206 u84 84) u86 86) u124 124),Z1789,Z1789⟩,⟨Z2700,(R (R Z6902 u18 18) u82 82),Z2700,Z2700⟩⟩,⟨⟨Z263,Z3797,Z263,Z263⟩,⟨(R u54 Z1086 54),(R Z4793 u86 86),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z1946 u40 40),(R Z5337 u86 86),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2953 113),(R (R Z7185 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4070,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1336 u82 82),(R Z4946 u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u48 (R u44 Z2249 44) 48),Z5554,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨(R u127 Z3166 127),Z7321,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z602,(R Z4260 u86 86),Z602,Z602⟩,⟨(R Z1494 u95 95),(R Z5068 u84 84),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2530 113),(R Z5816 u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3357⟩⟩,⟨⟨⟨Z154,Z3639,Z154,Z154⟩,⟨(R u96 (R u79 Z790 79) 96),Z4648,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1822,(R Z5244 u84 84),Z1822,Z1822⟩,⟨(R u54 Z2768 54),Z6978,(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨(R Z296 u86 86),Z3848,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1181 u95 95),(R Z4836 u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5380 u86 86) u124 124),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z2990 u42 42),(R (R Z7219 u18 18) u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4116 u124 124),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1371,Z4976,Z1371,Z1371⟩,⟨Z2329,(R Z5584 u124 124),Z2329,Z2329⟩,⟨Z3222,Z7604,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4307 u86 86) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1521 u32 32),Z5088,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u54 (R u49 Z2547 49) 54),(R (R Z6724 u40 40) u104 104),(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z702,Z4404,Z702,Z702⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5152,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2634 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3703,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z965 u84 84),Z4745,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1886,(R Z5289 u84 84),Z1886,Z1886⟩,⟨(R u127 Z2840 127),(R (R Z7040 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3883,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1283,Z4911,Z1283,Z1283⟩,⟨(R u106 Z2172 106),Z5426,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3062 127),(R (R Z7245 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4180,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1408,Z5023,Z1408,Z1408⟩,⟨(R u48 Z2363 48),(R Z5707 u124 124),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3265 63),Z7697,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z719,(R Z4462 u124 124),Z719,Z719⟩,⟨(R u106 Z1749 106),Z5191,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2670,Z6838,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1049,(R Z4774 u84 84),Z1049,Z1049⟩,⟨Z1919,(R Z5319 u86 86),Z1919,Z1919⟩,⟨(R u49 Z2914 49),(R (R Z7154 u40 40) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u88 Z396 88),Z4046,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1314 u18 18),(R Z4931 u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u44 Z2198 44),Z5527,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3128 63),(R (R Z7268 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z562,(R Z4232 u84 84),Z562,Z562⟩,⟨(R Z1470 u31 31),(R Z5054 u124 124),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2510 49),(R Z5788 u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,Z7742,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z751 79),Z4578,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1799,(R Z5222 u84 84),Z1799,Z1799⟩,⟨(R u49 Z2717 49),(R (R Z6907 u18 18) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z271,Z3811,Z271,Z271⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z4798 u86 86),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z1968,(R Z5343 u86 86),Z1968,Z1968⟩,⟨Z2961,(R (R Z7191 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),Z4082,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1340 u82 82),(R Z4951 u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u48 (R u44 Z2261 44) 48),Z5560,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨(R u54 Z3188 54),(R (R Z7363 u40 40) u104 104),(R u54 Z3188 54),(R u54 Z3188 54)⟩⟩,⟨⟨Z612,(R Z4278 u86 86),Z612,Z612⟩,⟨(R Z1499 u95 95),(R Z5073 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2534 113),(R Z5855 u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3380⟩⟩,⟨⟨⟨Z160,Z3647,Z160,Z160⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4688 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z1832 44),(R Z5255 u84 84),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u54 Z2773 54),Z6988,(R u54 Z2773 54),(R u54 Z2773 54)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4867,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2029 u111 111),(R Z5387 u86 86),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u106 Z3008 106),(R (R Z7224 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4124 u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1381,Z4983,Z1381,Z1381⟩,⟨Z2339,Z5614,Z2339,Z2339⟩,⟨(R Z3227 u118 118),Z7642,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4314,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 Z1530 96),Z5105,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2575 113),Z6736,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3464,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z671,Z4350,Z671,Z671⟩,⟨(R u96 Z1539 96),Z5112,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u49 Z2597 49),(R (R Z6748 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z167,Z3665,Z167,Z167⟩,⟨Z922,Z4726,Z922,Z922⟩,⟨Z1848,(R Z5271 u84 84),Z1848,Z1848⟩,⟨(R u54 Z2778 54),Z6997,(R u54 Z2778 54),(R u54 Z2778 54)⟩⟩,⟨⟨(R u15 Z315 15),Z3870,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1242,Z4875,Z1242,Z1242⟩,⟨(R u106 Z2112 106),(R Z5405 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3018,(R (R (R (R Z7231 u18 18) u40 40) u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z497,Z4136,Z497,Z497⟩,⟨(R Z1389 u95 95),Z4994,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2344 u111 111),(R Z5623 u124 124),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3238 63),(R (R Z7660 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3525,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z707,Z4417,Z707,Z707⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5159,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2652,(R (R Z6786 u40 40) u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z199 1),Z3729,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z979,(R Z4751 u84 84),Z979,Z979⟩,⟨Z1899,(R (R Z5301 u84 84) u124 124),Z1899,Z1899⟩,⟨(R u127 Z2850 127),(R (R (R (R Z7046 u18 18) u40 40) u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3976,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1289,Z4918,Z1289,Z1289⟩,⟨(R (R u106 Z2183 106) u108 108),Z5470,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3082,(R (R Z7251 u18 18) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4189 u84 84) u86 86),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1418,Z5030,Z1418,Z1418⟩,⟨(R u106 Z2381 106),Z5765,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7708,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3561,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z726 15),Z4492,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 Z1755 106),(R (R Z5196 u84 84) u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2685,(R (R Z6865 u40 40) u104 104),Z2685,Z2685⟩⟩,⟨⟨Z247,Z3769,Z247,Z247⟩,⟨(R Z1070 u86 86),(R Z4783 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u54 Z1930 54),(R Z5327 u86 86),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u49 Z2927 49),(R (R Z7177 u18 18) u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4058 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1321,(R Z4937 u86 86),Z1321,Z1321⟩,⟨(R (R Z2236 u108 108) u111 111),Z5545,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3152 127),(R (R (R (R Z7277 u18 18) u40 40) u82 82) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4248 u84 84) u124 124),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1481,(R Z5059 u84 84),Z1481,Z1481⟩,⟨(R u49 Z2520 49),Z5802,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3331,(R (R Z7778 u40 40) u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3603,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u15 Z763 15),Z4600,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1813,(R Z5230 u84 84),Z1813,Z1813⟩,⟨(R u113 Z2744 113),(R (R Z6913 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z282,Z3828,Z282,Z282⟩,⟨(R u88 Z1158 88),Z4818,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1975 u118 118),(R Z5354 u86 86),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2976,(R (R Z7198 u18 18) u82 82),Z2976,Z2976⟩⟩,⟨⟨Z460,Z4098,Z460,Z460⟩,⟨(R Z1362 u31 31),Z4965,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2312,Z5572,Z2312,Z2312⟩,⟨Z3200,Z7567,Z3200,Z3200⟩⟩,⟨⟨(R Z617 u108 108),(R Z4292 u86 86),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1508,(R Z5079 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2539 113),(R Z5872 u124 124),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z690,Z4366,Z690,Z690⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5125 u124 124),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2610 49),(R (R Z6753 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z178,Z3680,Z178,Z178⟩,⟨Z940,(R Z4734 u84 84),Z940,Z940⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5276 u84 84),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u63 Z2811 63),Z7010,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3875,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1262,(R Z4901 u124 124),Z1262,Z1262⟩,⟨(R u106 Z2119 106),(R Z5411 u86 86),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3031 63),(R (R Z7237 u18 18) u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4152,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1394,Z5012,Z1394,Z1394⟩,⟨(R u48 Z2350 48),Z5669,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3249 127),Z7684,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3533,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z711,Z4422,Z711,Z711⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5164,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2662,Z6817,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z211 1),Z3738,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z995 u24 24),Z4759,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1906,(R Z5306 u84 84),Z1906,Z1906⟩,⟨(R u54 Z2860 54),Z7057,(R u54 Z2860 54),(R u54 Z2860 54)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3990,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1295,(R Z4922 u84 84),Z1295,Z1295⟩,⟨(R u106 Z2187 106),(R Z5508 u124 124),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u44 Z3087 44),(R (R Z7257 u18 18) u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4194 u84 84),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u96 Z1426 96),Z5035,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u106 Z2391 106),(R Z5777 u124 124),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3317,(R (R Z7717 u40 40) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u15 Z735 15),(R Z4508 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R (R Z5202 u84 84) u86 86),Z1765,Z1765⟩,⟨(R (R Z2697 u84 84) u124 124),(R (R Z6884 u18 18) u82 82),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩⟩,⟨⟨Z260,Z3793,Z260,Z260⟩,⟨Z1075,(R Z4789 u86 86),Z1075,Z1075⟩,⟨(R u54 Z1941 54),(R Z5332 u86 86),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u113 Z2946 113),(R (R (R (R Z7181 u18 18) u40 40) u82 82) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z429,Z4064,Z429,Z429⟩,⟨Z1330,(R Z4942 u86 86),Z1330,Z1330⟩,⟨(R Z2241 u111 111),Z5550,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3163 127),(R (R Z7289 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z593,(R Z4257 u86 86),Z593,Z593⟩,⟨Z1491,(R Z5064 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2527 113),(R Z5809 u124 124),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R (R Z7829 u40 40) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z149,Z3633,Z149,Z149⟩,⟨(R u79 Z786 79),Z4628,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1818,(R Z5237 u84 84),Z1818,Z1818⟩,⟨(R u54 Z2764 54),Z6929,(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨Z291,Z3832,Z291,Z291⟩,⟨Z1167,(R Z4824 u124 124),Z1167,Z1167⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5376 u86 86),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2987,(R (R Z7216 u18 18) u82 82),Z2987,Z2987⟩⟩,⟨⟨(R Z481 u42 42),Z4111,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1367 u31 31),Z4971,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2326,Z5578,Z2326,Z2326⟩,⟨Z3215,(R (R Z7581 u40 40) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z630 15),(R Z4304 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1518,(R Z5085 u86 86),Z1518,Z1518⟩,⟨(R u49 Z2543 49),Z6719,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z694,Z4392,Z694,Z694⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5148,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2624 113),(R (R (R (R Z6757 u18 18) u40 40) u82 82) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3688,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z962,Z4739,Z962,Z962⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5282 u84 84),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u63 Z2826 63),Z7031,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3880,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1268,Z4906,Z1268,Z1268⟩,⟨(R u106 Z2169 106),Z5421,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3056 127),(R (R (R (R Z7241 u18 18) u40 40) u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4160,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1402,(R Z5019 u124 124),Z1402,Z1402⟩,⟨Z2357,Z5695,Z2357,Z2357⟩,⟨(R u127 Z3257 127),Z7691,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3540,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z716,Z4450,Z716,Z716⟩,⟨Z1735,(R Z5185 u124 124),Z1735,Z1735⟩,⟨Z2667,Z6833,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1045,(R (R Z4768 u84 84) u86 86),Z1045,Z1045⟩,⟨Z1913,(R Z5313 u86 86),Z1913,Z1913⟩,⟨(R u88 Z2903 88),Z7119,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z390,Z4002,Z390,Z390⟩,⟨Z1304,(R Z4927 u84 84),Z1304,Z1304⟩,⟨(R u44 Z2192 44),Z5522,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3124,(R (R Z7264 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),(R Z4206 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,Z5048,Z1452,Z1452⟩,⟨(R Z2398 u112 112),Z5782,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3321,Z7733,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3581,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z744 79),Z4566,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1796,(R (R Z5207 u84 84) u86 86),Z1796,Z1796⟩,⟨(R u54 (R u49 Z2706 49) 54),(R (R Z6904 u18 18) u82 82),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩⟩,⟨⟨Z267,Z3799,Z267,Z267⟩,⟨(R u54 Z1096 54),(R Z4794 u86 86),(R u54 Z1096 54),(R u54 Z1096 54)⟩,⟨Z1955,(R (R Z5338 u86 86) u124 124),Z1955,Z1955⟩,⟨(R u113 Z2955 113),(R (R Z7187 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4072,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1337,(R Z4947 u86 86),Z1337,Z1337⟩,⟨(R u44 Z2252 44),Z5556,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3175,Z7326,Z3175,Z3175⟩⟩,⟨⟨Z603,(R Z4262 u86 86),Z603,Z603⟩,⟨(R Z1495 u95 95),(R Z5070 u84 84),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2531 113),(R Z5826 u124 124),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3359⟩⟩,⟨⟨⟨Z155,Z3641,Z155,Z155⟩,⟨(R u96 (R u79 Z792 79) 96),Z4676,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u44 Z1826 44),(R (R Z5245 u84 84) u124 124),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u54 Z2769 54),Z6979,(R u54 Z2769 54),(R u54 Z2769 54)⟩⟩,⟨⟨(R Z297 u86 86),Z3854,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4859,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5381 u86 86),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z2991 u42 42),(R (R (R (R Z7220 u18 18) u40 40) u82 82) u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z485 u42 42),Z4118,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1375,(R Z4977 u124 124),Z1375,Z1375⟩,⟨Z2330,Z5585,Z2330,Z2330⟩,⟨(R Z3224 u118 118),(R (R Z7615 u40 40) u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4308 u86 86) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1525,Z5092,Z1525,Z1525⟩,⟨(R u49 Z2549 49),Z6727,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z703,Z4410,Z703,Z703⟩,⟨Z1659,Z5154,Z1659,Z1659⟩,⟨(R u113 Z2635 113),(R (R Z6763 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3704,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z966 u84 84),Z4746,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,(R (R Z5290 u84 84) u124 124),Z1893,Z1893⟩,⟨(R u127 Z2841 127),(R (R Z7041 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z349,Z3885,Z349,Z349⟩,⟨Z1285,Z4912,Z1285,Z1285⟩,⟨(R u106 Z2179 106),Z5428,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3063 127),(R (R Z7247 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4182 u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1409,Z5024,Z1409,Z1409⟩,⟨(R u48 Z2364 48),Z5755,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3266 63),(R (R Z7698 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z720,(R Z4464 u124 124),Z720,Z720⟩,⟨Z1750,(R Z5192 u124 124),Z1750,Z1750⟩,⟨Z2671,Z6839,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z237 65),Z3763,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1063,(R Z4775 u84 84),Z1063,Z1063⟩,⟨Z1920,(R Z5321 u86 86),Z1920,Z1920⟩,⟨(R u49 Z2917 49),Z7171,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z401 u104 104),Z4050,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1315,(R Z4932 u84 84),Z1315,Z1315⟩,⟨Z2229,Z5529,Z2229,Z2229⟩,⟨(R u63 Z3137 63),(R (R Z7269 u18 18) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z565,(R Z4234 u84 84),Z565,Z565⟩,⟨(R Z1471 u31 31),Z5055,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2511 49),Z5790,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,Z7744,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4579,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1800,(R Z5223 u84 84),Z1800,Z1800⟩,⟨(R u49 Z2719 49),(R (R Z6908 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z272,Z3813,Z272,Z272⟩,⟨(R (R Z1151 u24 24) u31 31),Z4799,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5346 u86 86),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2965,(R (R Z7192 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),Z4084,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1341,Z4957,Z1341,Z1341⟩,⟨(R u44 Z2262 44),Z5561,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u54 Z3194 54),(R (R Z7380 u40 40) u104 104),(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4280 u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1500,(R Z5074 u86 86),Z1500,Z1500⟩,⟨(R u113 Z2535 113),(R Z5860 u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3392⟩⟩,⟨⟨⟨Z161,Z3649,Z161,Z161⟩,⟨(R u113 (R u65 Z853 65) 113),Z4692,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z1833 44),(R (R Z5256 u84 84) u124 124),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u54 Z2774 54),Z6992,(R u54 Z2774 54),(R u54 Z2774 54)⟩⟩,⟨⟨(R u15 Z302 15),Z3862,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1235,Z4870,Z1235,Z1235⟩,⟨Z2083,(R (R Z5388 u86 86) u124 124),Z2083,Z2083⟩,⟨Z3009,(R (R Z7226 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z491,(R Z4126 u86 86),Z491,Z491⟩,⟨Z1382,Z4988,Z1382,Z1382⟩,⟨Z2340,(R Z5615 u124 124),Z2340,Z2340⟩,⟨(R Z3228 u118 118),Z7643,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),Z4316,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1532,Z5106,Z1532,Z1532⟩,⟨(R (R Z2593 u82 82) u118 118),Z6737,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3465,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z679,Z4358,Z679,Z679⟩,⟨(R u96 Z1542 96),(R Z5113 u124 124),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2598 49),(R (R Z6749 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z172,Z3668,Z172,Z172⟩,⟨Z925,Z4728,Z925,Z925⟩,⟨Z1854,(R Z5272 u84 84),Z1854,Z1854⟩,⟨(R u54 Z2779 54),Z6998,(R u54 Z2779 54),(R u54 Z2779 54)⟩⟩,⟨⟨(R u15 Z318 15),Z3871,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1254,(R Z4892 u124 124),Z1254,Z1254⟩,⟨(R u106 Z2113 106),(R (R Z5406 u86 86) u124 124),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3024 63),(R (R Z7232 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u106 Z498 106),Z4138,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1390 u95 95),Z4999,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2345 u111 111),Z5640,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3241 63),(R (R Z7669 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3527,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z708,Z4418,Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5160,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2654,Z6807,Z2654,Z2654⟩⟩,⟨⟨(R u1 Z200 1),Z3732,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z980,(R Z4752 u86 86),Z980,Z980⟩,⟨Z1900,(R Z5302 u84 84),Z1900,Z1900⟩,⟨(R u127 Z2852 127),(R (R Z7047 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3978,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1291,(R Z4919 u124 124),Z1291,Z1291⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5471 u124 124),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u44 Z3083 44),(R (R Z7253 u18 18) u82 82),(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4190 u84 84) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1419 u32 32),Z5031,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2382,Z5767,Z2382,Z2382⟩,⟨(R u127 Z3292 127),(R (R Z7712 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z728 15),Z4502,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z1756 106),(R (R Z5198 u84 84) u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2694 u124 124),(R (R Z6866 u40 40) u104 104),(R Z2694 u124 124),(R Z2694 u124 124)⟩⟩,⟨⟨Z249,Z3771,Z249,Z249⟩,⟨(R Z1071 u86 86),(R Z4784 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1931,(R Z5328 u86 86),Z1931,Z1931⟩,⟨(R u49 Z2932 49),(R (R Z7178 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4059 u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1324,(R Z4938 u86 86),Z1324,Z1324⟩,⟨(R (R Z2237 u108 108) u111 111),Z5546,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 Z3153 127),(R (R Z7280 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4250 u84 84),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1482,(R Z5060 u84 84),Z1482,Z1482⟩,⟨(R u49 Z2524 49),Z5804,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3333,(R (R Z7779 u40 40) u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z139,Z3613,Z139,Z139⟩,⟨(R u48 (R u15 Z765 15) 48),Z4612,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1814,(R Z5232 u84 84),Z1814,Z1814⟩,⟨(R u113 Z2745 113),(R (R Z6914 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z284,Z3829,Z284,Z284⟩,⟨(R u88 Z1159 88),Z4820,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5360 u86 86),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2978,(R (R Z7199 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨Z470,Z4100,Z470,Z470⟩,⟨(R Z1363 u31 31),Z4966,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2317 u47 47),Z5574,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3209,Z7568,Z3209,Z3209⟩⟩,⟨⟨Z618,(R Z4294 u86 86),Z618,Z618⟩,⟨Z1509,(R Z5080 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2540 113),Z6713,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z691,Z4370,Z691,Z691⟩,⟨(R u96 Z1644 96),Z5126,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2621 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z180,Z3682,Z180,Z180⟩,⟨Z941,(R Z4735 u86 86),Z941,Z941⟩,⟨(R Z1867 u104 104),(R Z5277 u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2814 63),Z7012,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3876,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1264,(R Z4903 u124 124),Z1264,Z1264⟩,⟨Z2135,(R (R Z5415 u86 86) u124 124),Z2135,Z2135⟩,⟨(R u63 Z3036 63),(R (R Z7238 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z502,Z4153,Z502,Z502⟩,⟨Z1396,Z5015,Z1396,Z1396⟩,⟨(R u48 Z2351 48),(R Z5670 u124 124),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3250 127),Z7688,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z35,Z3536,Z35,Z35⟩,⟨Z712,Z4436,Z712,Z712⟩,⟨Z1712,Z5180,Z1712,Z1712⟩,⟨Z2664,Z6825,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z213 1),Z3739,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z996 u18 18) u24 24),Z4763,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1907,(R (R Z5310 u84 84) u124 124),Z1907,Z1907⟩,⟨(R u54 Z2870 54),Z7096,(R u54 Z2870 54),(R u54 Z2870 54)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3994,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1298,(R Z4923 u84 84),Z1298,Z1298⟩,⟨(R (R u106 Z2188 106) u108 108),Z5511,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u44 Z3090 44),(R (R (R (R Z7258 u18 18) u40 40) u82 82) u104 104),(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4198 u84 84),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u96 Z1432 96),Z5044,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2392 106),Z5778,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3318,Z7719,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3577,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4510,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1783,(R (R Z5203 u84 84) u86 86),Z1783,Z1783⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R Z6894 u40 40) u104 104),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩⟩,⟨⟨Z261,Z3794,Z261,Z261⟩,⟨Z1084,(R Z4790 u86 86),Z1084,Z1084⟩,⟨(R u54 Z1943 54),(R Z5334 u86 86),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u113 Z2947 113),(R (R Z7182 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4066,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1333,(R Z4943 u86 86),Z1333,Z1333⟩,⟨(R u48 (R u44 Z2247 44) 48),Z5551,(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,⟨(R u127 Z3164 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z594,(R Z4258 u86 86),Z594,Z594⟩,⟨Z1492,(R Z5065 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2528 113),Z5810,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3352⟩⟩,⟨⟨⟨Z152,Z3635,Z152,Z152⟩,⟨(R u96 (R u79 Z787 79) 96),Z4640,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u44 Z1820 44),(R Z5238 u84 84),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u54 Z2766 54),(R (R Z6939 u40 40) u104 104),(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨(R Z294 u86 86),Z3842,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1168,Z4825,Z1168,Z1168⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5377 u86 86),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R Z2988 u42 42),(R (R Z7217 u18 18) u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z482 u42 42),Z4112,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1369,Z4973,Z1369,Z1369⟩,⟨Z2327,(R Z5579 u124 124),Z2327,Z2327⟩,⟨Z3216,Z7584,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4305 u86 86) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1519,(R (R Z5086 u86 86) u124 124),Z1519,Z1519⟩,⟨(R u49 Z2544 49),Z6720,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3514,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z695,Z4398,Z695,Z695⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5149,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2632 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z189,Z3697,Z189,Z189⟩,⟨Z963,Z4741,Z963,Z963⟩,⟨Z1871,(R (R Z5283 u84 84) u124 124),Z1871,Z1871⟩,⟨(R u127 Z2834 127),(R (R Z7037 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3881,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1271,Z4907,Z1271,Z1271⟩,⟨(R u106 Z2170 106),Z5422,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3057 127),(R (R Z7242 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z506,Z4168,Z506,Z506⟩,⟨Z1403,Z5020,Z1403,Z1403⟩,⟨Z2358,(R Z5696 u124 124),Z2358,Z2358⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),Z7693,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3542,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z717,Z4458,Z717,Z717⟩,⟨(R Z1736 u42 42),Z5186,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2668,Z6835,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1046,(R Z4770 u84 84),Z1046,Z1046⟩,⟨Z1917,(R Z5317 u86 86),Z1917,Z1917⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7121 u40 40) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u88 Z391 88),Z4028,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1307,(R Z4928 u84 84),Z1307,Z1307⟩,⟨(R u44 Z2193 44),Z5523,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3125 63),(R (R (R (R Z7265 u18 18) u40 40) u82 82) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4214 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1465,(R Z5049 u124 124),Z1465,Z1465⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z5786 u124 124),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3322,(R (R Z7734 u40 40) u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3587,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z747 79),Z4568,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1797,(R Z5219 u84 84),Z1797,Z1797⟩,⟨(R u54 (R u49 Z2707 49) 54),(R (R Z6905 u18 18) u82 82),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩⟩,⟨⟨Z268,Z3800,Z268,Z268⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z4796 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z1957,(R Z5339 u86 86),Z1957,Z1957⟩,⟨(R u113 Z2956 113),(R (R Z7189 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4074,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1338 u82 82),(R Z4949 u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u48 (R u44 Z2259 44) 48),(R Z5557 u124 124),(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,⟨Z3177,Z7333,Z3177,Z3177⟩⟩,⟨⟨Z605,(R Z4266 u86 86),Z605,Z605⟩,⟨(R Z1496 u95 95),(R (R Z5071 u84 84) u124 124),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2532 113),(R Z5835 u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3375⟩⟩,⟨⟨⟨Z158,Z3642,Z158,Z158⟩,⟨(R u49 (R u1 Z827 1) 49),Z4684,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z1827 44),(R Z5246 u84 84),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u54 Z2771 54),Z6981,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨(R Z298 u86 86),Z3855,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4865,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5384 u86 86),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u106 Z2997 106),(R (R Z7221 u18 18) u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z486,Z4120,Z486,Z486⟩,⟨Z1376,Z4978,Z1376,Z1376⟩,⟨Z2331,(R Z5586 u124 124),Z2331,Z2331⟩,⟨(R Z3225 u118 118),Z7622,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4310 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 Z1527 96),Z5093,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u113 Z2569 113),Z6728,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z704,Z4412,Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5155 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),Z6764,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3706,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z967 u84 84),Z4748,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1894,(R Z5291 u84 84),Z1894,Z1894⟩,⟨(R u127 Z2846 127),(R (R Z7042 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z353,Z3886,Z353,Z353⟩,⟨Z1286,Z4913,Z1286,Z1286⟩,⟨(R u106 Z2180 106),(R Z5429 u124 124),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3068 u124 124),(R (R Z7248 u18 18) u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4184 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1410,Z5026,Z1410,Z1410⟩,⟨Z2368,Z5758,Z2368,Z2368⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7701,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3557,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z721,Z4466,Z721,Z721⟩,⟨Z1751,(R (R Z5193 u84 84) u86 86),Z1751,Z1751⟩,⟨Z2672,(R (R Z6841 u40 40) u104 104),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z238 65),Z3764,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1064,(R Z4778 u84 84),Z1064,Z1064⟩,⟨Z1922,(R Z5324 u86 86),Z1922,Z1922⟩,⟨(R u49 Z2920 49),(R (R Z7173 u18 18) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z4052,Z406,Z406⟩,⟨Z1317,(R Z4934 u84 84),Z1317,Z1317⟩,⟨Z2230,(R Z5530 u124 124),Z2230,Z2230⟩,⟨(R u63 Z3140 63),(R (R (R (R Z7272 u18 18) u40 40) u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4242 u84 84),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1478,(R Z5056 u124 124),Z1478,Z1478⟩,⟨(R u49 Z2514 49),Z5791,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R (R Z7750 u40 40) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3594,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u15 Z759 15),(R Z4582 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,(R Z5225 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2738 113),(R (R Z6909 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z273,Z3823,Z273,Z273⟩,⟨(R (R Z1153 u24 24) u31 31),Z4814,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R Z1972 u104 104),(R Z5349 u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2966,(R (R Z7193 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z452 65),Z4086,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1343,Z4958,Z1343,Z1343⟩,⟨(R u44 (R Z2266 u42 42) 44),Z5563,(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,⟨(R u54 Z3195 54),Z7412,(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4282 u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1505,(R Z5075 u86 86),Z1505,Z1505⟩,⟨(R u113 Z2536 113),Z5861,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3393⟩⟩,⟨⟨⟨Z163,Z3651,Z163,Z163⟩,⟨(R u113 (R u65 Z856 65) 113),Z4700,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1834,(R Z5257 u84 84),Z1834,Z1834⟩,⟨(R u54 Z2775 54),Z6993,(R u54 Z2775 54),(R u54 Z2775 54)⟩⟩,⟨⟨(R u15 Z305 15),Z3864,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1236,Z4871,Z1236,Z1236⟩,⟨(R Z2107 u42 42),(R Z5389 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3010 106),(R (R Z7227 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4128 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1383,(R Z4989 u124 124),Z1383,Z1383⟩,⟨Z2341,Z5616,Z2341,Z2341⟩,⟨(R Z3229 u118 118),(R (R Z7645 u40 40) u104 104),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4318,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1533,Z5107,Z1533,Z1533⟩,⟨Z2594,Z6738,Z2594,Z2594⟩,Z3460⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37902 ok37902)
