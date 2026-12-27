import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s34721 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 9003056034351061729318) (lf 57349)) (node (lf 1368227) (lf 963883583041880142) (lf 1368227) (lf 1368227)) (node (lf 99739700883462732043010058) (lf 981884780365316150) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429788193594314408012) (lf 1099000919389798492) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 2885787659) (lf 3195205) (lf 909828285704781880) (lf 2885787659)) (node (lf 12953444497) (lf 9298167898639304491024) (lf 12953444497) (lf 12953444497)) (node (lf 134155184259268) (lf 14965997631) (lf 134155184259268) (lf 134155184259268)) (node (lf 16846315731) (lf 891787497708158984) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187983) (lf 3342697) (lf 1098987168514900038) (lf 1187983)) (node (lf 1515577) (lf 98961147199528) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 122608700391444) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775456441) (lf 1062926485121630220) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8043618171440365453450) (lf 100066497314856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 123157785346106) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 122610311200828) (lf 7852564549) (lf 7852564549)) (node (lf 2105591) (lf 111055640952852) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1204363) (lf 3227941) (lf 828760193877082162) (lf 1204363)) (node (lf 127005875364007) (lf 1135026965952036954) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 9298122889031309770816) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 630578720528236552) (lf 7449731119) (lf 7449731119))) (node (node (lf 1155085) (lf 3342667) (lf 990899676335603772) (lf 1155085)) (node (lf 102816619602099) (lf 105563585773596) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038389123694614) (lf 1004411577682149384) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641320629) (lf 8117477194329896861704) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013756563) (lf 3342709) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023593) (lf 117653516156968) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826911) (lf 134155384815636) (lf 1826911) (lf 1826911)) (node (lf 8255332411) (lf 8707773006888699510796) (lf 8255332411) (lf 8255332411))) (node (node (lf 121506840682637) (lf 13826023502) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 16107044940) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 1004423676336767044) (lf 15638257863) (lf 15638257863)) (node (lf 8658067569) (lf 1044943972181000212) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9463472261) (lf 3440943) (lf 9002893911361545863218) (lf 9463472261)) (node (lf 10920940896786378440712) (lf 95667175669776) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13893197967) (lf 1008926169741606988) (lf 13893197967) (lf 13893197967)) (node (lf 1657386792662171752) (lf 6567788562548890320904) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 79174300680324) (lf 3490135) (lf 134148203937852) (lf 79174300680324)) (node (lf 64324987412501) (lf 9298023790048298139676) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 122604941901836) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147479) (lf 909804095509004300) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159239) (lf 3408255) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 1135039055815114792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304993) (lf 1004411579963850794) (lf 15101304993) (lf 15101304993)) (node (lf 68727329366077) (lf 91263491948564) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778255) (lf 927848737299611694) (lf 778255) (lf 778255)) (node (lf 12027736546106338197510) (lf 136354072559706) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803303) (lf 1062958370959122502) (lf 136905372803303) (lf 136905372803303)) (node (lf 17248952545) (lf 765703200144965670) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 882806686598266936) (lf 13355786375)) (node (lf 1433647) (lf 8264952072126085890064) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 9150593980134220103758) (lf 63228026216531) (lf 63228026216531)) (node (lf 2105585) (lf 801715504489578504) (lf 2105585) (lf 2105585))) (node (node (lf 11745222795) (lf 3375457) (lf 945863679793578052) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 9298275991627431346204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 990868890211549196) (lf 120410684874907) (lf 120410684874907)) (node (lf 2039929) (lf 9002812825677532119052) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028833030733832) (lf 1116999919636250640) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 68723570860061) (lf 119858847760436) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 101159298105400) (lf 1892547) (lf 1892547)) (node (lf 1153060609606975708) (lf 990889780730806292) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 2214830097) (lf 1116999922186387510) (lf 2214830097) (lf 2214830097)) (node (lf 1908933) (lf 8265006135112823734324) (lf 1908933) (lf 1908933)) (node (lf 16846266603) (lf 1004423677276291154) (lf 16846266603) (lf 16846266603)) (node (lf 3227913) (lf 1044926379994873894) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155655) (lf 3440925) (lf 7231952432688632627242) (lf 155655)) (node (lf 6778429481) (lf 1117005970372755534) (lf 6778429481) (lf 6778429481)) (node (lf 129207314800843) (lf 9150566947541339553850) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091621) (lf 1099005867393450088) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5033385995) (lf 3342661) (lf 990893079266000952) (lf 5033385995)) (node (lf 12886327440) (lf 837755296490520604) (lf 12886327440) (lf 12886327440)) (node (lf 134155184259268) (lf 74773166194696) (lf 134155184259268) (lf 134155184259268)) (node (lf 2007157) (lf 990866690986704904) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 3342701) (lf 1062960569982320714) (lf 10805715085)) (node (lf 35737953558569) (lf 1116992771199516712) (lf 35737953558569) (lf 35737953558569)) (node (lf 12839492374438441861148) (lf 122609103093780) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303956185273) (lf 7748515293456293724172) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537051025421) (lf 136350381572136) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664705601568) (lf 12885524544) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443580645) (lf 134148203995196) (lf 16443580645) (lf 16443580645)) (node (lf 2056439) (lf 127550328635412) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 97862440943666) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 1117024662070427760) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59929625468941) (lf 9150593972437638709312) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194287) (lf 747672307484491784) (lf 16175194287) (lf 16175194287))) (node (node (lf 42332338626565) (lf 3440975) (lf 909835981346619452) (lf 42332338626565)) (node (lf 133603213631667) (lf 119857237147676) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116066455) (lf 1004418174752014344) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028069) (lf 8117513223126915891208) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1946329107) (lf 3449251) (lf 1946329107) (lf 1946329107)) (node (lf 136901614297269) (lf 136347495530536) (lf 136901614297269) (lf 136901614297269)) (node (lf 778319) (lf 122606687060006) (lf 778319) (lf 778319)) (node (lf 16980599003) (lf 990868890010189836) (lf 16980599003) (lf 16980599003))) (node (node (lf 990879889489084556) (lf 15033720928) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1459208065340948484) (lf 119860592590926) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16577781959) (lf 1062972120760156228) (lf 16577781959) (lf 16577781959)) (node (lf 8658034785) (lf 1062960569982205972) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1105927) (lf 3227955) (lf 9002920932959310135346) (lf 1105927)) (node (lf 1342130966965370923) (lf 105562780467216) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1843407) (lf 1080987063388209228) (lf 1843407) (lf 1843407)) (node (lf 132507192107241) (lf 747672310840082440) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1171471) (lf 3293529) (lf 1062977062656868412) (lf 1171471)) (node (lf 4094074901) (lf 1008892084881031196) (lf 4094074901) (lf 4094074901)) (node (lf 67626072694859) (lf 122604942229516) (lf 67626072694859) (lf 67626072694859)) (node (lf 7986798647) (lf 1098955282677137420) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675913) (lf 3539327) (lf 1543675913) (lf 1543675913)) (node (lf 138001260109979) (lf 113261375242286) (lf 138001260109979) (lf 138001260109979)) (node (lf 942181) (lf 1044957720505810986) (lf 942181) (lf 942181)) (node (lf 114852675792889672658419772) (lf 1044926379994693652) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1319055) (lf 1116999921649516590) (lf 1319055) (lf 1319055)) (node (lf 13893165191) (lf 138553498501216) (lf 13893165191) (lf 13893165191)) (node (lf 16175145189) (lf 945866978798223434) (lf 16175145189) (lf 16175145189)) (node (lf 3162371) (lf 8707664934791293583398) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355901063) (lf 3522875) (lf 990893079265771576) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 963849490866470928) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12470512451469747699730) (lf 9298140915524447191126) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852679219) (lf 8117369107938839773192) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 3490145) (lf 1044942872669519940) (lf 13892968591)) (node (lf 135802102669491) (lf 12482723880) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 1062926485121916940) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528306077753) (lf 828739303156154380) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107144219) (lf 13087506460) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 138550545711156) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925283) (lf 1004411580903374904) (lf 1925283) (lf 1925283)) (node (lf 1056891) (lf 101159096746004) (lf 1056891) (lf 1056891))) (node (node (lf 532513) (lf 1008913531397734458) (lf 532513) (lf 532513)) (node (lf 127556637982856) (lf 981883680853688372) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943787) (lf 1062972121699680338) (lf 16040943787) (lf 16040943787)) (node (lf 3244301) (lf 882796792335859750) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 93464394432554) (lf 1138821)) (node (lf 160535408967684) (lf 1008923977362178134) (lf 160535408967684) (lf 160535408967684)) (node (lf 1053955576127045770) (lf 1008911876090331200) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 138554573168874) (lf 6124949611188743929864) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11476770955) (lf 3260743) (lf 8560280143281303289912) (lf 11476770955)) (node (lf 131954281660560) (lf 963856087935942684) (lf 131954281660560) (lf 131954281660560)) (node (lf 65426915254355) (lf 801715506838388744) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727597867061) (lf 7453367386077380771848) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 3457393) (lf 1044950569250914386) (lf 1204243)) (node (lf 66524279136297) (lf 1135009369000722472) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353243) (lf 14965997588) (lf 16980353243) (lf 16980353243)) (node (lf 1121531563521933496) (lf 8707745985290935238668) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569877) (lf 12080144436) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231119008) (lf 123158187999296) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443547845) (lf 909834883244310596) (lf 16443547845) (lf 16443547845)) (node (lf 2023663) (lf 945863679390810132) (lf 2023663) (lf 2023663)))) (node (node (node (lf 73733) (lf 3457321) (lf 1098976173398392882) (lf 73733)) (node (lf 7046766631) (lf 6641530507245635469328) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 1008919572671742028) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 882780298318872584) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797105876965343236) (lf 3162451) (lf 945866977925742652) (lf 9887797105876965343236)) (node (lf 8929061900174174208146) (lf 138548935098396) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1108007568553853078) (lf 1004423672310235144) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641205941) (lf 1098953083654438920) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10182836931262867980292) (lf 3219847) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1116998273120780468) (lf 1008923970718318632) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827023) (lf 1004418176765280294) (lf 1827023) (lf 1827023)) (node (lf 16846250203) (lf 8560280119092047478796) (lf 16846250203) (lf 16846250203))) (node (node (lf 270359) (lf 16107724912) (lf 270359) (lf 270359)) (node (lf 1876165) (lf 138552290541646) (lf 1876165) (lf 1876165)) (node (lf 1908841) (lf 945864779774967878) (lf 1908841) (lf 1908841)) (node (lf 8657838145) (lf 127550328864788) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 1044932977064869938) (lf 4764803079)) (node (lf 129205167055019) (lf 119856431841296) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101190289) (lf 1135039055815114828) (lf 15101190289) (lf 15101190289)) (node (lf 1974511) (lf 9002758780282980319240) (lf 1974511) (lf 1974511))) (node (node (lf 5301739535) (lf 3440987) (lf 7748524331441874059332) (lf 5301739535)) (node (lf 93091568025198314593337364) (lf 7896134290838605381660) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357961242) (lf 1004411577950584844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130775) (lf 7231871351402665394188) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825377289) (lf 13087408144) (lf 3825377289) (lf 3825377289)) (node (lf 1126004372998078618) (lf 136351119769646) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13060808272824844976194) (lf 1004410480989077554) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 139105067245789) (lf 93462515236884) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1564827) (lf 1135006070465912884) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 810743595539005486) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 1004423676739420234) (lf 1925227) (lf 1925227)) (node (lf 3252619) (lf 8560118003799113007142) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1140924423) (lf 3375425) (lf 7305793459875714990136) (lf 1140924423)) (node (lf 11745452175) (lf 1134986279256686608) (lf 11745452175) (lf 11745452175)) (node (lf 14430134419) (lf 8855446081551400173658) (lf 14430134419) (lf 14430134419)) (node (lf 8255332403) (lf 7231952413996934955016) (lf 8255332403) (lf 8255332403))) (node (node (lf 18143082815497) (lf 3195235) (lf 8707854102468317904964) (lf 18143082815497)) (node (lf 100617327796375) (lf 14362001448) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817037) (lf 122606686879764) (lf 53332555817037) (lf 53332555817037)) (node (lf 113643749955258445950943320) (lf 9002839847275296391180) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537361547) (lf 963877533110681628) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 117659958689846) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 1098979471933562936) (lf 1876069) (lf 1876069)) (node (lf 1056831) (lf 945857082320945172) (lf 1056831) (lf 1056831))) (node (node (lf 6510092321) (lf 113262784528460) (lf 6510092321) (lf 6510092321)) (node (lf 43435877294091) (lf 8265069185507607035956) (lf 43435877294091) (lf 43435877294091)) (node (lf 9224444023324234301610) (lf 127558314950744) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440913) (lf 891803991590617126) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 9002893906963499352106) (lf 1138823)) (node (lf 56628540137479) (lf 1135024766928781398) (lf 56628540137479) (lf 56628540137479)) (node (lf 59928551710789) (lf 7896134310629814681664) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211051) (lf 630578718649188360) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476885643) (lf 3195211) (lf 891820483057057852) (lf 11476885643)) (node (lf 32439150206995) (lf 1134992876326158364) (lf 32439150206995) (lf 32439150206995)) (node (lf 65426781003847) (lf 74773166522376) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936101522781798452) (lf 8707745983091911983112) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5570453523) (lf 3178869) (lf 1099005860212703320) (lf 5570453523)) (node (lf 3825639465) (lf 1080969471201902632) (lf 3825639465) (lf 3825639465)) (node (lf 15101304989) (lf 127558314950676) (lf 15101304989) (lf 15101304989)) (node (lf 8389615731) (lf 8707754992490189996044) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280076) (lf 13087801408) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 614467) (lf 13825065036) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 107758045659199) (lf 7047274535) (lf 7047274535)) (node (lf 1958079) (lf 1062957271447273492) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630618117) (lf 3260715) (lf 882803389405626418) (lf 4630618117)) (node (lf 3825541129) (lf 9664004112) (lf 3825541129) (lf 3825541129)) (node (lf 12322920488879339945998) (lf 1008923970718318668) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946281) (lf 1044909887320129544) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321394720907) (lf 3293523) (lf 1044950569250865212) (lf 86321394720907)) (node (lf 4094074931) (lf 8264952078723155656732) (lf 4094074931) (lf 4094074931)) (node (lf 8120901719) (lf 1062972116733624328) (lf 8120901719) (lf 8120901719)) (node (lf 16980549813) (lf 801717702841499660) (lf 16980549813) (lf 16980549813))) (node (node (lf 3691175955) (lf 3506557) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 1080987063388209192) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095537184) (lf 1062972118746890278) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2072701) (lf 9003056020057410568204) (lf 2072701) (lf 2072701))) (node (node (lf 221207) (lf 16912769148) (lf 221207) (lf 221207)) (node (lf 47834057990151) (lf 136353804124246) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642281) (lf 990900776048754758) (lf 66528037642281) (lf 66528037642281)) (node (lf 17249050817) (lf 1062970465587003412) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4765048839) (lf 3473719) (lf 9003001997752602951730) (lf 4765048839)) (node (lf 1053944579064422562) (lf 138548129792016) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1974417) (lf 9150548944137946316878) (lf 1974417) (lf 1974417)) (node (lf 17248952557) (lf 765686709349597192) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956875) (lf 3178845) (lf 8117477227315245695044) (lf 9731956875)) (node (lf 16376045746) (lf 9298122869240100470812) (lf 16376045746) (lf 16376045746)) (node (lf 121510733439131) (lf 1004418175020449804) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 8707610877302113878028) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450144256008) (lf 927848735286345744) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 35738222026781) (lf 105565196386356) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 1044957721042681906) (lf 1876163) (lf 1876163)) (node (lf 141304224653533) (lf 882803388063301652) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1564815) (lf 107214598144054) (lf 1564815) (lf 1564815)) (node (lf 13356277897) (lf 819754093328646196) (lf 13356277897) (lf 13356277897)) (node (lf 7315742763) (lf 1062972121162809418) (lf 7315742763) (lf 7315742763)) (node (lf 3326211) (lf 891803990382575654) (lf 3326211) (lf 3326211)))) (node (node (node (lf 79174032212100) (lf 3506497) (lf 8117450199120411656248) (lf 79174032212100)) (node (lf 16040452239) (lf 9150548910053085855760) (lf 16040452239) (lf 16040452239)) (node (lf 14832787653) (lf 9298240000213807661152) (lf 14832787653) (lf 14832787653)) (node (lf 16443662547) (lf 8560117987306438590472) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971784716) (lf 3342691) (lf 909835982286176326) (lf 1224996691971784716)) (node (lf 9076653869361651925158) (lf 16643981352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398229021) (lf 101161445556244) (lf 51133398229021) (lf 51133398229021)) (node (lf 113643749955258445145505848) (lf 945832893065166860) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111123) (lf 1116999920441557020) (lf 14698111123) (lf 14698111123)) (node (lf 1581247) (lf 138550679928886) (lf 1581247) (lf 1581247)) (node (lf 860261) (lf 122608834625596) (lf 860261) (lf 860261)) (node (lf 909407) (lf 1062950674377408532) (lf 909407) (lf 909407))) (node (node (lf 12953329809) (lf 123158389325900) (lf 12953329809) (lf 12953329809)) (node (lf 58829979639883) (lf 9298167918430513791028) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930637) (lf 1044956066809110620) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424531) (lf 1062940778773020710) (lf 3424531) (lf 3424531)))))) (node (node (node (node (node (lf 90117) (lf 3424537) (lf 7231925411090868355114) (lf 90117)) (node (lf 1400995) (lf 981897981551394894) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 1116992771199696950) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788191944845590604) (lf 1062977062656868447) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5033271307) (lf 3227973) (lf 8117477220718175928376) (lf 5033271307)) (node (lf 16174817455) (lf 10469310492) (lf 16174817455) (lf 16174817455)) (node (lf 14765670596) (lf 127558314950719) (lf 14765670596) (lf 14765670596)) (node (lf 16846315699) (lf 909801896486076424) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940489) (lf 3178861) (lf 8707809069770579001418) (lf 9731940489)) (node (lf 35737953558581) (lf 1135006070465789992) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718491165) (lf 108858027065364) (lf 68725718491165) (lf 68725718491165)) (node (lf 141303956283625) (lf 1098955282677465100) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286173) (lf 102265520603176) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568160) (lf 131953878499386) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 958565) (lf 127550328660028) (lf 958565) (lf 958565)) (node (lf 2105583) (lf 115454224334868) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1335435) (lf 3260709) (lf 8707691962986127622194) (lf 1335435)) (node (lf 819750800901554310) (lf 1080987068958376032) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59929625468997) (lf 8265123235300205346880) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 8117197971152999383048) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944059559947) (lf 3391821) (lf 1044942872669356092) (lf 15944059559947)) (node (lf 100617462112403) (lf 10469605404) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116164807) (lf 909801897895477256) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549875) (lf 8560199052099731406856) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161240211) (lf 3252619) (lf 14161240211) (lf 14161240211)) (node (lf 8120705081) (lf 119852807847976) (lf 8120705081) (lf 8120705081)) (node (lf 794719) (lf 1004396186532397094) (lf 794719) (lf 794719)) (node (lf 8255135803) (lf 9002920912068589207564) (lf 8255135803) (lf 8255135803))) (node (node (lf 87971467575436) (lf 14362632278) (lf 87971467575436) (lf 87971467575436)) (node (lf 1728707) (lf 16643981388) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 1044942872669577284) (lf 15638257831) (lf 15638257831)) (node (lf 8658067553) (lf 1098987168514752532) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 891810588660383794) (lf 13221568645)) (node (lf 1400875) (lf 98965710602256) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 1080983764853276748) (lf 16040714439) (lf 16040714439)) (node (lf 1657395039200723052) (lf 6789149491433807593480) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 85771571798154) (lf 3178841) (lf 1044956066809086012) (lf 85771571798154)) (node (lf 4094107701) (lf 927827290380402716) (lf 4094107701) (lf 4094107701)) (node (lf 67626206978131) (lf 1004393985764278284) (lf 67626206978131) (lf 67626206978131)) (node (lf 8121147447) (lf 76971719688204) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642887) (lf 3441023) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 98967723868206) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564941984) (lf 93464864423978) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 68727329235005) (lf 882796790993436692) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86441664369572614215221262) (lf 963877534318641198) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 138553095848026) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145191) (lf 1062972120894373958) (lf 16175145191) (lf 16175145191)) (node (lf 17248952513) (lf 8560054953404329705510) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 891813885987225656) (lf 11208351879)) (node (lf 25841409253391) (lf 9297969740255699828752) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618214931) (lf 9298167932724164952142) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990771) (lf 7231925392399170682888) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 3408225) (lf 8560235113882099269700) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 11677319208) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 1004423672578670604) (lf 138003407790235) (lf 138003407790235)) (node (lf 66528440393833) (lf 828739301277106188) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269787) (lf 1135014318145765392) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 123157382692916) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892515) (lf 122607895019576) (lf 1892515) (lf 1892515)) (node (lf 1153060609606910172) (lf 1044932977064558612) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 4362346525) (lf 1135014320695902262) (lf 4362346525) (lf 4362346525)) (node (lf 1613961) (lf 9150449850652492824628) (lf 1613961) (lf 1613961)) (node (lf 15906726091) (lf 1044950569250971730) (lf 15906726091) (lf 15906726091)) (node (lf 3293449) (lf 1062940778772791334) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3473693) (lf 7453313361573549899818) (lf 155659)) (node (lf 160535408967720) (lf 1135020368882270286) (lf 160535408967720) (lf 160535408967720)) (node (lf 129207314768011) (lf 927847081589702720) (lf 129207314768011) (lf 129207314768011)) (node (lf 1135039063399416036) (lf 1099008059235991647) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5033517067) (lf 3162439) (lf 1044936275599753272) (lf 5033517067)) (node (lf 16107700398) (lf 864776894657396764) (lf 16107700398) (lf 16107700398)) (node (lf 16376365252) (lf 122604673466376) (lf 16376365252) (lf 16376365252)) (node (lf 68727597867123) (lf 1044909887320457224) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1187981) (lf 3285391) (lf 8707854105766852788298) (lf 1187981)) (node (lf 4362543159) (lf 1135007169977434152) (lf 4362543159) (lf 4362543159)) (node (lf 15101305051) (lf 115455096930324) (lf 15101305051) (lf 15101305051)) (node (lf 1153058410315284712) (lf 882782498684698636) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18143888187405) (lf 11678277678) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705568800) (lf 113262583201856) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241477) (lf 134155384815676) (lf 15638241477) (lf 15638241477)) (node (lf 2056431) (lf 129749620326420) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3211559) (lf 990889780730888242) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1135043458626453624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249052438445024641036) (lf 9298167925027583557696) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040943823) (lf 801715503818244104) (lf 16040943823) (lf 16040943823))) (node (node (lf 42333143965709) (lf 3457359) (lf 108857557303356) (lf 42333143965709)) (node (lf 6863008549520194945170) (lf 123155772080156) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553951430) (lf 74773166751752) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980582645) (lf 8560235080896750436360) (lf 16980582645) (lf 16980582645))) (node (node (lf 1946329093) (lf 3506553) (lf 1946329093) (lf 1946329093)) (node (lf 136902151184567) (lf 138546787221544) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843423) (lf 1004410480183771174) (lf 1843423) (lf 1843423)) (node (lf 16980598971) (lf 1044912086343942156) (lf 16980598971) (lf 16980598971))) (node (node (lf 120956816408716) (lf 15033983072) (lf 120956816408716) (lf 120956816408716)) (node (lf 11953940561512599404548) (lf 123159127523406) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781927) (lf 1098986069003329604) (lf 16577781927) (lf 16577781927)) (node (lf 8658034753) (lf 1098989367538040852) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1006706695) (lf 3277107) (lf 945853784188928050) (lf 1006706695)) (node (lf 1342130966160039946) (lf 9664299024) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1974479) (lf 1117015860944044108) (lf 1974479) (lf 1974479)) (node (lf 16175194349) (lf 8117315064743311228936) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140973579) (lf 3342681) (lf 1099005860212703292) (lf 1140973579)) (node (lf 7852236853) (lf 1080949679992700956) (lf 7852236853) (lf 7852236853)) (node (lf 50033349713947) (lf 882782499154460684) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986667575) (lf 6567788564747913576460) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972877333) (lf 1335363) (lf 5972877333) (lf 5972877333)) (node (lf 138001260044443) (lf 117659421818926) (lf 138001260044443) (lf 138001260044443)) (node (lf 876647) (lf 1098971775352168490) (lf 876647) (lf 876647)) (node (lf 114852675792889672658288700) (lf 1098969576328445972) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826977) (lf 1135014320159031342) (lf 1826977) (lf 1826977)) (node (lf 15503909063) (lf 136355548954736) (lf 15503909063) (lf 15503909063)) (node (lf 16712016101) (lf 111057050468426) (lf 16712016101) (lf 16712016101)) (node (lf 3187075) (lf 9002812839971183280166) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3277117) (lf 1044936275599523896) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 981863889644388368) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512453668770955282) (lf 8855446079352376918102) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986896979) (lf 8707664918298619166728) (lf 7986896979) (lf 7986896979))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 1062957271447437380) (lf 7600842263877932630150)) (node (lf 101717107859607) (lf 12885426216) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 1062972117002059788) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528305946681) (lf 8117396131735627300876) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3959644179) (lf 878301993364799516) (lf 3959644179) (lf 3959644179)) (node (lf 11658630518499585720348) (lf 105565330604086) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1990851) (lf 101160975851576) (lf 1990851) (lf 1990851)) (node (lf 1056887) (lf 882806686598234132) (lf 1056887) (lf 1056887))) (node (node (lf 794657) (lf 1116994973108994106) (lf 794657) (lf 794657)) (node (lf 1663051) (lf 1008905279020564532) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 120952655151192) (lf 16846250187) (lf 16846250187)) (node (lf 3293453) (lf 8560172046994641551398) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 1044928579018129450) (lf 1204357)) (node (lf 1368103) (lf 1080981571400237142) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 1080969471202000960) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 138554371817700) (lf 6272523563778688778248) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624254603) (lf 3293511) (lf 8707854095871248138296) (lf 13624254603)) (node (lf 16107700368) (lf 1008892084880736284) (lf 16107700368) (lf 16107700368)) (node (lf 48934106587159) (lf 828737104602660872) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724936103172250681444) (lf 882780299661443080) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422724115) (lf 3482023) (lf 1044956066809086040) (lf 3422724115)) (node (lf 8120639543) (lf 105558217064488) (lf 8120639543) (lf 8120639543)) (node (lf 14832853149) (lf 120952655151124) (lf 14832853149) (lf 14832853149)) (node (lf 1153058410315186360) (lf 9002893890470824935436) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51131384569869) (lf 12215148598) (lf 51131384569869) (lf 51131384569869)) (node (lf 1597507) (lf 131954281152576) (lf 1597507) (lf 1597507)) (node (lf 1099008067021611204) (lf 1004413780731969604) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2023647) (lf 107758045659156) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 7305793456577180106802) (lf 4630585349)) (node (lf 31338833174537) (lf 7084252365015470014480) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028197556295) (lf 1117005965339246668) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 909801896485748744) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887797112474236461066) (lf 3195219) (lf 990902974870536252) (lf 9887797112474236461066)) (node (lf 8929061901273685835922) (lf 810733699934355484) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 1044909887320743944) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712114357) (lf 8560280116893024223240) (lf 16712114357) (lf 16712114357))) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (node (lf 136351858475188) (lf 1117010363385823272) (lf 136351858475188) (lf 136351858475188)) (node (lf 1843297) (lf 122606687289382) (lf 1843297) (lf 1843297)) (node (lf 16846250171) (lf 8707854071681992327180) (lf 16846250171) (lf 16846250171))) (node (node (lf 270351) (lf 16644333688) (lf 270351) (lf 270351)) (node (lf 1613957) (lf 119861129461846) (lf 1613957) (lf 1613957)) (node (lf 66528037642343) (lf 1004418178912763974) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249050873) (lf 129749620555796) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 1062947375842787378) (lf 2617368583)) (node (lf 129204361715851) (lf 123154966773776) (lf 129204361715851) (lf 129204361715851)) (node (lf 16174932113) (lf 1135043453861691468) (lf 16174932113) (lf 16174932113)) (node (lf 16175177961) (lf 6789167505832317108232) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301723147) (lf 3473755) (lf 8707755023276515573828) (lf 5301723147)) (node (lf 134702591025331) (lf 8265069172313467502620) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357895706) (lf 909804096918732812) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130743) (lf 7453232280287582666764) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972860937) (lf 878297594512916496) (lf 5972860937) (lf 5972860937)) (node (lf 1126004372998013082) (lf 138550143057966) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892581) (lf 1004411580500721714) (lf 1892581) (lf 1892581)) (node (lf 139105067180253) (lf 1098971775351734292) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1826971) (lf 1135014320561684532) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 837765193303277614) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 1044946171204460618) (lf 7449976939) (lf 7449976939)) (node (lf 3285391) (lf 8707691956389057855526) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1140924421) (lf 3408193) (lf 7453367412465659838520) (lf 1140924421)) (node (lf 16040452267) (lf 7896134284241535614992) (lf 16040452267) (lf 16040452267)) (node (lf 16309248211) (lf 9150593986731289870426) (lf 16309248211) (lf 16309248211)) (node (lf 7718199347) (lf 7453313342881852227592) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035172900632860393480) (lf 3228003) (lf 8707908145663846449220) (lf 10035172900632860393480)) (node (lf 135801968418983) (lf 14630469672) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 122606955347988) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445950943288) (lf 882782497342455820) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 981891931620196380) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 123157516910646) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 107758515421244) (lf 7315726437) (lf 7315726437)) (node (lf 1007735) (lf 101160975794196) (lf 1007735) (lf 1007735))) (node (node (lf 10805813393) (lf 117660831105100) (lf 10805813393) (lf 10805813393)) (node (lf 58829979623499) (lf 9298086853637220974644) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941613) (lf 129749620613208) (lf 1941613) (lf 1941613)) (node (lf 3457297) (lf 7748542329347709157414) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 1044928579018358826) (lf 1204359)) (node (lf 10847144907794660253702) (lf 1008926176385433690) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 42336231399437) (lf 8265105220901695832128) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 7231754255613330292744) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624369291) (lf 3244363) (lf 909834881834975292) (lf 13624369291)) (node (lf 63225878454323) (lf 95667980976156) (lf 63225878454323) (lf 63225878454323)) (node (lf 47834326425623) (lf 882780300131205128) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724936103172250566708) (lf 9002893888271801679880) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 82814444134824463330082835) (lf 3195253) (lf 1099008059235991640) (lf 82814444134824463330082835)) (node (lf 66524279119913) (lf 1116998268757737512) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103322218653) (lf 129749620613140) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615707) (lf 7748542315054057996300) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663780156267462668) (lf 1335372) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 14362001484) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 107758515585092) (lf 6912794663) (lf 6912794663)) (node (lf 1827007) (lf 1098986069003108372) (lf 1827007) (lf 1827007)))) (node (node (node (lf 172037) (lf 3309867) (lf 8117450195821876772914) (lf 172037)) (node (lf 7046897705) (lf 79169937801232) (lf 7046897705) (lf 7046897705)) (node (lf 12322920488879339913230) (lf 1080981565829988428) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926084186217) (lf 1062924286098046984) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 86321394720901) (lf 3342675) (lf 120952453791804) (lf 86321394720901)) (node (lf 33538661834773) (lf 9297969746852769595420) (lf 33538661834773) (lf 33538661834773)) (node (lf 8120967257) (lf 1098953083654496264) (lf 8120967257) (lf 8120967257)) (node (lf 16443547829) (lf 828739301008375820) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838921751) (lf 3539325) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 1117015860944044072) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 1099000915765919782) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727732084845) (lf 9003074034455920082956) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 221199) (lf 16913031292) (lf 221199) (lf 221199)) (node (lf 56630687883271) (lf 138552827412566) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282196226605860044900) (lf 1004423676470984774) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249018097) (lf 1062977062656868372) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 8707908135768241799218) (lf 9597689991)) (node (lf 1053937981793255562) (lf 810727102864588816) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16175079569) (lf 8265123242996786741326) (lf 16175079569) (lf 16175079569)) (node (lf 1974509) (lf 8117333079141820743688) (lf 1974509) (lf 1974509))) (node (node (lf 9731956871) (lf 3277149) (lf 8560199085085080240196) (lf 9731956871)) (node (lf 16376070325) (lf 8265123215508996046876) (lf 16376070325) (lf 16376070325)) (node (lf 138003542139083) (lf 76971720040460) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577781943) (lf 7231889365801174908940) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573015638220111880) (lf 963877532305375248) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 68723839311931) (lf 12080218164) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 1098976173398417458) (lf 1876131) (lf 1876131)) (node (lf 139104664527069) (lf 891810587452260372) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1826959) (lf 1008913531129298998) (lf 1826959) (lf 1826959)) (node (lf 1908935) (lf 9150404814656219037748) (lf 1908935) (lf 1908935)) (node (lf 8255266891) (lf 1098989367538212938) (lf 8255266891) (lf 8255266891)) (node (lf 3350935) (lf 909818389160493094) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1138699) (lf 3522881) (lf 8560172056890246201400) (lf 1138699)) (node (lf 96218744414351) (lf 8265123208911926280208) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482323) (lf 9298276029010826690656) (lf 16443482323) (lf 16443482323)) (node (lf 16443662515) (lf 8707691939896383438856) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971784712) (lf 3178857) (lf 8707773038774536716358) (lf 1224996691971784712)) (node (lf 9076653869361651925142) (lf 16912449576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 122607894986772) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955257345633878072) (lf 76971720015884) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550627467) (lf 1135014318951071772) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 105565599039546) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 111057050353724) (lf 7852630117) (lf 7852630117)) (node (lf 909375) (lf 1098979471933243412) (lf 909375) (lf 909375))) (node (node (lf 15100813457) (lf 131954482479180) (lf 15100813457) (lf 15100813457)) (node (lf 50033081278475) (lf 864791189114060854) (lf 50033081278475) (lf 50033081278475)) (node (lf 110016824881924623630630988) (lf 1044957723861254236) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3178773) (lf 1098969576328855590) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3490073) (lf 9002812842170206535722) (lf 155653)) (node (lf 1466531) (lf 1008919579315667022) (lf 1466531) (lf 1466531)) (node (lf 99740291233316286277107722) (lf 981886979388571706) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314358860) (lf 1062977070374420584) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 2885804043) (lf 3260741) (lf 8707773031077955321912) (lf 2885804043)) (node (lf 16174669969) (lf 810733698323644444) (lf 16174669969) (lf 16174669969)) (node (lf 16376365266) (lf 630578720997998600) (lf 16376365266) (lf 16376365266)) (node (lf 16309182643) (lf 945830694041911304) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940489) (lf 3244397) (lf 990902974870650954) (lf 9731940489)) (node (lf 31339772813353) (lf 864791188308672552) (lf 31339772813353) (lf 31339772813353)) (node (lf 12839492374438441861196) (lf 122608834625556) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 141303956283577) (lf 7305793435686459179020) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15944730714125) (lf 113260637044776) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705601592) (lf 136351925076026) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 827461) (lf 127558314950716) (lf 827461) (lf 827461)) (node (lf 2105567) (lf 5906071572) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597579) (lf 3309861) (lf 9002839868166017318962) (lf 1597579)) (node (lf 1035927981531652258) (lf 1117015863829921888) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132458639373) (lf 9298140903429819285568) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 8559919828922833928200) (lf 16175194343) (lf 16175194343))) (node (node (lf 42332338626571) (lf 3359055) (lf 1062957271447273532) (lf 42332338626571)) (node (lf 133602945179827) (lf 113260167282716) (lf 133602945179827) (lf 133602945179827)) (node (lf 118211661586583) (lf 1004413776705437704) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576181) (lf 8707773004689676255240) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161436819) (lf 3375481) (lf 14161436819) (lf 14161436819)) (node (lf 8120639529) (lf 123151745384488) (lf 8120639529) (lf 8120639529)) (node (lf 778331) (lf 1004400584578973734) (lf 778331) (lf 778331)) (node (lf 16980599027) (lf 8560235083095773691916) (lf 16980599027) (lf 16980599027))) (node (node (lf 990879889489084556) (lf 14362894422) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 16912449612) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1044957722250641476) (lf 16040911047) (lf 16040911047)) (node (lf 8658067521) (lf 990902974870536212) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221601413) (lf 3506479) (lf 9002902918560800620594) (lf 13221601413)) (node (lf 32438747488267) (lf 100065222246416) (lf 32438747488267) (lf 32438747488267)) (node (lf 16040714383) (lf 1117012562409111628) (lf 16040714383) (lf 16040714383)) (node (lf 1657395039200723048) (lf 747672308961034248) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 85771370446980) (lf 3211609) (lf 1062970465587003452) (lf 85771370446980)) (node (lf 3825639445) (lf 963856087936237596) (lf 3825639445) (lf 3825639445)) (node (lf 67626206978123) (lf 765688908842614796) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986896983) (lf 1044912086343385100) (lf 7986896983) (lf 7986896983))) (node (node (lf 14429905047) (lf 3473791) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 100067235512366) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 1004423674591936554) (lf 843877) (lf 843877)) (node (lf 68726792364093) (lf 909818389160312852) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319067) (lf 981891932828155950) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 131956428636256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016103) (lf 1098987168514957382) (lf 16712016103) (lf 16712016103)) (node (lf 17248821441) (lf 801731997163995174) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13355835527) (lf 3473723) (lf 945857082320977976) (lf 13355835527)) (node (lf 61026049810471) (lf 8265006115321614434320) (lf 61026049810471) (lf 61026049810471)) (node (lf 12470512453668972421186) (lf 8265123247394833252438) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255348851) (lf 7305712368694143107080) (lf 8255348851) (lf 8255348851))) (node (node (lf 11745222791) (lf 3440993) (lf 8707809066472044118084) (lf 11745222791)) (node (lf 101717107957927) (lf 12080021544) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 1044912086343999500) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440295513) (lf 7231952416195958210572) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1946378251) (lf 10940022812) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311925) (lf 131953475846196) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990891) (lf 882806686598291512) (lf 1990891) (lf 1990891)) (node (lf 1139548161054703836) (lf 1062947375842476052) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 6509830173) (lf 864793393975787578) (lf 6509830173) (lf 6509830173)) (node (lf 15637979273) (lf 927840484519936052) (lf 15637979273) (lf 15637979273)) (node (lf 15906726059) (lf 1044957723190165586) (lf 15906726059) (lf 15906726059)) (node (lf 3178765) (lf 1098969576328626214) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 9518817189505810874372) (lf 3490077) (lf 828755795830571050) (lf 9518817189505810874372)) (node (lf 160535408869380) (lf 981902379597906006) (lf 160535408869380) (lf 160535408869380)) (node (lf 1053962173398212802) (lf 963875879145537600) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135039063399416036) (lf 1099008066416705644) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9597722763) (lf 3211591) (lf 1062950674377670712) (lf 9597722763)) (node (lf 16107552912) (lf 85767007567900) (lf 16107552912) (lf 16107552912)) (node (lf 1761367) (lf 747672311309844488) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 1062924286098374664) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1187977) (lf 3375473) (lf 8707908148962381332554) (lf 1187977)) (node (lf 66524816023607) (lf 864793387331960872) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218715) (lf 122609640030228) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445854497302812360888) (lf 8117450174931155845132) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537050976269) (lf 13087653934) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526433) (lf 117660629778496) (lf 12953526433) (lf 12953526433)) (node (lf 16443613413) (lf 891820484734795844) (lf 16443613413) (lf 16443613413)) (node (lf 2056415) (lf 134148203708436) (lf 2056415) (lf 2056415)))) (node (node (node (lf 872488965) (lf 3309863) (lf 1044932977064640562) (lf 872488965)) (node (lf 3825541159) (lf 702640709391581200) (lf 3825541159) (lf 3825541159)) (node (lf 12249124504285601153036) (lf 963883575726948428) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943791) (lf 828737101985120264) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887580933094851559428) (lf 3490127) (lf 990900775847247932) (lf 9887580933094851559428)) (node (lf 8929061901273753084066) (lf 131951865233436) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 999917328870719638) (lf 122604674023432) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028021) (lf 1044909887320686600) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3557007381) (lf 3539321) (lf 3557007381) (lf 3557007381)) (node (lf 136902151184565) (lf 1008919572671741992) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827035) (lf 1004411579695415334) (lf 1827035) (lf 1827035)) (node (lf 16846315739) (lf 1062926485121859596) (lf 16846315739) (lf 16846315739))) (node (node (lf 120957017759884) (lf 16107462768) (lf 120957017759884) (lf 120957017759884)) (node (lf 1459221259480481796) (lf 131955220676686) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 1099000917779185732) (lf 15503777959) (lf 15503777959)) (node (lf 8657969249) (lf 1044950569250865172) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1543577607) (lf 3309875) (lf 8560235103986494619698) (lf 1543577607)) (node (lf 1342130966965346314) (lf 113259361976336) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1695889) (lf 1135030259721961548) (lf 1695889) (lf 1695889)) (node (lf 16175194349) (lf 8560036922513145774088) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140973575) (lf 3359067) (lf 1099008059235991612) (lf 1140973575)) (node (lf 64325524299797) (lf 1116978477548535836) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961290) (lf 1004410478438940684) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130803) (lf 6789149493632830849036) (lf 16712130803) (lf 16712130803))) (node (node (lf 2214764553) (lf 878287698908119056) (lf 2214764553) (lf 2214764553)) (node (lf 855786745484361882) (lf 123156980039726) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942183) (lf 97860763222066) (lf 942183) (lf 942183)) (node (lf 114852675792889672121417788) (lf 801734195516096532) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269911) (lf 107214463926324) (lf 1269911) (lf 1269911)) (node (lf 14430036103) (lf 138554572243056) (lf 14430036103) (lf 14430036103)) (node (lf 16712081641) (lf 122609103208522) (lf 16712081641) (lf 16712081641)) (node (lf 3195139) (lf 7231952430489609371686) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3309885) (lf 1062950674377441336) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 1008885487811264528) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14698602707) (lf 9298167937122211463254) (lf 14698602707) (lf 14698602707)) (node (lf 7986896947) (lf 9002812823478508863496) (lf 7986896947) (lf 7986896947))) (node (node (lf 1187857) (lf 3539297) (lf 1098986069003272260) (lf 1187857)) (node (lf 135802102669479) (lf 622632) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 1098955282677751820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 70926621024345) (lf 8560117989505461846028) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 6107389979) (lf 107212853313564) (lf 6107389979) (lf 6107389979)) (node (lf 11658900736126696767540) (lf 12214435894) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1990819) (lf 105015709204536) (lf 1990819) (lf 1990819)) (node (lf 1056879) (lf 891813885987192852) (lf 1056879) (lf 1056879))) (node (node (lf 4362346513) (lf 1116999922454822970) (lf 4362346513) (lf 4362346513)) (node (lf 50033081294923) (lf 1080962874132234292) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 122610311200856) (lf 16846250155) (lf 16846250155)) (node (lf 3326221) (lf 8707745999584586399782) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 882798991359115306) (lf 1335429)) (node (lf 30239724216359) (lf 1117010366271782998) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 1116998268757835840) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554573168868) (lf 6567671468958578475016) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 11476787339) (lf 3342663) (lf 8707908139066776682552) (lf 11476787339)) (node (lf 1466419) (lf 1080949679992406044) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1004403881100640264) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936103172250681396) (lf 8117450172732132589576) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5570207763) (lf 3506545) (lf 1062970465587003480) (lf 5570207763)) (node (lf 35737953542185) (lf 963875879145439272) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103053766813) (lf 122610311200788) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058410180968632) (lf 7453376395475658784780) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85837127537679366701088780) (lf 12483584058) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 565315) (lf 136352327729216) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 945863680263340100) (lf 1892455) (lf 1892455)) (node (lf 2023615) (lf 990899676335603732) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 7453367409167124955186) (lf 1409392645)) (node (lf 57728185999399) (lf 702640711807500304) (lf 57728185999399) (lf 57728185999399)) (node (lf 43435743043599) (lf 1135020364117164108) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 74772696432648) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887797112474035109892) (lf 3227987) (lf 1044946171204288572) (lf 9887797112474035109892)) (node (lf 1482805) (lf 7600869292068403839004) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 1044957718224109576) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549861) (lf 8707908112678497615880) (lf 16980549861) (lf 16980549861))) (node (node (lf 450583) (lf 3391869) (lf 450583) (lf 450583)) (node (lf 136352328261814) (lf 1135024762163740712) (lf 136352328261814) (lf 136352328261814)) (node (lf 12987084341976450695256) (lf 1004423674323501094) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16846119099) (lf 9003001976861882023948) (lf 16846119099) (lf 16846119099))) (node (node (lf 516129) (lf 16643981379) (lf 516129) (lf 516129)) (node (lf 1630279) (lf 123159664394326) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 108858027212870) (lf 62129454243881) (lf 62129454243881)) (node (lf 17249050865) (lf 134148203937812) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 1098976173398622258) (lf 4764852231)) (node (lf 129205167022219) (lf 131951059927056) (lf 129205167022219) (lf 129205167022219)) (node (lf 1974497) (lf 8043744299713359953998) (lf 1974497) (lf 1974497)) (node (lf 16175177961) (lf 765686707470549000) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301723143) (lf 3490139) (lf 7748542345840383574084) (lf 5301723143)) (node (lf 134152768102578) (lf 8043744272225569259548) (lf 134152768102578) (lf 134152768102578)) (node (lf 121510733439179) (lf 1004413776973873164) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880279) (lf 747674509863337996) (lf 16577880279) (lf 16577880279))) (node (node (lf 5973155861) (lf 878301992559493136) (lf 5973155861) (lf 5973155861)) (node (lf 9224227823600260169882) (lf 100067638165556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 122607492595762) (lf 1925349) (lf 1925349)) (node (lf 141304224719085) (lf 828760191729549332) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237135) (lf 837769597188259894) (lf 1237135) (lf 1237135)) (node (lf 1630405) (lf 9150512897748741242926) (lf 1630405) (lf 1630405)) (node (lf 8255283307) (lf 1044957722653294666) (lf 8255283307) (lf 8255283307)) (node (lf 3293443) (lf 9002839861568947552294) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2751602697) (lf 3440961) (lf 7748515317645549535288) (lf 2751602697)) (node (lf 11745419407) (lf 8265069165716397735952) (lf 11745419407) (lf 11745419407)) (node (lf 14698569875) (lf 9298167939321234718810) (lf 14698569875) (lf 14698569875)) (node (lf 16577896691) (lf 828737104132898824) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035172900632860393480) (lf 3260771) (lf 9003056050843736145988) (lf 10035172900632860393480)) (node (lf 135801968418967) (lf 15033172008) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555816989) (lf 97862910623764) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955258445950812216) (lf 891789696731414540) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698127515) (lf 1008913529384468508) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 131953610063926) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 122608700391484) (lf 7852597349) (lf 7852597349)) (node (lf 1007727) (lf 990893079265738772) (lf 1007727) (lf 1007727))) (node (node (lf 12953329821) (lf 119859854393420) (lf 12953329821) (lf 12953329821)) (node (lf 50032947060747) (lf 8265105214304626065460) (lf 50032947060747) (lf 50032947060747)) (node (lf 68727060930667) (lf 129757338239064) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490065) (lf 945847187119161382) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 828760191998033970) (lf 1335431)) (node (lf 10847144912192706764806) (lf 1080983770423492698) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 59929625469003) (lf 8855401031261475225664) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211023) (lf 7305541231908302716936) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 3260747) (lf 945863679390810172) (lf 13624500363)) (node (lf 11289920813158069854226) (lf 98966515908636) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 103367511432038939215151126) (lf 1004410478170505224) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028083) (lf 7748542312855034740744) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 3277173) (lf 8707908158857985982556) (lf 12013723795)) (node (lf 8120639541) (lf 1135012667535654952) (lf 8120639541) (lf 8120639541)) (node (lf 16980353181) (lf 129757338238996) (lf 16980353181) (lf 16980353181)) (node (lf 8389615675) (lf 909804096448970764) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736230924) (lf 1597516) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 14630469708) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 122608700555332) (lf 16040927463) (lf 16040927463)) (node (lf 9445859000902036996286) (lf 108857557303316) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 8560172053591711318066) (lf 4630683653)) (node (lf 7046766601) (lf 1008885487810969616) (lf 7046766601) (lf 7046766601)) (node (lf 13893198023) (lf 1117010363385823308) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132323242088) (lf 1098953083653881864) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 702640716170477700) (lf 3359063) (lf 127550328864828) (lf 702640716170477700)) (node (lf 3557187605) (lf 864776895462899740) (lf 3557187605) (lf 3557187605)) (node (lf 1549304248956297302) (lf 1099000913752653832) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9298276040563618513076) (lf 76969840640012) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282159251) (lf 3359103) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232299) (lf 1135030259721961512) (lf 67624059232299) (lf 67624059232299)) (node (lf 12987084341976450662432) (lf 882798991828877354) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 70926889492573) (lf 801731996492808212) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 188431) (lf 878301994572759086) (lf 188431) (lf 188431)) (node (lf 12027736550504854511682) (lf 123159932829786) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282160193960349040680) (lf 1044943972181205062) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 17249018081) (lf 1099005860212703252) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 9003056040948131495986) (lf 10134560903)) (node (lf 1053944578863022218) (lf 7896017190651223769104) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131956429406352) (lf 8855419053356566134862) (lf 131956429406352) (lf 131956429406352)) (node (lf 17248952553) (lf 8560054936911655288840) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745239183) (lf 3293533) (lf 8707773037675025088580) (lf 11745239183)) (node (lf 1499191) (lf 9150593952646429409308) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 76972190007308) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577650871) (lf 801717703512834060) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330573028833030750228) (lf 981891930814890000) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 33539064504349) (lf 113261777895476) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925351) (lf 1098983324385181746) (lf 1925351) (lf 1925351)) (node (lf 9445872513900345131228) (lf 945853783786012692) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140627507527822) (lf 1080971125167358006) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630345) (lf 9297978767246163886132) (lf 1630345) (lf 1630345)) (node (lf 7181262891) (lf 115455096979538) (lf 7181262891) (lf 7181262891)) (node (lf 3178761) (lf 91265371176998) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006739467) (lf 3547567) (lf 8707746009480191049784) (lf 1006739467)) (node (lf 131403384938639) (lf 9298140877041540218896) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443400389) (lf 14965792788) (lf 16443400389) (lf 16443400389)) (node (lf 16577880275) (lf 9002839845076273135624) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971768328) (lf 3211625) (lf 1044943972181147718) (lf 1224996691971768328)) (node (lf 9076653869361651826838) (lf 819754091852234792) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057741) (lf 14965768212) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905775554793) (lf 990868890009960460) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111115) (lf 1335336) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 12482871354) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 122609103093820) (lf 7315693637) (lf 7315693637)) (node (lf 115457138689183988937637950) (lf 107756703416340) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15101075617) (lf 136352529055820) (lf 15101075617) (lf 15101075617)) (node (lf 58829979607051) (lf 9150449851752004452406) (lf 58829979607051) (lf 58829979607051)) (node (lf 13429788193594314408036) (lf 1062970465587028060) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277077) (lf 8560280133385698639910) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90119) (lf 3391773) (lf 828755793951522858) (lf 90119)) (node (lf 3557105669) (lf 1080977173353726030) (lf 3557105669) (lf 3557105669)) (node (lf 99740291233317385788735498) (lf 1116994970222952506) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 1099005860212703327) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885902347) (lf 3293509) (lf 945857082723811384) (lf 2885902347)) (node (lf 16174817425) (lf 819740897712603164) (lf 16174817425) (lf 16174817425)) (node (lf 16376283332) (lf 1004379691844468744) (lf 16376283332) (lf 16376283332)) (node (lf 9224480056519836713138) (lf 74772696760328) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715085) (lf 3309933) (lf 1044946171204403274) (lf 10805715085)) (node (lf 3825655861) (lf 100060658843688) (lf 3825655861) (lf 3825655861)) (node (lf 12839366271999406604316) (lf 111057050353684) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 136905641238713) (lf 7453367388276404027404) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537051025429) (lf 117658683621416) (lf 33537051025429) (lf 33537051025429)) (node (lf 96718788228421268288241696) (lf 138550948364346) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906709733) (lf 134148203733052) (lf 15906709733) (lf 15906709733)) (node (lf 2105535) (lf 120952453562388) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597587) (lf 3326245) (lf 882803388063383602) (lf 1597587)) (node (lf 1035923583015338118) (lf 1117015865977405536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 8855446067257749012544) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194319) (lf 8707493781512778776584) (lf 16175194319) (lf 16175194319))) (node (node (lf 42333143932939) (lf 3408207) (lf 1098986069003108412) (lf 42333143932939)) (node (lf 133603213615283) (lf 117658213859356) (lf 133603213615283) (lf 133603213615283)) (node (lf 135804116164759) (lf 945830694914506760) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662517) (lf 9002920909869565952008) (lf 16443662517) (lf 16443662517))) (node (node (lf 945853788618670227) (lf 3424633) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 106115288719541) (lf 131948912148520) (lf 106115288719541) (lf 106115288719541)) (node (lf 778327) (lf 1004403883113906214) (lf 778327) (lf 778327)) (node (lf 16980599019) (lf 8707809035685718540300) (lf 16980599019) (lf 16980599019))) (node (node (lf 120957017759898) (lf 14631067738) (lf 120957017759898) (lf 120957017759898)) (node (lf 1459221259950268482) (lf 117661569302606) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 16040911015) (lf 1062957271447494724) (lf 16040911015) (lf 16040911015)) (node (lf 8658034801) (lf 1044946171204288532) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 107761535877253) (lf 3162419) (lf 8560199075189475590194) (lf 107761535877253)) (node (lf 58827831894059) (lf 102264245534736) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 1135026961187029068) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200706664) (lf 7231871349203642138632) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 85771571798148) (lf 3277145) (lf 1098999263142838332) (lf 85771571798148)) (node (lf 7852204085) (lf 981870486714155036) (lf 7852204085) (lf 7852204085)) (node (lf 51133398212635) (lf 828739303625916428) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986896951) (lf 1062926485121302540) (lf 7986896951) (lf 7986896951))) (node (node (lf 963870385950048390) (lf 3506559) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109995) (lf 11677564974) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 1044928579018416170) (lf 876645) (lf 876645)) (node (lf 114852675792889672658419804) (lf 91265370996756) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319063) (lf 1008913530592428078) (lf 1319063) (lf 1319063)) (node (lf 14430101703) (lf 136354475212896) (lf 14430101703) (lf 14430101703)) (node (lf 136905372803301) (lf 1099000917913403462) (lf 136905372803301) (lf 136905372803301)) (node (lf 9482761497348356702400) (lf 7231925408891845099558) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 101160975827000) (lf 11208417415)) (node (lf 61026049810447) (lf 9150449830861283524624) (lf 61026049810447) (lf 61026049810447)) (node (lf 12470404365078690807826) (lf 9150566962934502342742) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7852679251) (lf 7748434226463977652232) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 3473761) (lf 990899676335767620) (lf 13892706439)) (node (lf 101717107957911) (lf 12214255656) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 1044957718492545036) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528306077785) (lf 7453313345080875483148) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959660571) (lf 10469531676) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 136351522422836) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 1004410481391730744) (lf 1925315) (lf 1925315)) (node (lf 1153060609204256988) (lf 1098976173398310932) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 270353) (lf 981891933633462330) (lf 270353) (lf 270353)) (node (lf 1908873) (lf 963869282075770932) (lf 1908873) (lf 1908873)) (node (lf 16040943819) (lf 1062964968028889170) (lf 16040943819) (lf 16040943819)) (node (lf 3195149) (lf 7748515307749944885286) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 882798990016872490) (lf 1106053)) (node (lf 1315106070263562244) (lf 1008923975214694486) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 981897982089117834) (lf 981890277923455040) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957302051044) (lf 630578715964833800) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10403029131) (lf 3227975) (lf 1098979471933505592) (lf 10403029131)) (node (lf 131954281660560) (lf 927827290380107804) (lf 131954281660560) (lf 131954281660560)) (node (lf 48934106587207) (lf 1004393985495842824) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867109) (lf 1098953083654209544) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1319057) (lf 3441009) (lf 9003074068540780544074) (lf 1319057)) (node (lf 3825655849) (lf 1008908577555300392) (lf 3825655849) (lf 3825655849)) (node (lf 123709890977949) (lf 6376062996) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315284664) (lf 8560172032700990390284) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237020685) (lf 12080930868) (lf 51129237020685) (lf 51129237020685)) (node (lf 17248559289) (lf 119859653066816) (lf 17248559289) (lf 17248559289)) (node (lf 15906676933) (lf 1004411581708681284) (lf 15906676933) (lf 15906676933)) (node (lf 2056383) (lf 909834881834975252) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409359877) (lf 3326247) (lf 1062947375842558002) (lf 1409359877)) (node (lf 2751782921) (lf 85771570872336) (lf 2751782921) (lf 2751782921)) (node (lf 12249124504285601103884) (lf 981897974504865868) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040911055) (lf 74770817384456) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000833945388945089052676) (lf 3539279) (lf 1044943972181000252) (lf 81000833945388945089052676)) (node (lf 8929043885775664726162) (lf 136349911810076) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951382) (lf 990866691188293640) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 1062924286098604040) (lf 16712114405) (lf 16712114405))) (node (node (lf 3556941829) (lf 3187075) (lf 3556941829) (lf 3556941829)) (node (lf 105565532897460) (lf 1135020364117164072) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827031) (lf 1004413778718703654) (lf 1827031) (lf 1827031)) (node (lf 16846315707) (lf 1098955282677694476) (lf 16846315707) (lf 16846315707))) (node (node (lf 270363) (lf 16107044931) (lf 270363) (lf 270363)) (node (lf 11953940561512599404548) (lf 136353267253326) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076870068535266164902) (lf 909835982755938374) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8657969217) (lf 120952453791764) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2617319431) (lf 3326259) (lf 990889780731117618) (lf 2617319431)) (node (lf 102816082649227) (lf 117657408552976) (lf 102816082649227) (lf 102816082649227)) (node (lf 16175079631) (lf 1117024657037197388) (lf 16175079631) (lf 16175079631)) (node (lf 16175194345) (lf 8707610875103090622472) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154255887) (lf 3391835) (lf 7453376426261984362564) (lf 3154255887)) (node (lf 7852171285) (lf 1134992876326453276) (lf 7852171285) (lf 7852171285)) (node (lf 104575551798932480008470554) (lf 891789698409218060) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130791) (lf 747674507984289804) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972959253) (lf 10939924496) (lf 5972959253) (lf 5972959253)) (node (lf 1126004372998078634) (lf 131953073193006) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942187) (lf 882803388063408178) (lf 942187) (lf 942187)) (node (lf 139105067245805) (lf 828755793682972692) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269903) (lf 963877534721294388) (lf 1269903) (lf 1269903)) (node (lf 15503777927) (lf 138555109113976) (lf 15503777927) (lf 15503777927)) (node (lf 1117024664621465828) (lf 990902975072010314) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3219847) (lf 828753596807315494) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 3350935) (lf 1098979471933276216) (lf 1122313)) (node (lf 11745452199) (lf 1116971880478769168) (lf 11745452199) (lf 11745452199)) (node (lf 16309215443) (lf 9150666042126304673878) (lf 16309215443) (lf 16309215443)) (node (lf 8255332435) (lf 828737102253850632) (lf 8255332435) (lf 8255332435))) (node (node (lf 9346855575561) (lf 3162467) (lf 8560280149878373056580) (lf 9346855575561)) (node (lf 135802102669463) (lf 13825065000) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 91265840758804) (lf 1810525) (lf 1810525)) (node (lf 66527500640313) (lf 8707691942095406694412) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361555) (lf 927848736091652124) (lf 10537361555) (lf 10537361555)) (node (lf 11658900736126696718364) (lf 113261912113206) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8929278100447367282850) (lf 122607895248952) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056863) (lf 909828284765110292) (lf 1056863) (lf 1056863))) (node (node (lf 6509830161) (lf 1116999922857476160) (lf 6509830161) (lf 6509830161)) (node (lf 58829174317131) (lf 1135006070465986612) (lf 58829174317131) (lf 58829174317131)) (node (lf 15772246187) (lf 127550328922200) (lf 15772246187) (lf 15772246187)) (node (lf 3375377) (lf 9002893904764476096550) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 8560172049193664806954) (lf 1597573)) (node (lf 56628003282983) (lf 1117010368419266646) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132458688581) (lf 1135012667535753280) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 6789032397843495747592) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 3162443) (lf 9003074058645175894072) (lf 13624270987)) (node (lf 32439284441139) (lf 1116978477548240924) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426915254295) (lf 74771019038728) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724918087124272316468) (lf 8560172030501967134728) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5570256915) (lf 3539313) (lf 1062977062656868440) (lf 5570256915)) (node (lf 4362543157) (lf 1008911876090232872) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 127550328922132) (lf 16980386013) (lf 16980386013)) (node (lf 2056315) (lf 891789697939456012) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280084) (lf 12886237248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 581699) (lf 138551351017536) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 1004418178778546244) (lf 7047274567) (lf 7047274567)) (node (lf 1958111) (lf 1044942872669356052) (lf 1958111) (lf 1958111)))) (node (node (node (lf 106501) (lf 3244331) (lf 7748515314347014651954) (lf 106501)) (node (lf 57727112241161) (lf 8264843985735028801552) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322848423038629232654) (lf 981902372551442508) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1974385) (lf 990866690986377224) (lf 1974385) (lf 1974385))) (node (node (lf 9887797112474236461060) (lf 3277139) (lf 1062960569982206012) (lf 9887797112474236461060)) (node (lf 3825639475) (lf 8043591149838238384156) (lf 3825639475) (lf 3825639475)) (node (lf 6510288983) (lf 1062924286098661384) (lf 6510288983) (lf 6510288983)) (node (lf 139104664461493) (lf 9003056017858387312648) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 712727) (lf 3416479) (lf 712727) (lf 712727)) (node (lf 136352328261812) (lf 1135026961187029032) (lf 136352328261812) (lf 136352328261812)) (node (lf 12986944728738600517664) (lf 1044926379995160614) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 9298289549712696230074) (lf 8707908114877520871436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778273) (lf 16644595832) (lf 778273) (lf 778273)) (node (lf 56630687948871) (lf 131955757547606) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642341) (lf 122608834773062) (lf 66528037642341) (lf 66528037642341)) (node (lf 17249050849) (lf 1044956066809085972) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 8707854092572713254962) (lf 4764917767)) (node (lf 837765199679471754) (lf 136349106503696) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1843345) (lf 8265105228598277226574) (lf 1843345) (lf 1843345)) (node (lf 17248952557) (lf 7231889363602151653384) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 3539291) (lf 909834882774548548) (lf 5301985295)) (node (lf 134152768102578) (lf 8265105201110486532124) (lf 134152768102578) (lf 134152768102578)) (node (lf 138003542139091) (lf 945832893937762316) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880247) (lf 8560036924712169029644) (lf 16577880247) (lf 16577880247))) (node (node (lf 5973155849) (lf 107212048007184) (lf 5973155849) (lf 5973155849)) (node (lf 35738222026805) (lf 102266661453876) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990885) (lf 1004423675128807474) (lf 1990885) (lf 1990885)) (node (lf 141304224719069) (lf 97860561813524) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826967) (lf 878307492667850806) (lf 1826967) (lf 1826967)) (node (lf 15637995717) (lf 7084369478396991160372) (lf 15637995717) (lf 15637995717)) (node (lf 7315742795) (lf 1062960569982378058) (lf 7315742795) (lf 7315742795)) (node (lf 3318163) (lf 882796790993616934) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061023700435124228) (lf 3473729) (lf 882806687940509752) (lf 9740061023700435124228)) (node (lf 16040452263) (lf 8265105194513416765456) (lf 16040452263) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 9150666047623862812768) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 8117396129536604045320) (lf 16846332147) (lf 16846332147))) (node (node (lf 1224988445433233416) (lf 3309923) (lf 9003074065242245660740) (lf 1224988445433233416)) (node (lf 7010591510958326464662) (lf 16107044904) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605901) (lf 122607492284436) (lf 68725718605901) (lf 68725718605901)) (node (lf 113643491687329514818043960) (lf 909804095509331980) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627475) (lf 1080971123422527516) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 136351656640566) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 108858027065404) (lf 7047258181) (lf 7047258181)) (node (lf 974959) (lf 1044936275599491092) (lf 974959) (lf 974959))) (node (node (lf 15100813469) (lf 123156241842252) (lf 15100813469) (lf 15100813469)) (node (lf 58829040082955) (lf 8265123228703135580212) (lf 58829040082955) (lf 58829040082955)) (node (lf 68726792478797) (lf 134155384815704) (lf 68726792478797) (lf 68726792478797)) (node (lf 3522833) (lf 1044926379995103270) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 7231952437086679138354) (lf 1597575)) (node (lf 100617059360903) (lf 1117012567442522202) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688525) (lf 9150548936441364922432) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 7453115184498247565320) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 3293515) (lf 107758045659196) (lf 7453250302387237781643)) (node (lf 11289920815357093109778) (lf 100066027552796) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 103367511432038939215052822) (lf 891787499385962504) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114419) (lf 909801897425715208) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161207443) (lf 3309941) (lf 9003074085033454960744) (lf 14161207443)) (node (lf 4362543145) (lf 113254932774952) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232520860) (lf 134153237331988) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8255332443) (lf 8117477196528920117260) (lf 8255332443) (lf 8255332443))) (node (node (lf 121506572230797) (lf 13825761358) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 15033172044) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 990899676537126980) (lf 16577798375) (lf 16577798375)) (node (lf 8658067577) (lf 990900775847247892) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 565253) (lf 3359023) (lf 8707746006181656166450) (lf 565253)) (node (lf 57728185999369) (lf 1134986279256391696) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040714443) (lf 1135024762163740748) (lf 16040714443) (lf 16040714443)) (node (lf 13577380161132323242088) (lf 6272640657369000624136) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 702640716170477700) (lf 3424599) (lf 129749620555836) (lf 702640716170477700)) (node (lf 7852171315) (lf 8265006121918684200988) (lf 7852171315) (lf 7852171315)) (node (lf 1794139) (lf 76972189450252) (lf 1794139) (lf 1794139)) (node (lf 2023543) (lf 882782497342128140) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 3383707) (lf 14429642899) (lf 14429642899)) (node (lf 67623924949035) (lf 1117024657037197352) (lf 67623924949035) (lf 67623924949035)) (node (lf 17248821469) (lf 891806191083634730) (lf 17248821469) (lf 17248821469)) (node (lf 68727329366109) (lf 828753594659684372) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 516111) (lf 107214061273134) (lf 516111) (lf 516111)) (node (lf 12027664488512300269574) (lf 131956025983066) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196222757368004648) (lf 1044957722384859206) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 17249018049) (lf 1099008059235991572) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 9003074055346641010738) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 8043591143241168617488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 9298140911126400680014) (lf 1728595) (lf 1728595)) (node (lf 1974505) (lf 6789203534629336137736) (lf 1974505) (lf 1974505))) (node (node (lf 13892722831) (lf 3318163) (lf 9002920942854914785348) (lf 13892722831)) (node (lf 93694038668630720082395158) (lf 9298167905236374257692) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003407855819) (lf 122604942458892) (lf 138003407855819) (lf 138003407855819)) (node (lf 9150697582724241866934) (lf 7231925394598193938444) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330573028833030750216) (lf 1008913528579162128) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 68723570860085) (lf 117659824472116) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990887) (lf 1098976173398679602) (lf 1990887) (lf 1990887)) (node (lf 1153060609606975724) (lf 97862440861716) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 270365) (lf 1116992774085738550) (lf 270365) (lf 270365)) (node (lf 15637995657) (lf 864790089602433076) (lf 15637995657) (lf 15637995657)) (node (lf 16040960235) (lf 122609640079442) (lf 16040960235) (lf 16040960235)) (node (lf 3211529) (lf 990883183661121574) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1812045835) (lf 3178821) (lf 891813887195267128) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 9150593946049359642640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443482309) (lf 122606687084582) (lf 16443482309) (lf 16443482309)) (node (lf 16577880243) (lf 882780298319200264) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956877) (lf 3309929) (lf 1062958370959065158) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 864790088797028392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555702301) (lf 107758515421204) (lf 53332555702301) (lf 53332555702301)) (node (lf 136905775554745) (lf 1044912086343712780) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698373275) (lf 548904) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 113262180548666) (lf 1564847) (lf 1564847)) (node (lf 893029) (lf 14965997628) (lf 893029) (lf 893029)) (node (lf 2105595) (lf 108856349261844) (lf 2105595) (lf 2105595))) (node (node (lf 1008911880453062800) (lf 138551552344140) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291233317385855918146) (lf 9298023804341949300790) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429734148749317144652) (lf 1062972122370768988) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3293461) (lf 8707908129171172032550) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p34721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x489c914522b803601e2914c05f0451489e2d585a70f3948963958350a35b1ed48d652238f720e42910c8ff0fc7237c3f1521f8402168c1125159819e0dd430f87ad2382191441fd159107d4876067826c86a70dec1a9521b86f61cac1a9521982e606a290bc5ef013a097290ac5770b7d484e318862d0add44ce040824c9e3f3c7c0ab81531d753c7e77481511d852f8e5f18f1f1e1a10647994f1f97c63c7c20b8f109e4315dc1d64f1f883a2f8e7908f1f08463c1a5edd13317c62f5c1918bda97c70c2c1898be2a4231e243bf8712a1e3107c20d90f0a41f00e41d7520d811609321d7c57d075d45f6213857d0bb20e54040803922f9221e46f88868fff237c3ff520b911220064378800a41315742af8736a26f16b489b52078b0e168c8e952058f1e1e2c3c4822105fe075413f520386f21f140fe8390a4031ee43b151ff8c3e0ddc067826aa3fb1e941c351fb8a461eb429d51f98afe176404091a5049647de8a9881ca3eb474c3d9879ca3e70e7c298852f07a547c638087090f3947be13f809701d210428f6c08b0495211e4978846a3d72e7c2fc8bc8a3d308e41178fcca3cf160c2bf90f6a3cb049423b42e186ea0b823e9c7d3110146d61b891b4875700cc1d551e3873e019407483d2844f08040358277044d47861729136a3bf024c20751dd82ea05c420751db8a5e1854014816f03b9476649f883ea3af148c29d819523ab238c403c937100d46ce36191b2a3a71c9c392856ea3a313d45ce40c78bce18d2061c0c30022031a8e7c201044d47360498410a26f080489b51cb8bd6104420680230e5a15ba8e4c5890e0e173a8e3c7290a2a1d8a5a5ca4f05022d2a8e2c16909a5470e30f8644a383187c10a826ca37f024c20951bd8b0e178c30751bb8a4607c48da853b237321e4474c8eb11d146de1ba8309236b07c41c551b386ea085430f826d037a0b8a8d8c72302da0d028d7c37b0e6646b6311879ca35714ac28c8542a33f14b41bd87350f39465e2e2870aa3131aac3b041ad8d0a049415741ab835607140d651878582460e089813097f70c7c1878bfaa2ff15e410751798b3601641e1488b845e1f7e10687d780ee207c3e9c9310fbd1f2e2b887cb2116162c2c49077211e00fc8cf9067104a1f5c44388230fa624743e5908b0b1641dc1ca803f0ae20ebc3e5908b0b12423c2c590770b0e42342b885590aaa10648c4842321024224209918b09aa199c84347d1821603023e5c3b1230639d483b80310f9642041cc8571232e460c73a823d006245e4847857122fd1c56395879c8e231c543c087108f971f442ac85550f960e5c83f843d08211f2e3e891831cea15c42ac8555047a1044106881d0f96222c8c351a9a31e20823e8d1831cea15c40498ee9005a1f4483b8395075a460c73a80931dd200b42b888870fae2094482c23d04191f468c18e7501263ba4016809d201a45e484785710b1e423411e85d9041a207441087cb0fa223bc48291a9211211e4843839b0cce15442cb83d520fd46a639f84290c05469e8aa887ea32f20943eb88870759460e8d3908d232e45e4847857120ce467441287d7110e469c846858f20ee0e548cb9182874f0e541d351a78be645e42d883e30b25469601b8210a347175c2ff51a19dd2106c840518d808246328cfd067233b0b2c108519b872a0eba8ccc5d90bfd465e2c7803f20ed46560819162a3270eac30191919106463e4918904a2ff45fc107518d820603028c5c2cb230b1d0434c5179a30a164483b803f0ae208447b982c920cd20ce8bc8832a3131064213908101263ba28c3c431087a41fc2cb80510781461641287d7110e164483b803f072a460e2b883aca3031f4c48e8698a2ff0b2c833517d849a20cc3e5887f075d45ee36e814505f5225e44b9179925e21fa8bbc6830e6a0ac28bac115026145ce2c182cf042145c636e8145095d45be0f281c30a72204449f88e0a2db0e6c333811508d51ff6098882312161ff2409c1c3119e24dc409516b8dfa1c0c3ce5169826e1b040af86f922cf2014475892aa2cb1ca42745163812202f28b0c3a122c118162d182eb00ce08a2300c6050a8e18028b0c5ef013a1042417c09104de096a3b3c5310c66111a3b2c7650efe1d9a3edc7db105d457e416889391be224a8aec26f0519456e3be8645127a456649f890ca2af24bc44b51558f96222a8a9c92f106522664468898a2a3000c8a7c5d9049522de3e988b6a29b165c1e048fd8b7e1f3e3e788fca29716fc2a6869290971f4c425488d8f9e22328a4c89f1075451e3d08644905724c4415489f8fae227a8a2c82b126220d2414c92f105121264248837924620da8a1c1eb0a4601d429d914181fa44fe47387f392261fca30ac13f028600a2308c6150aaa184289ec141027a00a289dc72902ea13a289cc0cf01f544de0358228a26b217c49f893287130dc41c45133863a0c5c1838bfca263071c0e681a8a10744c483c841b210544c620f842520e544be62584b7187944b60b88175082542168969085084e41ca896c421083641f2895c427213544a68948f01084a4312894c42708463bf215bd12b22520b1c15b9030a2570b0c8955129a25244ae16582b9204944a680e82bf20dd449e031806703b90ea61ca83a8a24b00c401d80371c1d448e8918f2d084a4452891c42708463ca2890c1f1070d) (ReplayFast.packedGroup 6 0x4a8e3d6861d25361912950c9110c8947560cc91d50a754a7e39484eaa53b21ec48b41fb83f6453294dd2930a794a660fb8542900b201443c52978c3a191294ac53b252723a448a5291914a1fba947c62104d94a362d19228a51703ec3fb8644a51322dc44252639162498a943c71b09a14a163e792838b764a0631b8292a4ff1d3493ec91d11c549ee93a9279a27e03ea935d24f071149761c3924f90f223a429d524d910e205a923c05b00ba0772920c7d5102d48d62c385cea283450493a522d838623da90ec0f90c861fde3fb8916a41f02f4903c01900f147f62c0925ca3df161c91f51ed878e12c28ebc71b1269472e06880faa38b1e8c8ddc5010a7146de0928685056146ce3a5857b0e9909f61bf827ca2df148c8b75193872a464a8a5c575229546b6100926aa33b0804916519783ca475a8c5c3a123dd0c4618891b2911700c44455169897245a28c4c2012469461e2c1918aa2e70dc48dd514d8a56493a890c52d249943c61bf92469e4310848784bfd884e483a4a4c0331e41251e39391ac928b0ddc90e4943a4822ff24a0c201240d24fe1b891fc875f0e541d743ab872a0eaa49bc5dd23d924d629291c492630e5c8a6492f807645ca494c5832339248e3d891b692270e848e548eb807a461a46fc6cf232d23563d99188905f080c417438b86e20e2a135c37704d5101e1cc84068a77148c29d43bd872e0ef21e1c39707850b8e1ba82e284db0ddc13644038732100a16fc37505bd09a61bb826890fb0dc4890438786e20e1a1c2c37107090e0e1b8838288d30e6c23443bf872e0efa1e0c39707810f161cb83c488cb0e6c23244678736119a267c525099d134e29284d2887314a421c44cd8a4a1332408c87d102121ee43e887a90d321f4434485d90fa21723fbc87d0fed070e47581c2901b23ac40648ad91d622b2437c8eb11a91fd647587f4900b23ac402400d90de0032413c86f104d1fb643787ec909f21bc42747d591be1f5246ec8df11b9232646f88c88fd7237c3f548b991be22e2488c913122122ae48988aa9087244c4214831922620c208dc929023521464948850917f24a445f491d926e24d2467c937119d228e49b88a290c324dc43048f3927e23ca3ecc93f0fb1233649f88cc917b24fc45e48a5927e229242fc93f10bd214e49f88529217242c48e48db9216236a463c90b118d21ae485886a9137248c44d47e992461fa2462c9311189206e497881a8f9324bc3e448b1925e22c23bec9450ef924f64a4877c91f325043be48f7928e1df247ac9430ef923ce49e877c8aa323d42a848f191e61542477c8f10aa1206e4778550903323e42a8481791ee15420e1c8190385205640b81c29023206c0e147f9902a070a3ecc8110385046e3fc811a801b1f6400647d58faa00323e6c7cd00191f263e4800ca4ef15ec8ce434186e60d021a1c3730685134629284d0893b149c24e44a18a4e128224fc527093d10de2948436887714a421d440187321002202c39908090ffe1cc83fe88d70e6c23545398a4614e229ac5230a6914de2918536a4b314b492c525183e24942924c37b249145962969164a4470de49115229840248a2918c203246148961bd9224a3c316b48f0527583de47ea8dac7b1236948362ee920ca3bb0e848ee51df8742477a8f2c68523c946fe1d091bea4e715fc8d251ab83ee46aa8bbc20522ed46c61b991b0a39b0e848e65179872e45e289dc515227509fe1bf827e888f14c422342578406095a12dc20304b50966101825889cb14b4272441587421052207c3a1081d10361d0840c85f30df417c42fd86fa0bf217fc37d05fd0d561bd8354869f0dec1a7434d86f60d32114c20104510896100822484570804115425d84060972155c20505550abe10282ae88ef0e8c23b42238402088a259c52f096512c629784b0895f14bc25742f786fa0bda17dc37d05f50ace10282b2855b081415642b1840a0ac212fc20304bd0f4e1cf83d288230e8420844138742104a255c52f095512b629784ac87230de41c845438a56150a276c52d09d913a629684e889cf14b427344eb8a5a13aa896c3a1225949561cf9254a42f080c90b51718a5e45c20d6c205035945ee1be917a8c0b080430252718b121af2937c15d24db2394401c929100549ae89b82290b460fa2113c5ad044d49a601e83aca41704c490583aca4cf16242e792658abe1af2931c9190d2d230647588c090af24a442b526182e6068a92fc03d24bb1a5c1d68887123d496e30386090add49660be9164a4af017c03583e884fb1e7413e81dca4ab01ac2d683d2a4a7081439587250565039607280e100510eb61ca83aca4a3148c3d88538a49f145c2a1524d82fa03640ee524b83ca23b40cb880f90fa203a919c1f124654926395834ea48f09441a7453d8a4614f2922c6250c4615ba921c8e5124f24a44935241864a0c8c1898b04a47b3a2c712818d1c71388e91e8e230322064c7074e239c6e0634711523f8b46173a91ece2f1c32063c744523b84ee193c1454f238832109c791523987460e742434b85970a2aba91bc52f0db20f2c25852358a5e44dc91486d9096148ce29187b10a7246e41c45231874217bc2b74b85972a0d645c2435186f60d42917c5d90102154412588f9107b21bc41e4bfd97fa0c7c1858b0897fb2c6c1878bfc803f005c00f8078a45b)) (q (ReplayFast.packedGroup 6 0x1f22a27c833233551362ae8612a8470dec1be837f04b2508c12b47f990ae1fe2a25c5530aba183aa24c137272e459c0ae54478c6e16f2a22c5e323992bfe57f8afca887159435e45f78bee206aa1fc37b06fa0dfca1f8222a88300fc998820ea87f006c159855f044950f604080b0a83b00fca0e543b807e4cc41065351a6a216faa1cd3110b7950de2ec881aa86b44bc9c8d391187150ce2ee8402a25f123425c912ea6174c2c42d543189763192a14c575058250a2a17c8b7112145fe2bc931322fd50b625b8c7294ff12e425d8a7694f329e425b8a7ea85714a406b81c2a85319a4a04542791722092a12c5cd0e15508e2ae8019045550862f191bea83f006405f541da3364f7c444541b810620943f580b4a83310f48b054178af2505601f9413a6620842a08c5970779503e26a91bea81b022c2ee8404a817195430854098dce1a5aa03c36116f5501609286850565500e8c785fca8034fdc05853f386f60dfc9f952f586f60dfc97a53ff8cf60ab29fec08101694fee19d93f98bb244ca9fbc7e910414fd63738b66a7e7024412b53f18b2e4fbe02883c2a42b165c90a53ed807e4eb29f5c673023211a29f4c90b10454f9e1bf837927cb0a2422c828aa7c719a434b53e18b0619a4490c69712424f7e413821095ff0c3c1858afea7bb1e1c3ca870aa7b70df41bf93d980be088a9dac4b927694f5e1b2893ea7ab0dcc38e88f286070d6c09d86cb052e0c0c170893f10a621c2969c7af03da4b4a9e9c03f074e4ba4106467f8d0619fa9e8c0d7262d4d7645b8550a5fb4d743a3527d89e61c6c3d181e525fa0da493e536783de03449b3853ca79f07ac0ae8803279b239429e53cb8f661aac387535f8f464d7a9e4c7bd0e1d4f1e06c80db00514a6628c87bd25314f16957838aa787059c9e0c71d06814efe36d82fea77b1e8c279853aa77707bc99953b983de14f29dbc6cb02760b8a9dac1370d8212729d9c86111f14ec64138818a75f0a5434482d8a75b16141d653ab91ca239c49389110df21ddc31e53a990ba23b29d3c61d0c854e9636183130de54e8e8f58bc4a7270c4c9c953a1862604d436182e2a73f11ec276492b8322064c76141b18d824e5c49588e9118214f40d8849ca73b4e745e184f515614e76279850115514a5e2dc9296a737051425952ed83d64bb293fc71b24fd4e660f5815ea72f1b0437a5395826a04dc5b85393826a4e12885c16f034543665f18f2121b2109c8855391897644ba9c7c123023e07729c6c4750a3d4e2e8848f2d083643aa9c4c5f9179d4e1e23684aaa247448c87353858f5207ac25d92eca70707a41b287a5062e0e1a9c0c37b02e607729bfc17306a54d6609d9358a6fb179412d52ab83e24aaa967c723259d4dee0b99224a60707843d080ab26054dde0559376a6f303449bbc1e125fa4dd689f80f8a6e704ec36581c310b60b82991d32301f14dc60f7852301f61fbc3f987d911ce052c29e536f88da12ba9b6c04f04394dae09681df032d4da60f292fc8e9b1c6c3a64adda6d22b742818c4aa6d3140427e8acca2ef0ac48bb868509d14d9e21c93659156239a9b1c137038546c614b91b0a6c30514258535f8a7249f693e874a927b217449e527f8f4649fa9aed27d0a754d6e0de80faa6b31b2c1705353a6a6057a457c811115d4d5e09d86cb24594d5694880fa98131c7438d8c08a6a7200c3fc53518f9e23ba9a7c46d22e14d36058934b8fda22229a4c7d510754d1e3e78880a68b491c03c534386a6035c1219314892721bc0b4871b0386124c26853419d1a08bc7f141fb8f6e07ea99fc8bf11c94cf630e80d126034c0421c533b919e238a99cd2af23694cde0f3807501f54cd61c48199101a21e2999c0d101f14cc697483aca60717e4981532f917a4cb6470853ca3b702ec8ed52f782ce4bda995c61f238220fc321532982de05c401452f786c24bda993c13502bd4c960ba81a885e30774178827ea6471fcc40a5321919e229a98fc16f034d058629e926d02c14c763c087890ec524263f68908a6371b543ce531987da4c5e31084388cff19fc3ce53158c4209aa989c5bf26231f3c40f530fa25a111a986c879261723a429e53098bda097a983c7290a1a1d8a959c7b725654c163e4881d042145363db914ca607033c30f921ca58f0d9c9635301a52203e297fc79104fd4bf628087a30a754bee47389110fe623848ec80cf0c3e470c4a2823701f54b761b392dca5f3059c97bc71d06854bd62f28258a5e70e243a692f1923a21ca3f3c7cf0fcd49ae0f8926aa5df4a6c32152ed8a7a49b40af52eb83764b4a974c82711114b9e89f853ca5cb47643f752e38e460fb426952e1a27a0bf296fc0d708754b760f1850124d54b6e39a84eca5b31fcc07c52d788da13b296ac6cb0276127a953c61d254d4b4e1c492af01f14b4694e8642a57b17e43d0850302d21c6c1f6874d257a134a49dc80f12754b3e0b684d2a59b017c8e7527fa4fe14ea965c5a3239d4b2609b815ea58f1e941c452c582ea13aa961c61d08714b060b484fb257f1c6c26952bd90de24e295dc57f24e64ae68d48602a56f05fc39a84ea8c8f1e4425846418c8e1db432052b583c64ac2959c1fd22994ac63d78388a55f1fd443c52ad8a364a62955c7b107114aa629d88e9108949ae3d8926aa54f034421c527981a249e2952c7f301f5) (q (ReplayFast.packedGroup 6 0x69468684c10a5a34645544d59816a34660c98cfc99cf15e48d24cb58982521a475c7cf0b7502c619d920c80c3064c05a40539a32014c4758da50b0a01846738039025a504a029c8eb1b4a161468c8d59016223ac6d2806119ce00e4029847b1bca37c408a8153075a32d443f88b12a3a119a6acc0b10a5e14b403081cb03a6069456a852b2a7a2b6a6a4c585292502c60588dfb00a611ec6f28d19022a23ac6d2806119ce00e42c294b91b09320e009922a816323ac6d2806119ce00e4058841b07522224400852f0a5a13046f283a323ca356468c8113031e0af409840b19baa54a40308ce71baa54846a4808111d6369401c8395190614848978d191be2053c0a5811529da381421383af10fe22243e487ed010200e48be80b5016205b43918935019a204a897c06119ce23ac6d280392a1a0ea444487ed2a1a018467395211a9202044758da5007254aa6dfd3fd26960eba030c0611be117ee296853123bd12660f585fb093130fe49388f480c323ac6d280530a5a14c4aa08dfb08f634646f2803d02a6045465a912f0306477c6c28dd500c230fc1ee8dbf1c121fec16481309c134554458846908ce15341f683bc987f55046fd912f00c253f4298852d23be375428e88eb1b4a014c68c803d08f63794641852f0a42551461b8c3f185a21fc2658e0880c314c429695411bf6477c6ea80531a32054c65a88eb1b4a00f423d8de5072a14ac25b848f289a36fc702806123e615f4a8285d70b2a0eb4620887f08c2206a897d5411bf623ac6d280530a56552470295230d56541489792f8aa475504a918dfaaa9314ac296875b0a3d551e27781cb03a6069aaa2c8eb1b4a550e01f83a8aa1b23ac6d284172a19550629684ef11d6120c29780530cf211dc00d8d1902a632d4a9fc04129cb041403c45fb8f5a1e8c2fd542d80b2166c1e04e0983d60e6c08a814b2a32204447693bc80a723ac6d2942d1c121604641852f0a4214b468c8487247200f422f91e5075a356443f8889110a211c485805291d70f8c4758cb4a72312ec62c52f98a5614bc9c848eb9be2054c68c48d183d61ea429c8869a4861be2029c669100216041ca82c111d6044c34c869703be05a4a72829f053a13ec2688361026a234446b885710d220449d0805325f150b63c2852b0a5e1e4c2968df10e1650c4a168c66a86314ac297852d097250c2a9ec4b71be154ee09b81eb096e1e8c9378538aa730c948b4553780c247caa9ac419074d54ce2eb841d09820ffaa26c58d1bca120c247875b1b7e0184a2691f2aa63154ca26552f97d62acc27a8be8aa5b106c8cd552b816a064c6c255299bca549e297852d0a62103c20680212a4b159423b55238a5614b428f55218a5a14c404e85ef0829547e33d82b0aa3b123c1ee8dbe89371ce428f44998936126421a843324595416a8284191ba9546e21d876d0a75546606980d50f914bc632d860c8e934bc43a455178a5e14b4a79551587aa120aa89c425233554463c687852a1f1ae43b0550daa0a3752a85c907110e0e9a98ac0d7262953f6297852d0a5631942988c571872477ca7e5509a9e61222a83c1e52a0214eaa82c52d0a62477ca768ce7084e3812a81c7af0c3a07b4950d2a1071554069498644a9ff1ebc1c252a1a54221daa7ec3ed1ba953ee0f887b10e3613cc1b293d729f34bc43a554f7821a01e2a7accc119ce00f42bb83ad1112209c66482c929252fd625c8bf4a9e70e8c8f254f185ba0a72a77c2cf041d33466689255198553b62968531266b178c20652ad8f6e4ab2975c503015607843d0836725d64cd2a75c73502fe0d4aa74c54507594bce3d2871b25e5539e2eb94638afa518aa72c6710e3a0a7aa71c4bb09fa1bd49218538a9c31eec38947158f6a1c52a6fc3a729bb4d1c2de54db8aee536637782350b7d29fe53f8a78a81315d4a0454d7917212e423454d580b2086aa69c5a32941534632d8610a99f0afc1678e2aa99b159412e54cb8ffa49ca426c8b91099532623494c780120f0aa62d42f08c9530e37384bca9831ca427254bf8bca184aa5ec5e50c1d4df6137937ca977196c30754b9859206343fe8210a96f178c20854b58d2652ce2fc85baa9631b9c2dd54af84b652b62ae91cea95717bc20954a9a6220832a53c083084202c2a52c39b022e01fc3e4549b8106175ca4d54a38b2e01441e05185859a46140c6891f0ffe45d2a50c2e50451527e395875ea93b16649b6482b8b2e16fa3e6c82b0f99526e2108402a9330b941575497884e466aa4ac6b70ebd4e6e36e939aa92700fc108484b806e00c470d483980760cec089824d1072454c425881d053e152410854918b0a5052a47c5830cd2083ca46c29d108e2072a45c1e32669522608580c2a90f0464339846aa90b10642eb8602a9070d6c5ac492d90f624b2a40c37d06f20cbaa3fc89310d951f63d586f5125a21ec1c5547b8f560e2aa3cc367170d51de21183aea8eb10f4049947389aa103a029c08500a60032a38c4c108d551be00980210fa151b632a860ea693022c9a48936a8d720a410d546980260084060546780320302a32c013004202faa31d19b232217faa30c52708d146163339184a8bf17e490e545d8026008408580bea8b746a42ff522180ee48842de54598b2e16f2a2bc56504bd51564498816a8a7455443f83aca30346044485451814e) (ReplayFast.packedGroup 6 0x34ac2bb85b10efa00d4a96887f22aa0ef421983c300aa015c44087cf08360ed41f48c7f0a5614c48be852b0a5e30e41ec85210c6e11642dd8a690dda07bc9164d0d98ce123c6478d2b0aee16c40308d2f07b234a4686887f075a00f42014d2998ce0ed42d88c8f07d204142478d2b0aee01846978c7f072e0f64295852f0a4214c41d3887f110245548ab87cf07860ef46ea800700ae0154219881b080a19ac38f84cb08ba29a461c863703de16ec0e186ed11ed323e1f1944d191d348e0a9840280c3319c1cb83d90b62548469185fb19861df403094ed1a7215cc2ec8d2908fe11e469d8d31022a123c333935d08d134a6a908d2329da34e42ec85fb198602043be803525ce34aa030c5b10bf6330c3be8d352a42348c6bc8d2b0aee00f41d685fb1112330c3f68425010201846944d7987c6054c64740438082010c6664cd1925e47dc49b4c678b62100c6c28c6702a635a2633c3dd1af20f74633941719a13696a1c820e98cf319c2af85b10af21df46d28db3807652e26d2c52f0a5a044408a84771b6535062958531020a34b6a23845c98cf16c463384029a4f01048ca4c6798ce3694693948698cf54dc696805f03ae1e4c14a8c6705f608a2633d5371a5a48a4966925f00760af42bc82611a5a505c668826f1a820204108881d22a6211c125854f18cd505e696924d80be54fa1ecc5b10b2a16642cb924d1ad254dc1ec84029a4f54dca6343d98b32165c9268d6907b2165469682bd058a3694a0b8d26a92711dc243524da49a51360a9925e9bcb0b94157801b29413696297853128990f662cb859907b236126a9c23d041d319e16e82e51aa6044c14e43d99bca524c2cb85990b2a369492f815318ce121c6b483d9298f34b4a0bc05f2941497e2d884029b4b14bc29685b1074647942018c678b2e16646f28c670dce15142a686971232211c2ca81531ad2497c6d283d91a5a354c914811329e1497e37385450a9a497a6f2c5970b3215142a685950a5e14b4a0b8db30746479423e86791bca369423b803d0222006c1d691f310fe054c6968ca11aa6211ca7a54178b2e16642a285b1282e100c08a94c6a9eb53c491454c78076054c6b483d9008634b46bc805f297201e40818cd0a82f505c6d254938b62100c2cc8597290f349c0aa8d84a89b354c92a8d249b6714bc2988d3124aa36ca6b4c52f0a62328492a8c8e9a4f14bc2988d6924aa349a668c52f0a623342a09c01901894ece118823d191d382632d828c99ef33cc67b4d0d9c124554a634d098a5614bc5fac4bb17e933dea7a8ccc88071df466084031a3a33ce29585310cb650da63ec7390c21100e3be8cc118fa33cc2018d2119ee014c6f28579073223bc3e7877d1982042c02985791bca14ac2988d1108ba1b9c31b85ba880733cc2014d058a5a14c4049841499e7175c2ec94131a11100e3be8cc10a5e14b42018d0d0cf211ec23b80130042042c0e581d3034e02f2201c77d1982014c2018d0108fe34542fd8d09083a1304297852d186e344424783d51a09100e2018c7d8bf63422201c03f073615e46f28c7d0a4210648cd887f1112220c8a991571036209c8c7866f0cd619cca26948719e6022c90689370806101410885ff23260d7c0b683410c4218ec9d9548781221f42a26c041120a322aa1bc10b08b933de297852d0cce19a468694f319ed45060f79140a69715cca1b5317862e0e1e0ae8805070d458e0859162a5cf109c97345f58bea16ea973d1930e724b9a926c5990b2e3612678d24d17f9312e33386968efb4d2c68e944d1896014ca4985310a5e0fac63e8de51a1a4c5c67892551a0a176404080370af214843be823d1916521c21383e31a01532617282228efb0e6c2ec8579041a207440f915322aa206c3e7824b0cde19ac2de86390c761df442188ab04da4f4402a83c0a62f0e6c2ec8081006e15e429785210a5a14c4118820d103a207c8a9881b0f9e092c337866b0b7a098c132863b0efa22ac98b8ba908c22e9a445c04f1115524ea938c4aa90f0e6c297852d0a622e745cc8b9b08c60ee42309240a89b312ca09d52119e54d2ea768c4aa5cf14ac296851f030648ae8cd934b016923ae4758880a2fb043422e449b8306126a897c599009e08dc10d49058af22412702c579041937ee2bb83ac9be307c43d8838b23724942625cc4b1a1237c46888dfb1a02014c20d83b51c0a1b843738d2108f6343424792f89c0b340401c80530aee466c44087cf1bca14ac29885bb0c6e117408683e89bf7014c3c2879308fe3484688870b0dce11e462c848f1a1937c66828df107aa34026f8c0531a0a342420d80390aee312c298852f24aa33c46f2919b11021f3c6f887391bf634743ad82311a4216fc3738d109bf7220c8c78577290937c6625852d0a56072c0e980a11a33068c28f4c4b8142072c0e98d191a2a34240d28c4a9bcb14bc29885990b2e33c492a8d049897107c69080530f0a14ac3c98d110e161b9c6f28acd09ea312a6f2c52d188922be45784389bab153c2a594c89b8f118c1dc87c89b7703440f792e701f5369629785310b32165c69592551b1d361629785311a6649546db4c678a5e14c469d92551b8d3166297852d0a62319c62c83ed1879356669a92551b7534660298d151a12107c0418d1908fa34042bb80392a2622243f68d589a33345405081cb03a6)))) (q (q (ReplayFast.packedGroup 6 0x5fc1aa553780d6473aa7ac06729e954d602787d2aa671a449cb552d83d612ec36181350f5214f4472880310ae249c692815d05821bd2a95c79f0d221bd2a94c4bb178948b636181352459548e3d481eb097614f2a0fc00f283d548618b8aeaaa3b0c745725513897612e45da550d978e12dc5dc550588320eaa8a2d145043553f6416889322f153d61758228a9e3108421c54e789724b22a47c1f1291d537643a8857276d531e0f494c6a9b70c4c1928ae6a9972da42fc8b5aa98f12eca4754b9a2a624daa4ecae706262be2928c51d018521f692891b910f9523e3d8930d10f9521e28c845ca90b015c5af5471a71e11da434c8690a79513625d8aaa816f2bd425b8af081671b0c37c4003816e000c05947d3806601dc3e983aaa893490c29e54478c7a1be4493890ea86350c41b28357170d50c65bd835f172d50ae5758afb06b62ba2a0ecef708323bca887c41b1e0143de04880c096fb2e945be835b1711249642989249e7743dc887841b1e75505e02080c0a7b707cc0d153c3826e4bb29b9d4dd23354d86098800b01694d7657d8a8306ce2baa492c9250de94cbe00c825aa633026412d52f98aae154c17294a100360aca41cc03729950aee15d8838a5cf12e4a24416183d605820d8c4b50361464e2be9192a5c715dca2052c7857e523a8c2c57b230949fe20c94e6a4bf13cc93f519da7b646728c5c37f231547962be9534991f16746474a2583ca28926a9c5791aa5015e25a8056a38300dc1065195807254b28bec57724d11c561bd8714a2e71664a6d514f8afa521289dc377285543c606b9318a16705b4971509b86ee4702482c0311209377e11b949c909700fc4254dd586c24f0a6e3c1e3258d361639990f097fb0e545fe4949872a252243ec7b110f935f6296913a9af315dc1d54d558b0a507269dc081229d34e62c083ac9a6313542094d2f8dba4d82694c59d0b3e1e72682c5131a09349636182e09a1b14ec9b2843a9a0b11b466c41098042004c08481a1017d33660ba84e8996b179c20a4c8f8bbe161c2b7406580ca0772640c2c905723d7a3fec1130ff9319e633905d059e3d8a633c2bf057a3ef262cc67f056130de0f4815c944b13d429c43ef896a0fba50aca15096e2892600cc01084610648594c01a142107484d42d1852e0b4256ac62b0add2b163d89172920f034430e843a913f07f43e28542902f026c26e84128fcb024412e466f8f661c2a2fdc1f50721176e3598710893307940cb43ef8f524e5a0a6d15510360fbca5140898cd20a7202bc7a903d64cbc9da404398ce0e5c0e581d30a5a14c42d8804308fa015c0448cdf1bbe1df401a847f034a37b40c783b9029a373420794ed00f637d421480b5158e2b0c6e387e4829b130420f8ac6811316c4021814d08fe02220a6cc6700ae14ac29781cb03a614b4277814d091e06941dc8435187213e463244358a5e14b464743b98a5614bc2968ac515aa13c456b414d80ae010c23e85b119b20ee43be40578b62010c23e805718ce053420183b987c6054c654414d88fe022420185fb091e0f8c0a6815319490536295852f0a5a13046328c3709fa50c463486ab18b1022620183e302a632c202bc5790086319c2fd8dcd08fa377c44f839707b2015c33785db102d015e2d880430806319c23f8ded08fa377c44f805707b210d448383971a0a205c33985fb1b9a107408a84c119020e5c295852f0a4214b42988c37188230bc0a683b907c62284656802f09320224006489f808611f46ef85b10806045423f8ded0bf63734260805718ce22e444f8d0d196a119c2a7814d086b33cc6fa414d9aaa17ec6e684c119021484296841d2a66101421a808907c632b40a6815126e635bc1728c009a1b0454a3840438b62010c2014d058ba2175c6828dcc99870b4c1574c8f89fe13d461b40558cf211da021c057191e14bc29680430cf211dc00980ae8087323c0218577007a015c02a8ddf022a493466f94b91afd015664780430aee00f41d688810f9e0f6402a84b90b7618dc295853122f901566618057191e017c0218c670aee00f41d68885118e21fc8aa83d90a5614bc2968531077a0f0c004805518ca12f46868c6b08b230e403c83ed002201042078cd5297235f2686c52b0a5e16e459840558aee00f41d688810f9e053c43f915507b20ef41e18055001212ec2dd861d0f5a14ec47088a5087218dc24188b10a5e14b468681051a4a30dc233841b19b1349629581cb03a614b41f692f90d563462686c52b0a621172661c4ef0905323e63383b50b620fa2021cc67076a16c41f4852f0a5a010c6cb867908ee004c02b80af80be53da021d25f022a15e401d8043297235d2021c043199a02bc02b4c7f8cf61af23fec03b0ffa083a38fc8bd124902be02f94e480af015c699406188fa1c2a02bcc67076a14bc29685b100c234bc6478d2b07d215dc02b83a323ca349401f83ad111222143f6890b080650a469d847b0cf234d423b84170026006c38f8cc30106063c05780ed00f11c7e29680570a5e0e8c8f28d2518ce323c69585770b6200fc1d688851216100ca148d3b0cf211dc00d83b507d2004ca724057991e34ac2bb8c6707b234c42478057116622dc4468885078610ce00083ac80af319c698848f0b6201846978d0d19861df408a846908ce19ac38f84cb18ce018469783d9191e) (ReplayFast.packedGroup 6 0x1adc16d95ab089a57b4b18828108ae03b4abd95ab0d6e0c043c587830ec213bc3c885870cde163c2b885f30c2e57bc19a95752c664b8c5c28b0f2b5e1e9c2dc863f122a245c474887b0a76588c5c84b0f89762c3a971c2b52c6e595c74592e31cfd595eb178fe125c63f5ab19d6592c6658dab07d29d2c1d50ce0459432ab5f56bc5c95633acae58ca92cd259296d59665758df115e9392e72582311d65595eb0e9611ac222e42b2ac22f1dad594e0fc9222aca3163cad5564f80b24902b26ce1104623892b18c5a72c6209dc0fc828aac97161401f9330a23f447c19a5649896e2c82b23cb2906462c4a974d2e92a8558fe16d911f85ca0b627e8c579223d39367e8963f047608b4726563fac7e39e27e8c239047a08bc7e856458af215fc2c290f2ac87169c8e756418b4e09dc8e7563f8462390ab1ec23122fd399e08981151ccd58be117962eac7719a434c4e5d9cba08c471f56398cce1a62b1bd6371d1608c47225637845e08f47f0562d845e58b2b1ace75045e3f3a352c78b0f061d7ca4a86a524892c3e58b8a9306b22c3ab19cb93158a2f12b18c2770516089419392229f8708f41178fc2ac5f013c3eb562d809e58ae2bf87d780621f5c1074e31807638c2af7c1e92bdd58a63c587830ec5589e3d69500a6cb4d949e8562589762e8a977c7ad03d64bbab09c1e90646588aaf7c1eb2bdd1bde3d586f7071556beb098aac93df005401180c493af275c4f7449982d213d424c543d8af250f24f4c9db140a25d44fc89e914361b0c27c95aeac471ebc1c54c1b8972306ab10c41b2c3f16149e949d78646275aabdc78b0f0655eaab5d56b2c0b4a4c320530da61a46d2134c2e32c0a09a2b0ec7ad25dd46e60f887b10a7a46e49555611ac222aaab0dc7af0c7d58660a98f68ac2f1ab438656158d5a1c3ab09c359170558461ac8b80ab834924ae09224ac1f1ebc321560d824a121ab05c71b02d213ec2684851a6de147a168c85105a1475627e853a87df1ea425a944907dd43762f3843f08194366288875c9e4307bc8ea4be397c643647908429084a43728eac0ab09fe475237bc92d0ded087602c821ca2cf04dc8b39396a3771e7c25d91baac13142c44f5607838e150aaffc7ab2bfd58164218858946707a40ef8a32a03b3da415e901cac0707c429e525d8f624972a89d5130a7521a63d486c1096a21a2b00c50d0eb9576615095d906a1557602c955cabff1e7c61549ef93de0c2c4f0486592222192afec4f5181d0b7e09a82de98df31bc25d84b918d557ee20d8f98a4bf17e492f55f98cf60abaafbc7a90f56309aafac2bf1ec9036e06d806cabe7006c1e947df80621f7aaf8c471095d57b62a995ecabdf077c55f55ed8aaa18d2af5c50309f63102af4c5e70821579e047808d03b9579602280bcabc7003c00880eaabc317a412d55df852e4d62aeec09903b9576e15092252bb3073417d5413801e504aaebc1cf06a957563cf84bb09fa14e2ae9c4f502d245ba02ec05d028d416e15e905aaba313fc8cb49d78626275aae7c31312a9573610a93b6ab971e0c3c89424ab93033c5a455c78abe159431a55af8a5242cc39195aeab8b0c5c5b3557b8d7255eaae1c2fb05f205048e75319869e4c641a855c182f6096aaa4c7a3025a1404aa455bf839a4592adec4ab08fa0fa2936d26d0a7156ee22f93b4ab730f1c25555b789e64d7aadac201040a0be2ad9d2430ded56c63c587832b561d7aaa4c1df0a7223944718803100e55240ae493392661d2aad7c8cf11f156b62ce85ceab57177c3074ad580621f5c482462f8c5e2b52ad4caad06ce2f32887d0b7221e42921c3c317070d569e1b48aa0ab4b423483b84271dd10e1e0f4812d06c60e1a343c4730d0d568e1d1839f0955568610283a30d0a15ba4d5c9b3136e15ba3b5c9a9135615ba37dc30d01651bde37d876b0ded567e23784aaa7af11bc8b8524f83e21ec427e924f062a4f5aacdc7a32b35567607581dca4bb07c41b1925cab3713f429a559988523c2aacbc09504b55656859932121e124ee38d81690e9624ec0cb54c78646531aac9c7a325d95646191831d16b1563e1b38aaaab1b1ec40f484fd249e4e0a962c5152589562e3d4853cab13008400d80eaa4df49bc29b5587828a0bfa09dc13b093956163c187910e15492e925853aab070cac3864a3d83d6079c51e4b3f8f522cfa599c4b7166556061ba86cb127a4edaabfc3ed1edd55f60e284e890fb14041b3887caaf714743b054478f4e511aabcc13525d955de1509224aaeb0a849129573839a0bfa692c1351a49497627f925caae31ec492e530b8f524c2aab7c6c1093d4c2e0f5930aaadb1eb429e556b8f5a14d2985d3a109764c2aab4c6c306261be2ab3c3b10d76164aab2c12103b9459e8b3815eaac742147778ee508323b9aab0c73b11e5557e75a8ea308423892aaec59b0789556e20c83aeaab3045423455578062241402887d6aaab12ec3d4815f22ce1bd2aa9c14505f951aea35881ca807500c4105513a27e03d2a6ac59b29a95436a89950caaa3443479b841b21e5553e7d882bd20a155360f18367127d533e4678872a87b00dca1e93f704190676a678e3d057a39b20cdc19b035e0672aa5c03b041952563c58783292955260dc8196aa8b0b3c6aa5347a68e0e9a637cc77096e31baaa0c067045154fe8db82feaa7b)) (q (ReplayFast.packedGroup 6 0x51b41ec85bd1202209c68a820c9a8b338cb924d4199c636841f08d359bc2345601d8d1499c7338c2c28d411962360431b94391ba20eac9e98883045e463c69a86551bfe46642ff8d450ba220ba6e8c52d0a62477c6e88653083237faa1ccd810c6e35046588585007e014c6f083d91bdb50e44824d8199c6355e2958531286d35062c2803f19c60f9c0298de107b2083440f87cf1a81338e67180371bda32c46ab83e71bc1355eb918da11aae15e4a364d5799c65c8c6d0971f1aae36cc6c0572399c600dc2c2820d104a221c8ca8dd117fa5c8ab92c3e11b415c8ea768dfea69b4d341d557218cbe1172b8fc3e10ef935662978531009e01446ac4ded9a2a054c6f6571d891e4fc2a36c3e100a551ae32f91c8a28b02448c64e018b0e1794a364d57822a044c6ab4de180a608c40218e011bc2345416789210dce37b26f0c6690cce355e6ab95171bc1151e040946b0a8e15148a2824aa8d70834431881d0a96454c12553118af208f448293111055218ea35820c85a30b44431535f8a0207949af571b82ea07dc28781a6ae33033c99157178da212aab8ac6af0d3e15bab89c37f0c621e720bcc17d02f15b8e02096e2ae23025c208570f865617eab86c327240524b60bf873506a11bce49686f2adff0e842c696fe82f305e4014570b88da567c9c384ad0f121b640e686150ade102c27656a5ad4a15bab84c1cf09d94b6e0bf92daae0f1cb4398856eae0b11b4620542fa85e0efab74c5812dd15c0e2fc8da6ae0309bca9b56ff8bc615bab7ec46d185d5bee01c8401112e466a326c64d0f39177629485250116177420356f98a521494293852318ca0f1c62d48d9adb22364b7056f78f765acab7ac09323195bceb7591f8a987149c29194c2ade3024c06056ef859e354a200c5290a4a1002b76cd3b2dd709841465289a5120eb2b74c3ad25125b92b73c66708c95b9633385250a4e1192b70c5250a465b82b71c09300515b8639f8504adbf22dcb6a56dda85e5b52b6dc8c711215b6629485250bae0ffaa08c5290a4e5042200c08308010ea601e83a925125b52b6bc18f0a0d5b562928527022a119ab69c40111b3455c46c56d1a2aa4fc2b67c051077d05ae8a98087049a05ac3e4429d8ce60a72202c5d708095a0e0168076aae3225499fc8271209127eab6933f093d17f63a0857b0bf954e606b9682a95707c4ab8512786fa1b4c3ce480b83ce01d4a9c45c7813a52aa2e0c5c70b8215ba115c015004603020cdd127045503d60f3812d0156066c404880b10061fcc0ac81bd01e947de8fb8210ad9b1b6425856cb8cfe0ab2490c58312415b267dc8f99082e3ea2b63c6810cfa1e72b62c6d50f3a1a0425956c38b4608a289ac79f0e3a4bdc89a874aad8319dc33a879ca51f46fc39985ef06a535be06b928e9adb35bc6b681dcad7f188410a8944ad7b1ec4b5e53b990f223a49dc56bd83e24c32b5dc6cf0d9a15bab5cc5e50fc95ade3df832d0bf54f160f693c4ad6b1b0425c86f8ad671b4438556b18b9a5382b57c1ed00ea4f169e280faaadf04dc25c956ead531714b5456ad8f720cb4b0b56ab8f5a4ee2b54c5cb23a55a9e3d9875ca36b0c8c8da56a58046104ab51c69d0cdd5a8636884b09b7f109c6df569f8b521e72b4ec7bd0a855a6e100827ead33485c13f40558916015424156838c424f44b41826cad2f4f1407c5695910e550a968c61d25a1520e5ab948316d15a4e1b287a529f24e0ab48c5eb08195a3e2f0860cad1b1aacb45c51d0ec954fe0a28d2f22e254dca9f56898d721d92b43c6ab0cdd5a162e385c123a55a0e45688448087010c02952d18f5e4b441c256818b0e15742f091f10b9d541e3d695068c7b0fb430e87a10bf213dc38d863d122a21bc45684d32cff06ec21c567d822a044c81b4a8986b62a22b3dc43f22c12c365458b1d06c22c328c2c035230959463259650abff1ea4aff4a3383ce28caafbc7a72bed34961898d24ab3f1b54acf52df8c424b7ab3cc0331a71354e0188d52acef15fc8e052c58e524b12aa9c6dd2aa554de2d695368927149424948af8a5222baa71c79f29c5535e08a94d6a6570ddc99542f186fe0bc2b3ac6b905b559ce18f8b88ac4f589cab64ff7847608b47fb5647ac8e0c9418f8c14ace31ea429c566fa1ce3ca420d9104942b129423b4a0f942a12ec25c8a0eacdb13640c0566b8ade1dac25b89a2acd3179c2064b31967612e4598459d8b3a18d2b33c3c71a5d599685e82311fb920160af88050705590e02f9642acc707342744b0f821a2c3ab30d65b031a3d0ab2fcfd70462428ab2ed0f504623fba7a1cf4304623e5ab2dced104623c3a587c651161d596657a944789762be294ec6c30b72511a91ec1e32c1d3ff6711823d2c6e48f4b2a818d045e3d22725ce4b047a08bc7fe45a78b4e0892614d29d2c45307625b8c1c9837306c61452958f5a4a543214b3389762ccab07d60f2c45402e2eb85d920151f5e2bc80510fad384671282351c21595e589830b160d5256575832315f1393ea4a8239045a393aa4ace7b045e3f4a971cead04623922587cb0f292a4b8ab19d1f91cb158c65758ac515e9586e5898ac516493ad6b0d8fff045e3ad2b0dc23d0462393aad8c5a5088618d2ab5c5b92ad549be0f5926eaaf708bc7fb529da53a586a958d60f256155d6af695aaa5c71ae4ad84b0fab56) (q (ReplayFast.packedGroup 6 0x224c45c87d502221f8413b88a9097e135426d903728e6123cb7348a98b46197c1ed903307ce398c0289039115246b4aa08019081e104c218856527720efcb50848f08ee40da454cd5127ce197c3f0827704ea0f9c7319039115218146f6c157203d22a60ee809b102e39949dc91f11a891f862d1921f239e006403380631cca077426e881721ba4ee489387091a89125606380ed0cbe046e825828c818f1764040857b084e0f6c819839707ce398c028802d2072353c214903b084240d406387dd0fc2454c8aa816b0f921fa469d93f9022202b413083390306046c7e390430b46487c6f683bf1a5e570c24786d72e7a40da08dd42d22f2098c13293d1092a123c45788a90316046a6f6c06b084e15ec9f38d51085240ec21090350b4618147b08ded239d031e213857b0cbe0f6c81983e71cc60144016903900d64f9c6a884292076108481a807702ae407c1178fc70c0a031c9dc881703ba018cb9840c78af6109c1f38e6320720f6c8198051005a055c80f865f00ee08bc7e385a32392410438480c722a65362063c5a3084e15ec32f8d51085240ec210903520963d8490f8e65224e10fc0634ded80c6077426e818080d7109c2bd9039084e15ec8278ded1f8e01ac02f83e92e76413c2bd84271bda3f1c02f806b07d2043c214903b0a8240cc731904d08ba10c400d8049038e108481a915322aa412c1df8291243e1234247838d05f640dc33e973d89aa11dab9dc4270af6108481a84292076413c00c8e651bda3f1c035903300be398c826810f0a82117421f9473005a536640e8929204d51ce9f38d5120825cec8b5923e9bdb109c2bd810f085240ec2a08421206a51cc81983dd07b610f4731903d08ba15cc31b8deca8e7084c8278019084e15ec0878429207615040e481c7084240d41da859b00da0f9c81c903d0ae651cc8aa88fb29b2407c1c694b308960a4aa59c45d081e18dc26a973d206d51ce8bc942d091e10c4a399036a09f15ec213904f1cc60f7481994b31f8e01641f3903d0b2e15cc81c810f2e7e10c422583c1112a45543ed88fb29b2407c1c6829104c208c4a6a573f8af6109ca598fc7209e398c1f3903d07ba40cc81c810f085240ec2a08421206a117431b973d206e1354207801100f15cf62b9848f22f2455447d823128b152ce2bd8427021e4f9c6a884292076108481a973d2966473c22586610aba489c26d840cae7b15ec213904f1cc60f7481983e7207a165c2b983972072043c214903b0a82108481a826104de412c801883b106a454c91788930f9e2074331973d0862117431b82830b761b84377901f066e0ad4939573d8b2e0ef4246848f206e135423b801300f1413e827973ca96752cc111573d8af6109c087903902ae407ca5ac38d052552ce0e391cf052216ac1c682faa09f01bc213857b27ce3544214903b084240d431b865f0ca2112c330903d0ae641348198ded1f8e49548d686dd22e21e7426a96909bdb166411b8deca09b15ec32f806f076a0fa2821c421084e15ec81a84312a724584821504b8af6109c130826f208734ec8014f618842109c2bd9035003202748e7900304c234ea732c5eb09b6104a477c09d0bde096a41cc0970882103a2fbc22f2ced17d626d96908af70f8441c85f708523d8c7b08f5f0ae617d47ae857b08fe3d9a2fac5f7085211e47b0457b891e165c1cb86e70cce15ec00483c311224554446890b11f623bc2fa8692907317dc1ea8f5a8bef17dc1f183d51cca054c821457b8cce165c2bd848f0dce11a445988b10f9e2464a5a45f7ae7a413c23c8397059e24bc40e8823103e22c448587cf2096413408a8667107217dc1dd8468a09715ec1cb85970bee52cc82545f78af6199c2fb9638ae7b413c23f905502a651461f18e6ca09f10a48279450a9671b9ca59504f8852054c827545187c639a2826c3e1209950be028848f285e119a41cc115073600d4167892f1072514440e54b3a9661a6ab9dc5890b164102b9cc2bf05960b3c7ab5737ae6e0af41649030ae6f3e3415c8f66a55f4abc07b47f9826a1fe469252b586b24ad20ccc16706c2066299dc1e509ea47ec99d84d0a64f0c2c9935557847a555a9fdc47f034d211e15a8d5484334fec15c9153103a49ca044c8470cd2044c40d87c90432022298dc52f26355cd633f82b2a8bf1e84a2f5733891634c424357318b465cbe13a91ceae5b12a41e954ad83e6069a07ec26f295a20ba07bc0f7036603f2a45c7a502d213eca4552d381a24b4ab95c4f107da5caa9aac0d126aa241ab95c53b2676134ab94c233046e1be2b93c72b24014cbe11282230aba4cbab92c0d72655217642e8916ac0b581493a570f8f7e5c3aaeec1750a2a069a04ac257012a5772b91c3272aa55c7e19586d30e255a6e30f87ad2a025aaaab2c3232b890a7608c829ca8db15e410554398bc6104a9fbc5850af241ea9e9c03704224fdc056460b8b0e4ee43055389a7122f2a9dcc55d0aaa173a6ffc5630ab6173a6f0c5670ab2182a6e8c2032d3536868b891369b0334bca9b95529ab30df409e95651a8b1b4c17d47cda652068a10dc7cd043535062bf945b2ced34d625d87a9277134562ec8602921324249fe4ce381021f22658cd451a6a014c68a8ce31b4214ac29883e308ba32c40768d5915a9345668a857f0af237fc32a80529a2b18dc6718da11a82) (ReplayFast.packedGroup 6 0xe8c00b8486818b0b2c1648fb4802f2674012839d002e0e8c24180c50ab2159c1ce83a127161d6c309538ba7165d1486b84211e153c76b378f1d21ae107c785574da0420afc847574588325d122a3c0370a8d3c7620b84251e395d162138f1cac2b175c20c85feaa0b15f4a825603857e47f24ddc585041926c630f861d134326fcac389f0931b1e243bf870e92a31eccb0a4535873e0e741f485b10cbe26c42b58559004a159c1ce8561002e0e84307899d0a6a561c4b489a10f5e1874322891511d21fd445696030ed6115c0608951271607b406880f908424b0a29ac99d0ab2159c30789b10ad60e742b083a1131a187c4dd845702161dac5f187ad09de14d24ddc98d133a15642b3860f136215ac012839d0ac2005c1d080c112a22f8c9c5969b2e8a1dac28b89ba843b166c10e574b804a005c3e857498f121d7aba3c4f12b295ce649a87690fc14dd60f780f8914f0fb445388a30859125e0f793750a75124647b8491092e204c268496992d20a044cc5737ae725cdaba2c5f913395b9eb7381a2a5171e9c94557438fe6239c29d528b81a218742dc928aab17187494a4969ab1625a44cc96412b0e0a0ca43574185da08a2b9fc1ef25295cc6141845cab172664ac589512e6202ac4ce573d826e5cee25b92ecae63561c4d080d11376078414189b10c3a517c4ce558b9332562cb205655847a5952ac5c2830a2e562ab8fc1c50721540642b93a08a6b540429a4a29ae3e289c3d68a28ae3f1e9c3d48a22addb3ad472587452c6d5b9e0b982b2acf707d49115641873a0e8c24156258fea03eaaf8c32d2405570e30e961ca6434b0c9908934833302ac0cc559d8da2568aac5c45d2b0f18cc1cf83a101d2111aa8dc1cd038e069a3b3c0e90ecd53661508d44a98b3e047c384c11f05050619586d306fa0bec17c81d7028259043ce54b78b9a5bdaa59c1f5034d527e2fc9294a8ff07ac8dd93a91a4951ce2c6860ea19b3e2c16790cca8870b2cb9b54418eb21d4c3ce543b887a52daa0cc51f17c5492e0f284f524953c1e01b803f1e0d2c1618b830716094f5e2ef85e10f394cee25d813506264e628c4d5e72b3945e62c2943a9ebf3ed415f8f5ea09f178cb99858d2dfe1a8c309504d8da64f2a43ecaf515d62a0c57c8afb097621f2825c6b10b25410eb128b9e984f1554a214c1d983a309a81dc12522e122a609f88a8a06f1b44af850038f221e0c3894f618d3a1aa42b74b338f7e5c7a598cb33166137b609f84ae9b431b4436e83329a9f1ee4a4f4d318b521b441e940df873e0f2c9eb856e81b3037c06c8410942b05141e948b98b0a5102454c6d1095d224e0b4933a8fc3079427a853a8bef1f2c2e7908a8af70344a8d440bae2a5aca08dc1ef2b15027636e958680d701ac205857b084e17dc73183dd206640e44549037091e027481e8597084240d42088431077a2254413811b1f8e08c4b3b411b8af6109c2fb8e6307ba40cc04e903d0b2e40e44549037091e108481a840b082210c41de8895107a1134225811a881715ec21385f71cc640e404e903d07ba40cc4549037091e165c21090350aba17bc80187e1097e102c7e392cd04c234ec41d889311720f0c004846688171084213857b206a1f8420584090bee398c81c809d207a0f7481984292076043428594b28fc31084213857b206a1f84207806b8022109c2bd93e700d617dc7318d51142a491ca7b47e18af6109c21090350bde400c2fb8e6307ba40cc81c88a9206e123c04e903d0b2e1f8250ac57b084e17dc7319039013a40f41ee9033115240dc2478597085240ec210903509ba026c2e3840f20061f86218844b089a1f841de48a9884e15ec04e903d0bee398c1ee90330b2e0e5c81c857300d6353c9f38d51085240ec210903509aa171c41c9003271e020423d90410dce22a40b181cd0136205c2078565086211dc7ac848d1a5e00d41de9189112a22448aa8fc7107a1fb446388fb00b234ec25e85bb001a098c3d6812926e202b2454c57b084e108481a8429207635449f3806b09aa17dc73192471152104c2068011089a01e2454c4270af64f9c03585f71cc635442109035085240ec26a883903ba4e3c86e85c707ba15742b285eb08ee34bc25392290f3a09fc0868661051917de04e806b084e15ec9f38d51085240ec210903500de17dc81b84d510724e3c1f4843d081e103404d8565142a07722fbc57b013a01bc1f4857b084e0e6c22f802d013a40f42109035283210f4801849501023f1c02785f70f9259f47ac45f7903a241224acda124a9031ea6293f0813b109c2bd84292076108481a83e707b6398c81c903300a2031c2f7809d22c2171c6988431097e40dc24783bf112222dcb73857b084e0f9c731903907b640cc2109035085240ec06385ef013a34c481b91610862014424783bf112a209c2258e652cf651cc2fb8fc6818f15ec21383db20660f9c7318051207201ac9f38d51085240ec21090352006197c06380ed015612547e3859b1152135486e883904fe4e3c148847b208237b41c093e71aa20e3cb63902708ee1d047ac848d059a0f0ca3f836e915315ec21383db2066400c24a8fc70b36031c076865f07ce398c0289039206e123c1e187e1912a20f4b764495884e15ec32f808107b640cc1cb83e71cc60144016903900d64f9c6a884292076108481a84951076))))) (q (q (q (ReplayFast.packedGroup 6 0x5cca594017803e005a06ac3052b99007e00f964081a70d9ca45401fae96007a013c6731091007e069801f004e15642b3860f003e034c32d802681a7034c2b0801e81a7007c22a85171bc2009c0698517003e11546f0802713fe115c4ab89fb13621e8428589f50e36035429384ef0a3225b40f081690926124206ac0d1019e2682013c39d073e0e8c06a802706e210841c98f0881ab0e7c1d180d509a6106c793848f1e310e4e2478f0486e30e741cf83a1074626f2013c4270832009a06ac39d073e0e8c872848f21a5034e1b8837712d226fa013c39f07420e8c78a848f1e35007e4d2959d003e034c42a802681a70e7cad183a1074612b40e6878909da060c069851f12aa077c1cf95a30f220e841d184ad03aa111c0e6878909da0dd4ace89fd13ea27c44ff852502d21e7c38d845508ae27ec4ab89b101a248b2069c5172b3a009e4fc84bb13f9007e1cf89a52b461e441d083a3095a075422381cd0f1213b44aa8375026656749cd801f09de0e4c1ce80d50a6a28a401381df0ad6289c50f8a090fc20fb44708f07119a034a2b5c18307420e8c276829509762814511861d06a227a229ac0d5134a14d428b95a30f020e7c1d184ad0f220e840ea8447039a1e24276895506ea1afc22b91ab12e625bc4bb897b129a14941f687a10c3a1c6c06888f7115a4b0a29ac517134a007c06a95a3073e0e8c25681cd07421e24276813312aa56749cd84ef0ad614d45108a1d08ae257498192eb12d227122b5c39f2b461e441d083a3095a07542238a071416115c4ac930325d625a44e0453583be0dd422b853481ab115406a4535873a0e841f68f0702d214941c980d311a6235c455887b10224f44068895312c2573c4e540d5803e269429a839f2b461e441d083a3095a075422381cd0f1213b44aa8375026656742778393073a077c06a8a27143e28241f68f0701a6234c46688ab11c24f4429d89c90f6225a206ac133073a0e8425d8a1b140a0fb478381690a4a077c1ba839301a6234c46b88ab10224f4406889c7050a257a069c169126a133c3ba811927d622bc45d80d301aa003229ac455004f0e7c1d184ad052a009c25d8975035f071c0e681a2804f0e7cad1879107420e8c25681d5088e07343c484ed2b3a13bc5138979143e282443088e1119a42cc1a889ec803f06bc013853512e21464508801f0976285a00fc51d073a0e8c243856b139e144c277839d073e1a247ae89990f7e07d41c88707003e0fa22b0c4b713f114d60138535096e15822b5c6b32471134e1cf83a10746134a29ac39f07420e8c28c85170a1625b44b9897b08aa11244bb8de112de17e41f684d3a206123c87d4027804e12e40d789a4804f06bc1d084d3004e285c28b850b13e6286450685350ad628041f692bd1dee284c055845b12b515aeac38451089e270c4ad9303142514d61b48367139e57c44cc40278a6a134c0c181af0a2e1dac4cc920310860da44db856b004e0cb419582af1eb606344ec48438ad6009c515832d0656274c15793048ed70d9c1b189ff13b2115c05589628a6b14d43b58843083627f491c86b3139a04b41cf83a31efe123c7c149d9873a0e8c4ec848f29223c224ecc39d073e524478249bda1aa123c8674843873a0e7c1d1909d091e42623b5c39f07463bd42478ef889a706bc26985618ad615642b385610ed514d61cf83a1074642a424790b089a712dc4d241af89de0e7c1d083a32736568c256959d0d7e1e043c48791026607340e381d509da111c29a895505c2216c42988711086287c50481af12f2077c0b4913b139225a4aa68a2b0a2e27f451383ed2cdd06beace839f074612b40ea83a12b461e442238a09039a1e242768a1f0d7e04cc4aa82e110a621c442d88ad10de23a42778861144e145c51589fd21e21c6c1f689c909a625a40d787a5071521860f5851d277a28aa421c4bb1086568c35f839f07464e6cace8781095a071c29a813312aa0b84429887110b607541d08791088e07343c484ed143628140d1897503be05a44e5913b138d210ead186bf073e0e8c9cd959d0f0212b40e3853502662554170885706ea07541d08791088e07343c484ed0a2e210c28c897312de25ec292871b0f3e23d422a861d12ed215628c896c9087568c3c0839f074612b40e386bf2736567429a813312aa0b84429887110b607341d0878909da07543c88843073e0e8422389f513e2077c0b489cb227626fa421d5a30f020e7c1d184ad038e1afc9cd959d0a6a04cc4aa82e110a621c442c884310aa218442d88ad10de215c1ba81d50f2207343c484ef073e0e8422383a309da077c4e589bd13b21e7c6ea89db14064d0c4f349db8a4a43c438d88f508aa187c50349d9941643c451049cba8f625a24dec9cb138227144b5c3ed23ad25561cf83a32b461e04ace939b13c212ec4ed845508ae46ac28b89dd12aa25ac4ec89e325d64c0c4b489bc8a6b0c0429a566f91d221bcb9c419783c605a40cb53b18e361e943a5530592f628640968f5a9ebb283450c871b2d253d6e1cf83a31eba123c7ad52f183a61e72906c65b0525465636982f89093046419d829f1092483278ec1730699007e086801e93af16148ca499d806e020c98245358722275a012c57f0bae4ec410840178a6a00948c6839d074226749c580170ab2159c978839d0742147478e4017873a) (ReplayFast.packedGroup 6 0x156c2b482010ac609ac131828b050e21147ef888b13de266c30796a51d9e3f8c2108fda911714440af4845935a25f40af82010ac613bc27a89a70e52480446a9235131626ca145c965132e26644cd4263850a21141028201013a268c13189ad0f5a27ec4f6897d136608b4117823122d1098e143899712fa4aac131887884d726a44b281e504d60a141458845929a264a145c28504c20a241028201013a268c4f6897d136608b411782310f5245a2135c015004602f44a7896504023b3c055899a84d30a2c1428269050e25944d4897d129e033c03a888b108a09ac3b688af1335222e4be8287129e01d414280cf12ca0794b12426992fa0a2c102820302be4924142826104020a344d681f90c3e488c13489fd1f820d5c10a899284d30c0414289e9064e26cc134899287130afc9f0428b840a080c0af9249050a09844cb89a905120a2c4ec87b1071221c48ec888a84d3085409a86c304d126ae35c82d4901713ec9b547c18f8246aa184c28504c20a22132c41d1d29057e500815e83e30a14130845b0515057e184880b050a09844cb89b912fa26544d487a506b607c4955887510e2200c8ec89fb0512057c6b7826482bf03b48ec828502be222e98a826588a6267a0afc017040a08041428215132602744d189a90a4615b42ad85690ac609949ea86bf0d820bfc17c89ab02660c04194966b131e057c104888a871307a41c44a0190160a1413089fb08b60a22131c28506ee0814100821504c6264c04e89a30a4e4d8a4fdc28504c20a2a184c9b9040a080c1a68173061225924e7c4550a3d0c26405830906ce265a184c285139e0c244a6c21512f90c2610082051f8a080c7e0834d02e60d3c38b894d0672202c4cb897d134e259418484fb03c6522c4ac92f3006e0afc2c191f727f1202e14282050402080c40582871402280c4be89b9042a1e844fd8f1d069e259438b8a05131e0da40968f4093f7280440589b90f420a14501897d042a0a1c1028201132a1c7450289fb131e0a5c7e24a05850a25f410a861f06ee08044f48dff136616e436193a11a6e24f2501ca03139f273c4c94a0393260a14500861f06ee0814100809d12fa26e44ca89a30f421c7429389ed13661b0447a89270b720c94b5a49ed840a08044f643578ab608042b182031f8208c4116901306ae401a500c80b050e26b24e7c2050402080c1a7834d0f1255ca4e6c4bb24dd27060fa932490170a14130828d138226a41428377040a00741008203002a27344be89b9129e1e8c06781ef00f2202c4e78993042a04d47208e3f05720cec4c7899513d2253478e89b3134e259425d95d2939f005c2b682050ab615a41008563013a268cb3589cf135627b61959194939f04dc3d183250d8255549cc874324d9202e1428205040239144ed8215046217344c989b3013a202c4d149cd929e01d44be49c58cbe0a324e0c28504c21154146498b8b723f821abc32b0b9d0a164e289a91316270406e8dd105020a144e78997132a0d6c1ab89b9161e263a142c97d1316270406e8dd10c2e0a04085810d050a26b44cb87ad03e24aac93592b110ee244432285b113da27324ffc5b90c89276e1009636938327144c589c12e62276a4f4c205065a27a24fec98f132a0d744b249fb931e26e41af899493f31accb7b49f1840a080404e9195141d276e4c589f1138a2704100820308ba18a413f89db045627ce0e781c9034527c64f889f3132d27d6355871093e7262c4e089c52e6127c61c08293255621e43fa926b03e2262c10082030c52196c32f827f019208ac4a780fb12fa01bc10096551d6a27b6214899a93d31acc16a49e781a24f124f1c4ef035527867e98231212927767e782312115276e4e7899713b325941ac899492e303444b849d383da588a455c3210b7222aa4e7c20504060d341a781cf0f1637424e2c98b133611544e249cd8402272eb2a964c9393187491e49c79d9a08bc70b49c588ae15a44e080230822156c115860f138a26b44e392ad129e25944e080ab03c2267c4d3861d01a20fb498049c78f6e14343948be309ca11f43ae49c5935a27144e0894f133e26e406887a1274e24543fa933712f927162fc89b893870c7cb5749c181d218cc6e849bf87da4c824dec5f30c8126de2ad8569297526c630e81f12561269686382bf2055268627d93b0933313fc935497b8f8a46aa17bc2f905ee1e044bcc1c7072125de0f3807502b125d67f2822f1d1d25360bf894c92e718b413f49718f564f124b7c8550e221b4c197496d864e17ea4b4c7890f025c7c1a846f58d86215c4938d25275e1bd24b1c0170d561e24b54866e92c307c430e88aa8e3f5ad438f956e92bf09bc145495d8b3215e411885be92b71b3c2d749598f4a53e41c249578f624f124aac365159d254e2808ac4929b0814101873506a922be0f284ff0156544a455c7af25412186086829290ab1eeca1248498f624c322b5c6d30ad5210e06484468fc31efc3b5c1f9072115ae3d996168acf1efc2fd45618f161d8229cc7a30a710c36361830d0de915668418eea8a6b1e243b044d39e763c8c86f84211e25126660090b7214a105c8624463876e118c9204493825a126208dc1ef24f2046a248c77508710e8e3d48a24874315d48c08930873f0c641928b66873b07acaea43938f8617ea1b8c8ad10de0fb4b3f92be803f)) (q (ReplayFast.packedGroup 6 0xee420644c189821df663f8d931bb210946798cd4898305341f18ca51b9a33cc66a81530ef905360a6852b0a6250dc5fb414d8a5a14c4600840d029a197c32d8dd918fe0f8c6e68d231949053632d865f00a6105c20e8da907c632e411e841d1802105c6d483d51b860f8c65c8df5002a197c02983d90c6e13bc3cd87970f1a1e143c9814d0b5e27ac3ae8e0d09821b9c0188de922fe545c514414d80a60f640a68663076215ba0a6c3990af216f40a688fa991f36dc1ea8d9c9803196c6004c69801e519a260c52b0a5e14b4260848f18d213f46324c8d8cce19a46cb95171aa130063cb878d077217c45fb8c0118fe376420b8da898ff108c20e8d929803011422c90f697ef2fdc675841f1bb12fde214841d19a90ee62ae852d0a62549c8ef840f003247cc5fb84ef0396074c0d28c011bea34746f48ceb1b86123c0c783b8980310a466f8cc107c6054c6434bf797ee36a42148ccc97ef108c2128cea886b10d41dc4ad589fa2b12515c4f123f5204e0b4852501a2204c28d413b8d9604ea4bcd0b3119a2384acd4969864e25a4aec82fb0efe25e2326c6590c9928a616795f4944f00449034a2580824d12358c4fd29551a8635886a10add288ea9b8d2e944312dc9c84a1fa9d60aca36ac6d5027e12b250ec5890e0e31fa50dc8851102242c3e7914a943305fc39a94eb06a223bc0d692da942f2ae427d8bf6942713f49354a118da21c3a507c137262d202e0b4880a941b1eb43224a0b8dfe56f2504c5f92c1d276e27d89da833307842818198940f12e4360831d2a55281609a81371359019603480649407172c2e2856e940313f48fd49fd8f72543a4fdd421082617ac3b149ef91da21ec8da496f8b9a25ba4f5c213244e168c02142d185a246c24f4c2ed0dbd27960fa95dc81cf039c01449df88da4dbc28895be93b705a494394cf2a9927660f7927a93ab59ec14746d5895634bc36a82ae88a7024c02280c10b1e178c229860e937751541e0446b822a11aa2b1c5630b461684036802886e313dc30e83709373142c2a181c726dd26ce27e949e935b53f410e49ab8b4a5a7a4d3d15f29a90c5618a925c802f005c7b0440b802e102a4d0c0172e29267e00b96e29337005cb834999802e5c2a0bcc01702f11f3600b87cc932b005c8ed4993802e4ca24c7c0172d51262e00b96849313005cb5d4987802e4b822e0c0170b811a9600b86a4930b005cb35462f802e18ba4c1c017191d260600b93c692d7005c909494f802e496a4a6c0172489250600b89409297005c8fa493b802e474a494c0172279185600b86148053005c014456f802e15ba3a3c4f70c3a17e43d0871b06e224e43a348f586be46c2445cbf516cd211609b87b12e751a0634084d708ed20fe00b916b0bda5c52402c13512ed1fe641f91c28faf08c47bb476d9f86397238fc1e910091bee2e686d129c11bd676682311dd907460e892f08adb0d9c4d0451b89ee25aa0a0c7bf0281116e20d96fa88a31ca486c4357807e26ea19fc32929b10cf62d4972c861300dc494429981265792145c6cd2d45039600b8261050a0392135c375245909a627d893a84c707aca71424786d25522122c23d15a908ae293958083631ea40d84217847a1f5a0afc1df237503ce3d586fa80470c74a964015802a112c0af80f30ad2008c20892c5002a09a4142899b133e269cba389a90a36116c11581aa802b27ec10b89ad04d2005414282050402080c4be82151f823f1419f8297131e27a450287a71365085e4d6815f01e659ec18087b904d2005414282050402264c04e970f12da37fc1318247048a25f44a589a31366263c3d385b91fc240b438f82170412081c14d82992c9d098e4c982050402027400a820306ae098c4c384b9202100560af80f304d6042c00a426b8a3a06aa00ec1ed0fde1fcc8ec8877128a1db41c540158612253c4be80f302be07d4aee967b04d20cf414589b3134e14940b68285019e0ddc00e801500f209aa145c285019e0c041bb8205040226cc4d389930a4a05b404e828b13450cf60798269003a00544f4970f00f2264c1428205040208544c7829700ea3902135c1e70ff20cec135428b897204dc0f3807526a5098e07989892e1e26020f8c4bb2a46062618986f511c903ce4b2826301e607c4143818908a2267a0c4c99b040a080c0af9249132a0a142ad85690c1e06244d384f92b2903ce4a780ed01e625f41428261051a0a2c32f89da8517007400a807884d30814101815f249226520c4c7b7260d03ce079818906b2265a0c4c2050406057c92480f313b22792079c15f040a080c92489fd04c6480c18081e1050a033c07682050406057c9248377003a080400a970d13d201e413489d5130627ac361821500ea04d41718c8d10b61fd40e1818901e509a6076801d002a098c03c89e92e1a078414282050402059c13489df1312085403a826b06763902134c2632e1a264c076801d002a098c03c8269067625f4135c2850402080c10a80751c7d09a6076801d002a01e414280cf06ee08143fc8529192201d4224898484cf1aac19b426384d226a4131852312ca0794102820302be49244ca8167050a0ddc4fe89d906760cf44cb89e913661ea425d826b06020c9c4c986c30dea1fe413388f484d7057c10289aa84c7005c4d4896503ca0814101815f249226540b382690ada) (q (ReplayFast.packedGroup 6 0x16649104d6991920302083c10701fe07726b3c5790afe3cda6b1c93b0eb9356631093669aaf006c23b4035806a1ffc3f593609aa304740a34d338b0600eca774d2da4c611a2695c57f0b063efa694c6150959348eb6d84bc9a43231c25e4d1d8f2a1e1c387438793420e1a688c2cf2181342633f82ae9a0317ac20a4cfd8696097a67dc729030133de041805299e746dc95b94f2942f285c5b44ceb8f7e1c3a66fcf5f059e0af482a499d872e01644ce4cd582ee00a2666d36526d127be4f79522999310243989709088d25a6150896899831e042a14cbd8f6e14342a14cb981ca09fa658c26f11dd32b621e92549953019c03181dc8d0b04943429498994b0d140ee4ca1a77e04f423b4c9d8b0249a264ac72b0ec1323e3699582991b1c741b0935e991707d49304c7f859e5242274c411081e17ac27449418b0e2504b474c738da21c4a032c3dd0961010e021806498b3010c9a24a25808628924d5c04313551936021864c987f010cb654bf5808646225f8c04327ad2cc60219440812b010c04a4ac780865cd253cc0432e2528860218d589297010cb62494780863162464c0432bcd20fe02196c68f3b010cb60419b8086066a3c9c0432d011e1602191268e2b010c694469780861c5233fc0430cfd166e02193808a63010c9c742f180860bc2297c043248d09f6021827c8a5b010c4a3452b8086489a290c0432339118602191f08807010c4a543df808645aa1ecc043235d0f5e021879c83bb010c0ee43b780865b1ca38438793121c3a143c0430bd220fa107c3232d79074e23086c50939010e0e980428397017c965414d842a54e2021c04307c6072a029d273006e5002021cd9d029a010c6d68c8d0396100c3c2852b0a5e1e4c298805317e2315c25c8c610e1e1c2c19483df251a363c695942d1122242c2c1869680a705340218dad191a072c20187850a561e4c296853107ce0f74029870b1b1e15d4373820f18e617441fc840d1b25083e1cb86971232247c40d88c9076e12f20a6c04303961e143c9814d07ce1c2a0a6c1cb07ce010c6d68c8d080614bc29880530aea1b9c34b891b0f9e2b1c51080431b5a014c37381cb0a5614bc0a6810d14f105360e5806f029a03444ec41d78b36206a021c1cb07ce14bc2958c7f03ae36740a68cb11a0200ec23d8d970806014c02183d90af208c4143820f17ea207425c82d311624fac6a841d7987e31fc6b3852b0a5e075c1c38053008608d4598438787ce072a0ebc6b30396100c3c287931a122d9c1f387128397053465881cb03a6327423f81cb195a0e1c65e41cb83960c0429041cb8396075c656852b0a620f5c6458c8f2e42014a647c585080614ac29883d9047a354c40f87cf1a59322e201852b0a62367464783e100a6117411e8d530af218dc24dc81f0f9e51621ebccad080603b41eb8d9d191e0f8410b805287af11640768cad0062100c2978531074a1614b178d3324aa0fa42d191c91bee042c66f83d7104a221c9d643d7861235fa0ebc1d7080632541c3949119390e1e2c18403029a32c423c8c8b195200ec3338115093611a42478ca11ad20f5c02983d90dce0e1c8bf449b88060534658852b0a5a22ec4588801123245d424d9638992b05346588cbd08fe074c64e443582d2492a0edc5570b9d075e69183e103a6054c68041d3880652420e5c1cb03ae33ec0ed81d3086a35b2648c65f247d14860ab8520990f48fc17f4bf780462dd2567c4272c3d100e567840317ee2b3c0218053046231fc8bc8d7498ff053423f8cb088070b242014acf97ee2b3c383852b0a5e54346bf82c91a2130fe0a68cb108fe36725fbcbf71b160b246904c01847a45e25fbc2cb059e33f2591c02104b92ade92b8228942f285c28084f3156d2b3e5678cfb058633f2567c2c50592358a290c1db03ae072c0e98520958f0f64a584a8daa4a1052507c655246927ae5b08b6309e62da23cbc583057e58ea3c6c02108ed1df6085828c8a4335b465681511a2110d60a9815519290e1e10993b2850f00ecb1e41b183d2283a0a6c52b029a2e7caa389eb029a06c421a85210f2e13bc143878d0f0a14b41c3865b0eb90e1e34486ab14523112143c52d029a551c0d889eb086a14843cb83870efa04dc277878d0f0a13d4143865b146a2a343ae807506321aac9c28acc870f04dc25b87b1070e2a8a290d5470a4227aa3bed5fd157914862779510898729c42798a6a8773303c2798c1686372cac2798b22836b04dc9e741b1829a13bc0e581d31aae0694567877d15961e344f5878509de0ee430e87ad0ec214b40a68ac7086a27ac29086890d721aac3cb8acd096a1b0418d81b107de4e5c26181b5187d0c6e18d8a8c945307ac18e83ee8efb355c514877c959f13bc0e981cb1aae06943be814d0a562b24514c191031e33224f5c14d0a5614b44f58c4d188213ec56449eb8f362b3c2798ac68efb0534295852d13d6184468e877d274527ae20184ef029a14ac29783e11a22122c35594348f3713d42808c468f2f0534295852d2a5d1df65ce84f3174913062b285570c1d0ee60a6852b0a5a14c46178c3109ea2b0a0a6c4c1077205343be44c1882e107420f814d1b5233cc666414d87c20ee4260841f029a33dc0a683b90982107c3cb83e319e6321a3cbc403029a0ee4260841f02a633cc66f414d829a0ee6296853129da) (ReplayFast.packedGroup 6 0x23aa823d047057a3e9a5f3c93722925032475c8eb075921165ef8be7108a2faa81bc6ff17e226827e1cb63096e2d7a092c48705b2049450f84769e472a745b4836116ad06d625b81b48f9b00543e646078c0e3c8a13dc27b1f8536fe2bf8d148f3713fc3cd430d8f560c32664c0391b7d31e63d38c78998707948e2462b8c56332264ac67b198528763dc8c948d070b4c50e464d8d06193209fc13f206d0cf6034833ca6af149c9ab534d80664d329b0c7a727554d7e2f19732a6a70434916531783d24c5a94bc7a7252d15ee0f7857aa68f13fca83420f8972083a89ac6dd2a7d1e4e1b091348bbf177c3c946a5802a1a929a2cb9f2d7a2e229a1d17b0442568299bc2c905963dea931d263172948f691e8b8ca3c7478ca4a5329ab3e543270fc0151c3d2fe6a028486960f121c245851308ed2afe1838b0695732fe455f836506ce2ae2992cc170a022af2615c55d17c300648e74abf97c20da455f4bf995be30ac1b18bf8a643147c26c8486930f56d44c350ab89aa53ca6c7d17920ed34766c780171a3940a6592948f16252c4609081dc961b1eec3864a899ce2109c73d435995122c341b3835916212a2654c8a8915150a9e153834e990332047c282bd205124fe85e8e87042e42aa3a4c7a50e9224fa7eecfdd05b14c6ea2189a4a15b42b474450a98c2a12ba752c5130351387e4a690a899ef108467b45318a62387c20c8e268a63109c20d8ea480ab120c29880548d031a04245530d89ae121a856d0c3262242b2560c4fd09fe2b0297ec7a325f94c1e1b28afaa60b5644ae28b94a6072be457a930b15cd4c061f18e74a5e32f1c1918b909eb73d6c1eb525b96d2496c5ac52eba862520a909d2132b4e2e5a971c9892d0d4b863da8762a48349045c852c393123f843a783d6a57b026c20745c99952473a05dc5c90add02e605c80bb00514ac65b1948516cd427e6aa909ea5572e5c27e8b88a54308545aa49958286265293dc501179d49e65b98215169949b60f1838aa4d300544a75263955e0d9c5e7525d86b251e24a7c28b0d565a1c3c486cf129e431a92dc3671539492e39483d6a48f0c7cb5e5245ad7a2f1a920d58f179148f65538367177548e617482d8a45b4b8c913c23d2af5488602f895aa4270d941b18ab0a40f355473f5201a40208ec11c8e8aa40341ac11e8e6ea3f738bc1178f40870b1eac1c251f7866a34bca8651f58afa542c2ff51e9a3d239c28f9d08b047a39d28f8c4bb15e9478e192831f1729476e5a88d6f175d475ea018210a3a72bac1858ae69c9308e41168e48a3770894295d3e70a5546e638d8958a2132e7c5a68af516e62eac8848bbc804b0e6401251af8a26103a511ca23013935b65cd84b7173d188e3128622855315d46b642a7854e0aa41974e9582f2139a494c1cd013e24a232cc4fd235d19361a481210565182630486070cb219544c48e950e9e1932848d6e705b12ffe58e830f17fd39de73b823d212146c68ec91b0962b2c5458b4b35966a12dc59e4d9d8a5e36728d8c2151add46be2818a929ccb024c732494b92965b342b751698aee45a284ec13f21393cee36c8f3aa33b3f34118907aa32b0dec0ee51898d565a9a8c0c531090d45ae49483349adb08dc6b65169a68e16ea8afc585045e54d289ec2ef028d44ae1e6802891a312ec46851278bda0f5a88fc2391d5d44261f6814ca1ef43dca0e4fdb86f60d147ed5103967a46e458e50fba3ba4f6a87bc4212255437e8368ee3084e418286cceaf222e085c87f50d3964a2ca44f78b12894f129c24350cf828a1b7415082fe8d031a0424350c78f6a1d7a860c79d0cfe0b6285bc6070c1224ec7e050b18da2051a854c5f10add097604c825ca13b11c42564b15896e2c5284cc4730a3d1cce399872f140540ee2c3860e9e371c548e446f98f4e1be263cc7a90f3e31e21aac3550e5e3c6a815c5890f3a1af2811c79d107e121a808c4172211401e3c887830e1d3f8e81d917a9ebb0dec1eb83d91eb9213642693ea9fc326243854fdf97e218324cac0b913293f76a0284889fb7077408e8d089fb31cd4a9e46238c462684ae54dff803237fa797cf2b0dd23cba647c7bf191d3f4e6548222833714ac0cd4fc3a8460724acb855d03353f0636b83d69e330dfc1eb86dd1e313bde77b8f789f531ecc3c24f838a0254ea585c30b16153d8629582289ebf0bb41eb46d5835a1b52610cc2118553d76397856e9eb74c6c36c856e984312dc6104f3b879616ba793c44b24a93c8e3148261050a0dfc3048d8e92f313f44bc4f1b8e6615ba78cc37f1356478a77ac55d1de93c5677486e71dd93c1eafd8fa89d833afc76384191d811b5e36d86d70add3be62f583d69def0af48114ef58aca1b7a767c6ff0e0a0f5a6ffc021028d37de6ff81571bed3a564c4870c8c272fc459886129cbb1b7c5984e419c8a3d040a98fdc9c7f16acba04e0d9b1e18326ffce2f02aa3a1a6fbc1511f0937d6737961920cd37a69f3867f05e62fc42b7445388a651126f0c7b30ebd37661148993125207726e8c1cf0392069a6e6c7890efe1c3258dcb1b096a2c526e1c1a1033e07726dbd11f066d36b631b94589b53011487b4d9d828e07726cbc5991fb1364e83782cf1ed135d62cb8d749b1f26242014d8b888e11726bfc58f0c1d286e3738a1b2cf1030602280c09aeb15dc9b94d6d809e)))) (q (q (ReplayFast.packedGroup 6 0x84c14a8ff492471d2466a85cd2a4e29844f884b7124527c62e6952714c20a4c2d88b9113e207a42f98c29089a54a630e8baaaa4f171400a85cb027e549c2b783db2b3d27c62e689f11789549e2b282af056d248e0f58b7117762e34491887911d228045cd49f18b8a17345c88b7303d2588c43a885713e254865da94cf2a4927c69db82132a491d2666a93e70b9a16c4a9089f10d124d0c35587488c5f266c31783de8e930a4c530844d0e9129865308bc48e931d2425b8b8d12c22e9a3a4cbc9172207a41b287490eea4e8c6144749a7461d22a90cfc316c62d945ac966712c22d724f8d52113e217349f385cb0b8a1b4c80384030c2154862e69521178a12dca4a8bb6aa4327c4a9084b719aa4f9c2e585c50da6401c2019527292a2eec2fc8b9aaa4f425c165906caa4327c49f385cb0b8a1b4c80384030b9a5482a92d3a31c9d54865c88bc9270621dc48885b127461902a8ecca92595545e0ea8972a687172c4f895531b0245ec7f191712686547c316873307bd21764b593e48c7f187c10a863f10ba0b8aa67d1372a825a82a4ac3db1a5d50769d18e7aa47b45c489b84ab095a16acaa052398f7639349088b33050646ea0a1cd81044654dc11281432d9947de30f961c873f0e7ca4a4ffb8f7e3fea8c2ccd50f7e1e148b3916986320c1c573412182420d4a8b3cae520970c3c5aa4ffb8f760a4a79bd0670596423a782c11d056136163f0856701853356a6783192a4131dea658b6494bb5984b2f486d806a21b41b5487d90fa0d3a4a7c45708aa0a4a43ec351049e3352422c40d06ff121c26a848a8513588c1c595f718ed0496399834e81cb03941bf93e481cb0c04037810d07ce289c1f183dd05260a2422584550ca2196c330918d01ca0cd419b8d2f024a1a2416986b9108a45842088ef91b0a47dc176827f039e07240d1887d2bde59945c2923d2bfe459a092c10d0526196c1f180e5066e0f7419a8a27231a198422a844b024a21168fb938b27590496513841124723be2072c3e7021a0f74149865105120f8c22584550cb6289c8c681250cc21e74a0e86b3065e256c69786ff0dc218dc6418015060201bc4a786af01ca3d74015951f108a50c452e8ec1057a40bc0358edc94bb35b452e412587ce04349b282930cc219443c288550d9a196c1f1801512de412cb7b828919060b645638251024929767fd954f22d246147c94845ac8a21149c58be31d823cdc52e949129fa11ecb3e8825103e1ffc3e781310b7602ac2cb8f04a4430af48135185857a40e27f4cfe9046243a2829d2530ec13fee7d982bd20a5039603c805f19060394383801512d63b3c13f85ed24413fe6020924d19713fd612895d712e536962bc82310b3236927a3d37323ea30eca818c0c9dab599476a82312232444488b8f2b230a3ec276acffb1fea3fe47a391851da9544e3688b0f0f66258c1eb4c0d981a12e460a5511958a12dc5c6550f8e1620fc501550b8b0e171470651f5986612e46164ab388b218424aac95517be2acc1b38beea2d345a42a591f494d329b425b8a68aa0f08c47f64abd85960ae4820495592aa305c1b48abc92ab0d8c4aa4f0daa0e3c340c88ebeaa0f064c0c68f94a9fb3f2410844cf82d2133a490c663124151562459455090d13b62f1881682f305e427654f989c21202a7ac71108fa5c5aa77c2c91a9149962a9926495fb2d9c1928b6706262bf2905d4db061e2dda588c03d2415047608e8b10a9db4e3c30854e388b2500c30854459e7624ea989c7950f0e1c4a841c6d30e151c363ca87870e193b9ea3389a08ab3420c2ac9445082e3b9a783c4112ac52c1618c8b049d833b047838421084e3e3a306c58d17e21d3c3064a61896e2eda52eca61096e29724adc22112b5411e2bc931304193cde82394e30832106c79b54e3a08e43cc2108f0ea9630c64a5854d99df21032a67cb59063e2b92a58c31f17bd52a6243848b2e661354a92549fabf219ec8cac121023a465415653618b724d84a91545589b211da627cef908252c261cf830716111fde8e587f7274d30ee61d84b9189d28ce5199454a92b547457c45e78bce17ac23093b8a4971ee49254ef98bce3be2a11d5e92845522e4ae85792951521653c94f504f9520e7d4832ea8f31e147b052c3851625ac9614c19896e306284cd099090d51c6b248b24a8cf17b42f48ecea8af1e141975455825a09a281bc705206d252e30887b3271e1c2a323c647129551168418ee4a76314640d54fc9807e4ec2765cecb00d63f22825d04b1fc151063de870aa86f1ecc3b0542587ba362a7e0c37d1f81508e48983d6a83b57a4208840f0e623b3a7d7cf29031a3ebaa01cb0f16615006a798486a7c3177c81d4b0b96162ffa9ebc34528ae0aca9d9d67315d9474e9d991d2a78f2e4c9e2c31f15ed4ece18f830f16d54ec601b803b1d7d4d963c4877f0e152b2e9b28acaa75b2e8c5c489ef173d00d60c68034a7574274a864ef59dea0f5a0edc55f03b54e6e340846097f72fecb2b5221802a01e4910856ea7231d9c22e52c38f664b0a977c61f25dd4e3e2c6875517e2183a594cb2909722c829c0cc53182a0d9c566537394de12e4534536598a2304c4ed8c42a6c754a45e551c597422bb42dc8ba2a05b175c8fa4f63a05a0b2415c8f62a05b40b415e8f88a2931e944f35047a1b6411ca4848eb8aee) (ReplayFast.packedGroup 6 0xb2c97e463f9c9e17e45d141db827e54340ed839f14ae01d41ed93ab1a5e0abc72f82b91cdd0a2609f950d073e216442e87430d22410c144923f0b12162c245851d155604b47168f791ed6109c0858f1e85132f1c3d385b12aa62dcc31f8b9103d20a2443a8857124e349415f93a48c7f0a04b3d8b4d1556085431f4691978e499c5e4869123d6425a42ec13f178e54341cf885903b6294c03a81e725162eac1e3966707c24eac1578b7320861a7472f8297151239ec5c08e1723d64dec06148598b622be45728af503d612ec3e585f7247e16847e7907f004621a44d6483184723ab23fcc7cb247e58d23a4d67b05251d0e09f869c8e770f1c22e469da77240ea2b4c31d16110b463c5875e836348d41c881c7246d04fe37081b1027e400c9088569230a422c73a89052622207c83f87cf12ba3f3c89b8b331f520b44575456983622b940d8813f0e221aac57d8af5016e31cc3df8aeb2b1a2bb21afc091048309ccaf0413f83622b9457a81eb027e33548b483790f7e1b4c38782410d561efc369870f0d120de42e68af715ca25f42e585b115f60d7c1ef81410cf625ac57185692d3628e21afc97d0b8a172c38b873313362ba4579835f2b6d09069a180b6827f06c409f82410dfa1c0c35593e70b9a2bdc2e58afb1fbe423418ac5f915d90b4657a8ae515f60d94a4742419e6e2b9209fc1b115ea07ac2e68af715ca02dc36893cb027e2beca4a8ae704822bac1bc87bf0e1e1a24afc82d107be185c18a42d192fa17142e5873313362ba4579835f052e0b440a98e5e8ad3173457b840385022b8c30f831593662bb2120c6d127962bec57a81eb0b9a2bdc9c1887911d2280457641b1848206c48019211230a47ca181c319063e0c3c5eb41b1862a0c0c18a85c50b9a172c12093e71cea58d41008213226e5b0c90f94cf006209dc137907f0092006c130900d072e06c437e870307be57e43ce899b1342408423b8ef9210e420408c934883634f9c0d887bf05023424ba6828780ea290a0d8d08f27ce06c414387b31a125d345b28b5916aa2d7c0f594dd2c4506c65c88bc50f5e06c218ac5c50b9a172c12093e70da656d418a8cd50f7e1c3c3f085690d3a1d242014569a7ce1b4c2e585cd19aa1efc7ef911f063231da18ac6d32b6a17142e693e72c6a0c5438185690fc20a34130827704de0f7c806860d1342423477c9081126e20ec44391e507c241da2b4c6d32b6a17142e593e724760f7c201873325d6419a18ac6d3131a401c3878fa90f7e3cdc5b18287a11e3cdc8338b5916d21d0c6f841b196c62e445da82cb059e06c2120c2410e22400c9089313230a39341098315226e0fa4a7a8d6d1f861aac2b487bf247251e4308801b050e57e477b862f896e29842fc8bba8ad315a425b951109fa2eea2b4cb9116e62ed45e494dd27050c5612087111c9a400c908918516661b4c7d493e504de0c548bd8fe32a3e48049bf94eb24262ae450b8ac516b10c56b5893131f8635b44a58287096e2e349278bba850f2f148f59095047a39ea120c241050e0c0e8b4904a850f090418a93e726860c647e14241862a1aac3178303062a09042b485c5299e00542e6873b051a4f9c2e289a1050e25cc0ea83db2d411cee2e687bf05021cec5ba8b4f042a390c0a98f3e8e774f9c37e85cb0b9a3f7c72785b1089a1cec3d68b7916a62ec410a87f91add1cee3d685b10bf22d1c8e18915121a0f8408588e923b247a44e38b9926d2332498a45698dfa1a243df93e70b8a17342e58fc30d3e1aac4c28fdf0ad23be414385cd0b6207ac25b8a6116e22eec39d8a4f00ea45647298e7b1ce617e45f383e109e649f47388cc92281090631783150606090435585c5091a173437e87bf27ce172c7ef952084831bf43df93e70b9a172c12086ab1fbe549231fc12d1e7d18be18a86fd06061efc9f385c513da4d0c35589a1050e174477c862f0c7d1d264b5828c8c5f4f9c2e585cd0f7e3f7c0f584b714c22eec39d8a4f00ea394c73d8e73051a022c1f082610c5d1cee0768b4b0c3e26cc5cd463fa7ce1efc2e585cd1fbe1f845298075283918be1258e711076221c8f2431586061efc2e685b1131a401c38791850f0a1afc3688fc30c5e0c54b3d8d6d0c7e12dc5308075154e2d2c30f93468c7f01d43f08a52862b173418a85230b6212dc9ca8a6100ea2eec5b887ad149e0dd41408b4b243e187c10a863f1faa0b8c39d893c862b16c45e28b7317922ed4120939500ea294c1408315169918be73e82cf1c590c563d0861f042a18fc115873b1fa909065da8b730b62084c90f93b705022164529883100ea0902181c5c50b9a172c2d88cd5062a1bf43178303124518be9f3869d002a2172181c303062a1d2466a85c50b9a172c9f3869f0c5e533c00a829327ca268414380dd12e518be25b86890b6229845dd8b8d134653ec4b08bb30c5e2e9a181c3150dfa4f9c2e285cb13520c0c34e885d90ba100a181ccd50e920c545e493e70dfa172c2e687031fbe2e440f48b73178a26a42e289a12a42123418189f10e662e0218accd50b9a16c418a892396c62d945ac8961052611345ae4315931a1d2466a85c50b9a172c2d889230f661c3c36686d1130a29846b689f103d612dc5c683152c462a9c43b851d122226f4b5349f197222dcc5da81e92c4621d442b95df01aa4edc9ac8b81169a)) (q (ReplayFast.packedGroup 6 0x6c6059904308b21a84b2c950d0f860a0c2fd8143018608cc055944d155d02ce31f85f7016604fc16b80150c1606c49f386fd200e542c2f1898d056a0f8408586111f52474c83b91a10ae118fe2fb82d7169602ca2fbc60b027e0b5c9f380b30dfa401c14680152a16178c2fb460b85ae1a7405942d78caa02ca0d8c0b3027e195400a81b127ce1a7437e83e10c22544c16b41b18166195409f8015052606c49f386fd200e542c2f1828d0bef0f6c9c841b18c1654343dc81b087bf2bd457b8aef03d64a8a107cb9f1732548c9499296816718fc2d8813f016617341078af515ee1eb40f5853d11ce24443208aed0bf21fe457d420f87c202cc2e6863f027e0ad4107810b0fc217dc9d993c723a60f7c3698950841f0f8409f820f138602cc2e6801527ce30ac14945f7ab4a15c66aa907687bf447c2fc831f172d083e05985cb0b8a173400a863f0b6204fc4d18af515ee07ac1ed956d11ce244450686170c3a187c5778ae30ece1134074827f07be1b3491840b3816618fc2d8813f041e270c32f923f0ae217dc57c8af512fe2bc457b95230f52015c0f581370d822394473849f124e24443788a0d0cce187430d86190c3e23c44dd8837000e01441258e588bef18fc059820f0cbe2eec2d885a30bee478c91f858927722164085844d05024b2c00c8411271624861928ba290b30c945e38bcb1772295c0f7956d026e01d44728e931d62200c63f815a841f02cc31f85b1027e268c57c8af515e207ac32f93b915ee083c57583db2ada21a447394db122225a450686170c3a187c5778ae30ece485c8c540b38166171431f885907b6255a42cc13f0da2254400a85c50b9a16c44d18af515ee2bec0f583db2ada5a8447381d512220f7c3208a0d089a17e430e8b98816718fc2d880b30426168c32f85f707b634bc9059302816718fc2d889a32aa62be457a8ae70f5207aca6d944901651a8642c8a528c7f0f8431f43dfa7ce0a341498ceb0d420f7c4b94687a4d62e2231fcbe70dc2197c00a93e7027e0ad42e285cb0c7e0f6c34389c312ae1acc6148c2b131a401c14991d30202043c226904d276628844908d19130a0a9416a492189a617c44c2884b12411a1e09f86b30d0e02dc72789c723a641349d98b718c5e4e8a4e3c6b3200e26343df8785061e2dcc25b8b708d0f1b44aa9870f0f7e474a31fcbe70cbe04fc1ed863f138e2bd405b86d112a24e1c3598afb15e61c3c27987bf158a2baa31fc3db0b96171432f801527ce04fc4e189570d662634803863f18560a4c080810f089a35b48c09563199246b4369904d1a32261420682a50d0d34662b2837f08ee120495e8d1899930064654840f09ba53e2615c6b3200e26341ed85c512ae172c3df96b728f20e1c3c2801b0aca17c490f828108ba102423b84810ff2147a4e3c13f056a393c8f48c29138e109c6aa4c2982160a4cb5b80c297cf5434b2c8be707b634bc9054be7aa1a197cb2c93b9027e0ad461483db1a5e2f9c4e185a32d8648fc91e95410032162425887810f1230ac149839105aa07141a9940498571134783904298535434b2c813f056a042c1ed8d2f17ce31a4b614be7a92247a25ebc7150add268e72496348c7f268c31f4bbb8b1648fa5d9c5e51afd2e9ea5e95ab04fd2d2eb298610961318cc11b4ab98cbe176a530c419220928a622c80c2906347cc11fc23b106108de074827e846708dc708823f04663b5a428c48710a2122a4e1c26f13864f944b482591856095a50bcf2707d127c623e82da93b301d453649c384de4cba428c4a310a126f61eb89ab0dbd26a600c801b2cda010a0c0c019030232a24d1c7bf2d6e1e14b61921f0502507a381c10b1b511bf62c486fd0e061ab47ef497d839225ca4b0c5890b9d0f7e2f485ed07bd255e69794ce846f3bb470b82371d9924f66c2863e92470474159485d868a06023fcc9510f661ab4ba4469b85261a6c9f2474380ea079c945469b820209fa34ac8850dce348216bc48705ae122c28894f28c7f042c14941db8d36152434a413f827e076c1cf863f0e86197c8f94743827e0e7c31f8e7503b6116431b8af915ca2bd451e87f9211624142bc881f0f9e51643a147f98b620f6c011886915ce34bc578463f827e0e7c0ed84592cb218fc22587f910b207bc25d8075175e03444ab8b95175e03447268283042603ec97291da90b312ec52b47f983b6112c31f813f2cb254341cf8459178e294c5d5807501a239e437689c317223934141923d1b0211b488446919e2a3bc231fc65f03b704fc1cf81db0c7e4d8c8f98af68c7f076c09f839f0c7e39d484591f3120a2be45728af5103a455434893f10e8741fc1ea8d8e8d231e9c09b93cf059e28a231fc1db027e0e7ca8696591c9a48f4236863f03d612ec3a1869116cd1d0e91e846d1782084c5d18a2b09e2238456291d9172a0a0422691da8d232f040f5845f14ae0a4c03a8691179e59ec557812d1c591a4627993bd13b223840dd88cd250d18fe5e385b91cf2054c7bb41db827e0e7c0ed93630ff22bda0edc13f073e21643fc813f03b60a265b384bb16c5076e09f950d073e21649dc82890976076c34e863f17461a4491f923d0b12162c2368bc1091614742268aaf175e1034096957e8d23393c1f0810b23d2109c4e3463f8d3a12ec0f58bcf0c7e48f42368bc109e61c6c5d1925f0bf2) (q (ReplayFast.packedGroup 6 0xd2630882930f721304b9b82c706660ba4173845d06f20a341c6863301d20d226c9c51d0c2108de99a94390c66364c11b40e7802a1174223960d01cd04fe09f8e769b27006411442c7858e4cdc6c949c78f02392209fc9c7084a04fa7cec3db088d0b1e16282c3058e3e32549c7812c0d03160628a929c6b57ac83c4d11879612aa54bcfb11c6a4c447ce4a3594e228d427d8a6a952734447c240bf9ba202fa548ca93152e12d454850e388be276a1e4c01507aa0f2422e4d8b87aa362a853d4990abe528284bcf7d059e429a849c37b0555423e2378486a1170054a32899ea10f06048e7507f9efa054c73f5079989a13e463a50678e660d4213ec60504fa547214bc29705bd3d6e3ba92948f9b07d43e64c87990e3d6a826c3792496144429a4fe18f7a3f827c8cf5927d63e42650c55f29e63282560cac12649412eb0682fea04f3f7c1f4502185ce0ba41a4c34903a20772800d63f226d3fd675b822f20013fce1658e51847a08c472849e9a47a27a27f7d491214538a61188e289fc7088c90f92568793038c22340e7879200a2071c0e301cd3f7e5f895b107ad3f5e9f481da9fab3f5c1178e7e964312d459045618f0615823cbc84b0b0608449f487969f9f04745634f37aa120b6229ac7810a693cc692c93349993205c6644f27a092106c7704f158156272a783c2c905963e6a723ce63045e3f1a603ce4704623a5a566cc07159a0d846294ef7813e185274ece9d045e3fca778c59910c53aa649d87609d43409c15f90a6869307741a48f049cb706347984c878f165112013cea91cd23a2472d80271d411b5e36b8c869d9b1e047664647a26e4f9c25887810c8d3bb62dc864089cf05d42734e7da87e39f274dce9b045e3fba766c7890f223d6a749d257044539f61128fd30c9a14aa73dc3772e3139e605580f69ce71874a2f4e719d7a106c7c04e5fab8e430272cc86b06dd21b60c6886c9ca70cb40724e4f9ca63d8c7278e589ca73d8c1648e529c9f0af48138e4f1f8939667a08e4f1ef9394e15c8f3d1eb2393e118961e9c9b121c0d697369c931e243c887951eb5390e8ca82ae9c2f0c9c0724e11961244dc3b34df18b72438a6f6d5851a125cda5bfcbb117160d6c5bf4d978bd647325fac1a1033e2fd267dc2250a561cac9f3822504463f4c2958019003633ea591c5ed068e2c8c5634d8f97122b145cf4d6b94a634860558aaa9a331bac3778f3899d74f94328827e90b3482ca4e470d88b22162304c6090d561c32664c44103b93296572930715d50536210814c9857165c6cb4c29972e5af45e445f7868e17da5ffd1cb2b9203ea0dac6cf03692f9e77c91be9697176447849a7934e50b2585d3f3224e1f92544ca891c2d2c1652496bd14a524a60ea892895ff29241918a5695fb2be457a8a8315f651fc573495192a22bf4212842721252bf677784231dd528f690d94eb257928862d78f5c941b354465249f1a6ea4eecae4492192422bb24e3d07b047a39c2351c6a30d6a15ba428c487094a21424d1c2b3280a37b24c6c4f51589261646480be92a341f483c84291dc91bf68a686fc91e315fca2d82108ad315a457e430386062c1457f434f802a0dec7ae87891c3e19fc1a741818036060242cd29901850c5657b831515f51fe6525873b80ea2bb239bcba10e862e6237ec50b24111bc63ad86108d432ffc18f8b0a80af015c31ad203129d182e22a80c3255a18422fbc5ed0e6d16de29585c887bf047415742338a2e1d9210fc2b715c9082e10f93e4836b1e243668e1e827f04fc70b41b184a609fa09fc23d1dd902ce1eb87150c69015e09f80b30bb608cc059805723c620c40adcaf52d7a2baa02bc5f715f22bd40f581b115ee1eb42918233027e06d4a6d896915d2015cb29828115f62b8c6c0861f15e21b049ea932c80af06d43508af503622bdc1198a392d56239445f94db11c222943058d2f15e255bc02b86c1026e02cc47387f3100607ac4bf813f056a270c1ef85b708ba10c4378815b01ee03ec72c820b006e04540668ce310391bc6ab894a287bf2bd457b96ab11ce244447289270f5a25fc75683df0de22834320857f00e210c4333861b0c3226ea350c1b529b606c4119813f12d22bd457b8a392d56239445f88e1114a182c146845d0c7f18cc3b380e92d3106d60d88af7046602cc09f82b51cea422c2db81b501da0a04b1795571f9e54dc83f460b876a55bc4838af1078e2bba0dacaf503622bdc1198a392d56238445288e5124e39d403880b3211616dc2d98d6b03d61eb4291813f056a082c40e91551162182c1ea907f0786528c09b939700ae06d406892a70fb2199c265846a8c172bd40d88af7046628e4b5588e5117e02cc1f483b52ade11742fdc3c715e117de11980b3106108ce059813f0bb608cc0d8950d2cb20a4c82193e501664f9c8f1813f1c9a270c91e827708da043c08589f1089a48f406e83e9226e128c8bd82f1257a558ca718558846702cc09f85db027e543405996591c9a050c140923d036227c4119457187aa34ba119c73b07d106c609f80b30bb606c4059883104660b5e57a8af913de2baa119c7c30bf60a0c0d88459016620c457a8a39147a2be45718a83019e116451c952315da239c05592d8836302cc09f85db01665434b2c813f1c9a48f44f89659027e06c48f184590d420ad403a94911ce1) (ReplayFast.packedGroup 6 0x1ac63588b20907f049c8149103291e17e458c46938dce1a4a366c1dd023a256a26ccfb9057a415a1dbc6392ac10dfe0f481e714c9049e59c8b250bf22cf2071c1d5024e038a157c2af1505037e1bf80df12de0cda1bfc44b01be0a2c00a83790f86121c26c837f1a9e114432f8651071a0a0c81190c70e4e0edc89a8e930b26321a1dbc3b72b1211da26cc48b0f860de422580df018631a4a3486510506408c5fa8b07028a52dc199437f890e122c3e1837908aa037c328838d05060dfc28f8c8b13e60edca5b913506650dfe14580df05060e34328865f090e122c3e18379089611541bf846d0a2611d426c84d707ae1b3450c883f11be1b6c1f4852f144e03ac6ce46db93520f4a366c6cd0db520fe245848709ae11b481189bd07d201bc726888b18f51b6e36d82ef012a164c70f46cda33e0ba44964681a4f22bd22fecaf315ea13cc57d41b186fa5364207840d05da06c20ffc1e71cf504f65bd8b8b21662e3a06fc65f0cc207fc70b83e906520df409e848b0a3a121c4e7844b08aa18dc14580150ca220fc34083cb0dba164c06f8f5d0ba20ad480085fc8d030fa42458513090e285c5838ca12be507fe330813d139e112c19a94b710aa237c07286cd07d257cc583413d851607fc3408e1707d219443da80150ebe1e24393813d2ace037a428d61109762e1209eca1702791a060ff89cf24d20cd20ffc9cf08961154849837d1c2e0fa40ff848b090e4c84428938d00861a041e986611355424e4e7845503fe112c2459321066a21549ee80e507d2010c6984c11aa1a4e2a4e7c3270516273c6a78487280a0b624e7c65f064e1f0c1bc8651071a3044513918d139e408c50f4b49a39603ec62b8b48939f30445138c83064e0a0c1c686510f860de44e74a0d89c2103a4e7c44b08aa122c24382d92642273c563852f08da53ac0758a0c98230c9c141838d0ca21f0c1bc844b07d2304424584872046144c50f82d918d22fd425294f298230fa419386510f860cb41bc8455204630422fec5fd15d62bd457c942b298d412e72589cb08523ad270fd0990a3e4c3470f45fdac6e3ad4a488e9b1e8624bc8d485fc9f4b3eec2138ec49cd339ac2118e6884cb3a641328e909d43108c20c8fa49a133a647488c238842386a238c02108e242a236acd2f0da904f61be83d70d0204f48254abd957a3a8254cc4f117850ee61dc84fd15311e363c6841294a3424c684494d948e29045268a5114a65d1c525448996ba2d6c5a18b612b2a2d5a145cc23051617341498c2305160de42e693e0851712248858c23241a0a2c3a786ff0e0a163400a837917e23b3c961894d0519442e6118489002a4f9ca989036953b11543084489984653443d993650ec2308ca68866f0da20a2c28884891906524a244d4d10a3a196c61191050f66420c19792b308ba19bc3678ab70516122454e51058cb6308c19682929fb32d645b18b5b15aa2da208dcb9f1732292c08d8ba298f72d9c5b48a4316ba2d8c3cf8dba98af033c06b8a4c984b02340754215842a4c2a611d20d29a2308c3ad889f0cb60a341bc8c250666163422e94bd271e0bb45844c25a9a21ae4611c65b01cd3046428848b2216121a602caed15c62ba4577959515e52c6e7ec82e9233d2b862cc88ea95bb148c293852918ad2b0656e8ac118a5262677b96a0802f005c4c48a7895bf1c7438d8c048b5b170c2d683e895b3308c27b8c1095330ee42788c248cb319648828a988f371e6c9ce8ac915be13dc56d4a819e5608f47104a7da9562c6a261c4c314f62a0453644c394fa130a540c4f715012b0656e8ae109fe31ea358c4ff158212d43588ad8a217147c26b89bca20b13fc59e4a7d89fa13c453e4f459c5e08f47c44e339e8a08bc71947bd8f7a1c4a1c3c9890e2617141c350919dee12b2844d0891dd2109483b4e719ce23df2845c37d212138d6a0f908a8f371e6c71a4a3da2c228f24adc09927ad18c6318895a9a231b6468850b78f7a31ca0d8c0e1036109ee0e7827a9bb313bc5f144638736118a4ddc2011bb1022616080888e5f0e5c4dd42a78e5e0a9a848c7b5216d204e0f0881293f7024c4fd507986ea4d5a30dc6190c36206a834d1f72b862d2277bc1cd03aa3bda827cb230326064475d42af86d22bea156c35d15d104861578121055937a60d3816f02ea11da591cf6920d2063c771469d89f22aaa254c0ab15d9039e30880e708874acc149423789520772073c0e71bd208dc14983270c221ee4a5e858f25ea0b6434e944b09820054146838d04e609c45918fcf0886093c82794249e2b117473bc7670519287e8859090846f117407382d91bd20a4c193837928961304146838d1c2203a408e8a1f046d392659183d69bd30b6c0734a9d81862b945218b5b1e2a2a72221c3e908ba110c1e389bc89135cdc243848b1c9a5834288966708ed0d269168ae481cf184414992b3051a039c1998057144e0f7422e83e326be1d9a073c0e706922d9c244888b2cce1172244c3010be62b945b1936116c9039e146834916ce184414987b9289617cc00a9223038e07242448e4901ce163cad58de9174d392691181c705f614d42778e488913222c02b86dd00c9039e308829324460a34073826f04e6554c826940081cf07240e284c10c22486c8db82b10912004c01085112872117431980e69c932b945b1956b16c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c3d6806f25d92a9609c87b314122a0c3c28a9f061e04d435587bd155650dc2778aa511ca200c9139398954b28243de8aab03d614da09dc1eb11d2230409d845f090a13bc29b4a098f7a2aac09c8965097612dc5578aa70f66258c3688945a7ce0f5a48bc31f07151ef63de8457145d1f9e0f484b90d820c8ca3e47bd88aa03b414684570fce4a043de47e78fce2a0c1418aad122e0a04517491783fa079c03a80d101f61fbc3fa88a5122a4a9c55183ed155232f455888118f4217e49d347bd88aa2ab230bc61d14110dc689c8a9a82b30ed469741398f7a2ab40ac813908922a9430b8457154628bc0f380d106e22ac49598aa10646584c321d60f10f21fd445694f101f10dc609c8449154a2a8c0ac87bd155a1e9c30b85f90c86245448b837110f62aa4b0988108f7b115409c415992ca2abc3118aad02b22ab4557813908ae28bc2248aa503ce561434487910f7a0c0430b968715462ac42fc87472c1e2aa4408d6091541056609c81590fcf11245524159950604e422b8a2f00ea079c2d8861701a2472c3f787f5114a245421c864107ce0f840618aa30832308a09ccaab02b225145568aaf03d61f9c517813910222a9a4a2c159155e2594311415995561f9c517815912891f9e0f584590fce2ab45578a830976259c2268aa492cf1eb494d9296827312dc09c494583ce2a943198a9b0c4e2ab43d3952325f62a0a0acc1ef128a05648e549458fe6239ca9147e788b22ab43d681eb0c2e1e444a28aa7096e55b447389110c8a16c4b4387e6928b1164556881195461eb430b879113662ac4b4389df0b622aa4322929314551f9e558816b93662a8a09cc1eb0f5a185c4b396ab2c3a238447388ed23b222943f989110c8a15cc69a8139153618cc5528dbb26ce241c9dd80730842020c41587e7016904e62b981eb0a460ddc067894523fe4dd407d804f0b32176401680810b7e23ec41487c902d64db409c88109a6b239c3f9807525f6472c54d86331549056603a8a82815334d48da40a580de015a044ca2f09fa1e8c0f7853b11ce24442fc88e510ae200c4b389b30c821ddc3ba86190b624bf4344857515063bb45578c8f153e450c03a830f026a02a405281592af20b8c1708089123250a259fc7a90f462f3a59dc5e328e52ce622c82a316721eb459f4b3996721e9c59d434b831259c204ac095069602642f493188bbf177c706505788ae5432829c24111a13046608820ea09b0cac072503996864a84572420f88b22e8c5d0820f15d902ce77c80b2a05352c458983171601263e4c78de0849b17641264f139e261d047795011807248aa5b7d23d25fe12aa5a2cb6f27a22d12796d61f20ed397e8918e5f2b3243aa72fc42508463cb24dcc50b08da26e42a187892af930fe1eb82e9187d2bf61f0828a90a3414c16c405b80b603aa1e8c3d1096109ae068826a8e6b02dc0ad46cd85da08920f8c7a903e11ac60f080ab03290a966548e3e81bb037408581ab0a3a037408586b127620c9c9f293db02ea27cc22c87c7002a0b64b1f82a505d21b3413f956712d51b3613985f68d630374085833505020e3c0f98459089a397c50f42a395ce2be40f88af4824f0ecc02340dd8d9a0c9c9f281270d9a03743b28b0f05b258fc15182e704fe043c0ee85110d611b360938b0f066a07e43dc8d4f0202164e7e782d8848311642dc8b75042a2d3a093c45708b20b6414a812703f20c9c140844d02020e3c08e8e5f1cfa0acc120879b0a3e392c57e4241a9d61cd40bf88ef0d9a4b5c120412785b2115c00a830108b20cd43e3963f054a0a8417382e927ca040408781dd024e164c4b59010824f113422c8571024e58dc428922ca0231a6c1eb85ed04b93ebe11e84469df71ea4808425b8bda096a3cbd49121da1e5c81c492b9df624ac7d74efb9f0a3bec0c790baa0231eb45e55001a44a24b428f4fef883a435a7efd15f1e8101a603481469ebf0b947214531a22e14c47954ef58f5e4c5a590c2e716420772754d245172909066ff82411dea096a73dc6d10cdd3976ad48b929c77031449f4c1d89fe1a7230ac459183911de24584872302144c6e1861508ed0aa601782a89c3f121c1f489cf0dbd17de33f85f707ad3856a038b9699fb33f49c54d57831a3c42684cb8929562e7a67ec44702a63b0236fcd5707a519f670a806b1cd5036677c80d88b53128c2d4867d0dbd0b463c182d099ef1304a258e5c994315fc95c967698cf067411e8c66990f02749df83d28a6333dc88344478a623422209c44703a3026c20981d0813302640e885ed19f931ee0418404981716148f342ad95ca0ab45414b8f847a38ea271c09b0821104e2718412970b2c3c34d4b7b84ee3d7a590c099068a533478244b3938e12ca1efc11d07bd2c667b18fee960f0ae41658e6c9583484c92d4a9188464042546c79b21590f7e1ef95c714a129f61168fea93b730bc60589db186929962b0904c89bb137495e49cf89463f7a3cbc2bf0f2d26f64b18de089a726a416584d2935343dc887496f8e0e4e6a4adc10103b9138609184e08c1b1e243bf860c89c3026c2708a8c90bb4f9c0ee48558b061f7a349c5750d2520fe88b8eaf2aae43fa34ecbbd0d3a2e7a358c09910b90d66308944b1d51049e1ac883f1522049c56086b1164a140c59e412794fa2c5c59c8b2d024e4b4241fc83f217d) (ReplayFast.packedGroup 6 0x541453041499aba2f9a0a0c6550b0e177c50740f180ae0504770808720ba03c415b905f07ca41044c88d548283021c82e81cb04de401413080a51cda0f8482080f120be34ec0359695107503c6043905d251a04342d18655141e0a4c4a08140815b021c82e806b1389021e04380f11cda08f416a821e810f02b40788e6d039609bc8028261120a20748a99155126e021c822849b2aae528c0f3933c810f03c473681cb04de40141308905103a454c49b9049015a3b846af8d5b093a417c2ec824b000e021c042824503ce3d9c0a49322893b024ca1d40ad81e239b411e80310af2072c137900504ee09846ae8d5f1ab628bc8e0881d104a207c8a987eb0f9e273c125905f0a9616fc2de86e10c6e03bc3089045226e0bb4598903120b2064c05680ed01cd03c60e5826f200a098424e924d01e23b8224ed05f106e0adc82f883705aa40942d890550e221df2078c0370af234ec035883b110e466c1f1904081df241440e9155047a00c42bc83970b2e0144aab931129464fc407880ef0f4e187436084b9026e127448a88f7274e1754035881b0e32328224ec8c10386529424e449b8af208f424d890483970b645508ee1006e072c82e8579154639b49ec93e5191e0e7c8128aa5106e4014818973720be339c03587e910412a965518e6d00be3d9c5508ee1145e072c82e8579295e40c4b9b8a27031a03b49e94aa383964174a9b9045120a555c40f80ed0f9e072c82e823d0af254dc8228dad05192a86b9b924d1cda072c82e823d05b22b923bec6ef16cd072e0e58ee10cbe1df254fd73729212a0e19593e494cb05049f241cba596019c0e58e6d0b4608946ae89c500d6417c32a8a0f27c235124e2c9c514ca417c4e7883b110e550c53049c5938a299482f80ed145e5cdc02949cf84c209bc4e74a2f81060204517904894cb357432a8a6504724f848124a65ac3e29861f09040945f32c480249cf9a7640124e4d17320a9265622c93e0932310648c68093209120de08683e305151fa604088370fd2463c9fc80b506c234524c7cca92d8521a62fe8c048ff710f41f447dd94c244523ccd523097656ca3cbc7812e911b6e00a898e8c371d5c3a8879d17ad158e783909682df073c0b785628b931cac3b145a9ad923a847ca841d1f1d07fe5258b9916da2d1c29481fe84d714a430e826a83ff04d40ff44639b9a1d721fec015132a44c21fdc7910f3215849c7962887f300dca0d91c087df477c95e81a482cb1454532402f897607ac3d485330dc2264424686c1026e16a45b285c92a464ac424f83ef278621a49e788e10b2e15d433380510b7200bc08a88a5119a186c3ee87fb123201dc8ba96390a020fe4a51872f112a224400688b702ca11ac1fe92be87f3117c291861d26ce4f541f58b5725b62d841fd83f908c5186e08a802f0b2e4554458861b1036528c23583f92a3210e22e4c6e1073d16a6370839f08b2290c25d87a9278601d4572455b9cd639843a08e6c8aaf17049b244ed871a390a0bcc58f02f20a2c27642bf9fca0afc7e244ed8cb605e42c685870e22039a1a4c61d0c3e2f520bcc10d00ae196c30884570b92163c1a4810d0b0e015c32d86110216011c0808281089a57b41f48327065a07e41bc858d0ab61b6c3a9940319ee0cf42d483cd03ba155c27681788aaf196c30885870b1a0d2408680570aa60a0422695ed02021b6c3a987b906f2163c2ab8e1e8db71ee419381f906f228742c945c9821a163c2c3844d0b1a4f9c0858349145e196c2ad8553091657bc39c8301056a17cc27794030b920ca4a898ab70db6185630a8b9101122eac4e48bc48c2b2b1460c958b0c291b6e916815a8b930cd417486dd20ae1e5a1a4c10d0b0e1634541865b0c221d643c78a9b06f21d4c2c785570aa6043c14086db0666273c1a491cf0b92006ca2a49cf9a5e273c8b843498b0e1634541865b0c221d643c78a9b0db60ccc14083790ea6163c22b90270dba0ba4b9b888b06911b6e517878f0b0e1634541865b0c221d6454d8101021e0a041bc858f0aae15542a995851296259436895c1089a0fa436d848695370cdc841832e86c70d8c0444a2f945e2a0e2c7858d09151e3e08680568f0f1e1c3c78760945f196c6c942f585ea3f3a504c96d143d280628184ff179125968108e429257155c2a98de4922f06ac42dc92b0111037e22c80de8f7b194c81d43718f0a42c20b5c3ed254d02261b88aad0f7a2aac09c8ab10f4607ac54180891542245c43c88e914022a8a044c371155a1ef45558139156205ac0448aa28a7b0ed4255416b85022a6c1b88aad02722ac43de8aab03d6187c0b5437188b228bc541807506e21ef4555813915621e8c0f58aa309fa2b5429d8aa111ce0a0c22587f316910dc642d8aaf06e22a9c18086fa86e31ef422c8a2f155604e455887a303d612dc29e88e70fe62a0c03a924715420a0c1b8485b88b228bc54187bd155604e455887a3097607ac29e88e70fe601d4192935b2b251be647381bd254904ee7d4898b191d04e609c8aaf15060c943de8aab0f5228240f5853d11ca249c09d8aad0b721be43bb962682771ef45558139155e1ea450481eb0a7a239c3f98a83064a1164517807526b64bb209cca0915061ef4555813912ca1ecc35589630f0a4f9c54f83d7026a0c3c35f86d1154e04ec42d82e304262a942e68461155a)) (q (ReplayFast.packedGroup 6 0xf9c71e87df2e6e3522460c5a3044a2a0c2e747cd8b46089417288c10f161f3453285ce8f9b162c7cd85f31a560f9c71e80310f9923062f98d2b07ce38f401885a3044a0b9468f88370b163e6c3e6c7cd1112209c7c694431a9121462f983e71c7a347c130826f04ee20cc7a985d9006234ac1249153103a084415a883712565cda41bc5a30402173c3998460906709dc68f87e305b25cdc5ab47e385ca534c97c801b158e1c2432e923e8fbf34ac3c38fbd0062209444383e10f9b0eb47cd47878602083611e8051006208343ef93110936079c40e87a725ce5b423beca830449089eb808f532a6e098403c8e3d044e3ef404089050cb620748a9824b0ba21d260bc860e844f347c1f38655128247bc113871988c2015a03cc07907c63e6a03cc07911fe221c9f6407987ce3ef41d2810d00f23efc1458f7b04763ed437792150e9101e61f38fbd0e3208ec03c8f7a8e330434b0f8acf08321c6203cc10d07ce3ef46418f8d00f2003c0208ec9159e109c1f282311aaa01dc7a582b5214d01e608683e71f7a1df403c961f00be08c47a5477d884e106476496f11f551d261ee8fa28e333b247d5869d80825bc230ac26f04c234ec7a9404f9e9615e40278fb48bbf196c308810b291203c41458748809f08bc0278593a2f23e6a027c031045e083440f87cf103a455402783e11f7a25742cc84b9078615861ea8fa280cf4f9ca0f806300ce370a240c0890d3a30748e84475835602221ebcceb05250dee0f6838310f21fd407c80d106b20dec61884f718b50dee50984f3185d0d6661a8c5f09e2318a198c23b233908de11b83d683bb0cc402b409f813e11d40ee409f81b6005422c878f013e0e3c50e832706b2163c7ee409f8f1e036c0bd837b0ac2116419a8db705421a6c2f294bd242e09742c7809f253e3cda0eec0db0f0e116426081dd038a073c7828e43256e1214a798571091511d606d85e3089a138c99a8f31147a11d48bb41dd81b605ec1bd810b09160ecc22c810d02f2183c2f194bd002a0d643dc8787021e04040ee892908e30cd402b409f81b61e1c0bd8535002a042c22c844d13be05e499a94bd09020ecc77b8471130212c404f912a8903043424083e9094a043c4ad437ba6ca2352176d3e100ad036e06d817b8f1e05de9f3899481b71e3c06d93e70ea61d64295851d0a22145c27785f3021a1164076830102ee1b84b5995851f522adca3c9137044a0f24a0982810ece57bc30a8e3b152e02240ad818d150105de9f387530eb214ac22c817717e2500c3078337125607e41409319210d05de17682d505020cd206dc10d08b2177c06d8bb30bca40ec1f440db8bbe00540868593243607340bb817b01b600a41d983e90b260dec22c84c1002a260c22c87192075164e22c84c1002a164c81d898327ce1c669dc869b27c21f822c9c101021e11343ac85110ea613bc22c93e70b261c44ac28fa904fe1a6c7e7832d2e6e12222c9c10d00ae11642c9869b161e0cda2c9d3e70202043c22687590a2e116414095751662164c67b832708a61b36b9b802e8b273684b9185928bbf1e3c1ea86cd161e1d6438c87531356144422c84c127c21df414085de8efb11640bc94bd17091c6622c837925ea1a6a366d48108b24f843a987590a22116426089ab15360a041ea85df821a11642268e1e8a8f355c7cc449d99022b92030c6d100c25c5a229c67f12c90f9615c8d548793178c6bf42f583ba0d4c17a83d6805f2d9c5b1802f16bd0ba62ed8b0280271e443c48781001e004c1b842d58f121e0429586cc80db27cc3e681af00d90ade3c082e914a1093e28e87b903ea1ae44b6931f10a1087e908900328f1072e6348bf50185050676684aa820f0084008824f197103be0c68088815b0c0402b40879c2e48a203bc0871f9601dc11782311cda0f9c82e4077815a410401f807720be15fc9988106815b02b41ea9044815b3d9c0438fcb020e2074414821d07c241741f18e6d2622126c0a887a70d86054c4928d2480ef041c41287e3010e3f2c05683e31cda00c402780ef01da01da077c3e31cda03c47708d5f1ab60f541f0904520ba03bc24d40f18cb65224308804508a651a4b2892ad079102b632d8087015a3b8408594890c2203c4956845d05162c244ea40ada08202b407681ca815b050482e83e71cda041c41287e3015a0f6c82241cb810e3f2c82081cb200a050482e83e71cda013c2a382611c110506083881f0f9e209444380871f9625240a041cb8142041c4128887103a20a40438fcb1c0241740e59025106e39b46bc912f1e4e098447741cb8602072c16a8ae483970c0415b4107820e41741f0835720810526513918c828339b441b89c92049041e1ab890528a24102078d6b901864dec30840ad80a25a0a043c08720ba02b41f38e6c815b021c82e80ad01e22eec54f904081e3021c32f905c815b021c82e865f1aba08040e58277010e41742d180f10282417c137900504c202b42f39049126e20ec443821e815b072c13a808720ba03c43028d5d040209dc2d1814120be02b477081070e121c04137900504c205242c5904103a2412449b88332a09041e6ae8107296a07720a4c0f1010e41746ae81cb04ee118438487010402168c0a0905f04de40142ec82611336052441d89370496412403d8c4e829302b4770808720ba221c0a49049043f) (q (ReplayFast.packedGroup 6 0x40409c838f089a0a040fc845906f20f7c7498e4f16b502ce1c7815902721134080828103f211641bc821506660f7c38397370db62fb45f28bd117b21eb4a65972480db042c09c878f071e113422b810d050211641bc81b307b6011c10a921f00da02ca10ac13907b604041c7844d08ae0a040fc845906f20cac69793b9005e16742299057190102ce00a83330e021c1c2e585c50db608540598cfc842b266c48994188367042c09c844d021a0a040fc83e92a6e3ad4b1b89cb084e10a452e8f4301120b2493081a302ea12220acc10d00ae115c57a845705022d342268457175606cc310830108ae0a0422c8bc50d020cac5e388d50f4e16e44878915124e22b4b5a92df02b22ed20d9c3010272115c1408d6f2a7221048ec8857121a06cc94b8b63173e2f1c1f6832b177a28645b98297170106ce22c8bc48273113422b828108b224a410781b32ca60c9c10a8bc715f22f2c5a88baf16ee07ac3d6813901ae4aa484d42158366594c1938457089a24a4107810b0502116418884ef042a090457a86bf83560d2627f808884831e9c2dc8241027313fc1278138842b2bdc5a78bc5042a2dd2188c2810366594c193845708b20c4457b8bc50f522572188c2810366594c193892908ae2ce43d3895d0b7209065a68b7323860c4448641b38216115c22689290d7e278c1408459048206cc5e38bcb03d60d220d9c2410216115c22689290d7e278c086828103660c9c02b41b388b231e442c895b0366214c4b2c1eb15e9214e22c895d178a2d349958b728623476442983108483116422b844d1252083c086828127120c549d18c79064a548c25d88e5124e015c193824112ba1e64ab4873f16f12576a9188e71222239449384bb064a116412088d12ad21ddc46a8b748d7f11643088457089a24a4107810b021a0a041bc80891402015c180838f064e077c4ad9389062a4e8c4ae84bb04820f84468938b1cbe1afc2fa80b292b7256c1a48b4d17562f245b98bc715ea035c3cf932a92b711645e5936312b62bda1a4d29520d212ec1a448ff88b20c5447f495b88b2256c5e28bab16e6187494e495b88b2256a4aec45927124e8ca91824111c2009446888a507d61b0c5a2495ba0a641a43618b74928304340564929865a1f82492d689178523fe22c8af515c64bbc57b48d58f4e27fa460c45901b6184243ec56f12762fc43b148519216461a3dbc2e51929067e76283e31e56054c712402590a2106421080251e1e23542bf8ec51e56067c23f8f38833f24bc3ca84791e4900960cf8851083200947cb80410f6d067e9f388d510fa23040cf81a10a5e5392460c105241d21f64288419004a3e5c4288419004a1ede87481531d2d0eee08280c2804b235401283bb08fe013c23f83e302a63ada1ddc3e311aa11e41dd802507ea054c75543f58afe21f21ddc3d507760f8c71c43bb91aa00947d088510062014423c8fad0cce123c460881d24ee3e22012cfb111aa11fc88c802508f24442012c8510f6e0fd43338115059e00ec1cc892f004a207445887c908d20eec1ea90fc91ab214420e911310a210747db841921de054c1f18eb29183455445883bf07da119243ec795125d214642890db1f4e42d4164949090a33e9c88383e302a63a8a3dbd16d1176209c49747959046242c41282cf0cce535c62540db8eb6036a152c57d2c2907663ca82a481b3076406c46158f6e185215bc791056d03c608580f08db3018cb9743d18db20f421bfc1eb06fd026e04d8a0c906f1164176462f856a37b2299c5330c5d20ce1b48a328fc70ad472646478402191a3efc5ab13d11f3600a90668f4b005443e4125802a04923c3c72b0a3a23523bec50b2d391be63ad8f868c2b1ca4b00459383763c822c5c03711e1158637c9384895301d49ad9384867702242548a3885db05e4a5e425fa09e2c8c775818d1ee908e69f393e0844f1abc2e58710817b0cb41484079805602f4892407780ee1ebc3d28c5080ef304c3d08c16809f013c7df82271f3608e47648acf00f23ef41f380771c7901e60278fbf044e3e6c11c8ec9159e109c6aa823d047608c471e8f7b1e9601e49ec82e52e6d01e61138f9b00f2013c7df857d04723b24213919b10fe454c30a423984720f9c71e807704bd08e67de82391c7a097c118924d1e95097e11385928473089c6008f9a80f3089c01f8f9a80ef08bc11c8f4b00ee3dea027c079021a097c68f82ed00f2042c764810d1c7a013c7de407980f202b4113828b1ef5089e1f0822707c638f2113cfbd06763b242b08fbf009f162c2bc804f044e08347d145619f7a162c2b08f7a8b17055c7da45618ac215cc3c3433b9f7a011412f810b2de236a47d58f53120a20748a996eb126d097e32d8fbf0b163e6c2be825f00f238f431b8357103e197c3e78fbd28b2013c7d1833b2a6d162e32f8fbd00f238f431b849b0ac1097e12f8079047a38f219dc637050601e471e833b1f7a08f424d8fa3226e58fc572973705ca0b1a19dc0771ef60b6c66a425f8cbe3ef203bc0770cbe1df203bc5a3044a01dc7df8655150647ba03bc5a3044a0b9403b92cb00323e3432f858b11821f3419d855504be3d4a3bec58b0672347c13782771ea61f8c03b833b1f19162e68f858b1f7e161c3be8277106e20ca3bed1ef0b461df22c5c5a30be62144a9b82251f460b94460858b1f36) (ReplayFast.packedGroup 6 0x17da530d3e71dcd29469f38b7a92df4f9c4b74a3da7ce392213ed3e704f918be9f3862e94674f9c7e74a2fa7ce3322512d3e71e3528769f38bf494374f9c6e14a19a7ce35a22dbd3e70b6d284e9f38f0483034f9c0c0411da7ce04722f3d3e70bcd18369f3860c941f4f9ca33494ba7ce252a506d3e72845282e9f38ef894034f9ca6c49ffa7ce51e24f9d3e72a1d01569f3805493d34f9c81b49d9a7ce36724ead3e72181274e9f39022939f4f9c815419ba7ce066a4e4d3e71ec127169f38ece937f4f9c7e949bba7ce32a2309d3e70c25010e9f38042936f4f9c51249aba7ce26aa4cfd3e717e126569f38ac6928f4f9c4a348c9a7ce23223ced3e70f391c569f387148cff4f9c33f4991a7ce4482297d3e70a5d14b69f3852c88c34f9c2304985850654da4c1d36f08da598a4c0c3e300ad25761628f9692b708849f2417782ee3e22494c1e9264d190e0f6861d01a2190c4e947d78112497470a4719a7ce1c623e9c5791de11be635187648db346ac22e468d8da24dba26cc99327f512fe3ad940a88630ae48d2429b93b22c92084c1771f12042425f4177853638bc01885b11e8a381440f87cf103a455414d8e2f0b623d140bb8f8b0afe04247be83d51f0a10c47bf4481808a5bc214dc10907c63df2084c6f91c5e24a402f8481021209bc51394ae82131f5c7c487d31efe042414d961f04763da40bb8f8b0afa00fc8cd887f22a6355415a855f0aa6165c37c8e2f12520e547a885d923261ce49a5868d009e1af49268f510df238bc494805f02ee3e2c75e8d3b04c2136214dc6f91c5e24a40bb8f8b084e493475e4109a7ce1f5c7c487d31efe165c37c8e2f125200fc02f848102ee3e2c00a92cd0db209841378f5112763e0414d8423084e3e1c75e80410126267c71a810913750a6e0bb8f8b0bb200fc3eb8f890df238bc494805f0afa0e548cd961f1aaa21fc11d915326963da412494a105363d5a49dc57d0832513c49b49299e821f5c7c4823122f11f5e37c83e71c5d1f4e37c83dd1c5d1be637c806f1e8a45e237cd3e700de120432f80a5051a0a4c1c6838f22f247ec2d186d904ee472454f94910cfe0ad47af46df8d2e2c2a240c48101da05dc7c5810d021638bc75e84271efa0f547bf86df2aae3e2236fc1771f1612040858ebd084e12fe1f08f7c890305dc7c5810b1d7a0434717806109023df42be845901da2b3c9a691fb0102257c7a8448181da043471783e107aa3e24aab8f7e82ef120471783e30bbe05dc73883ab82f206ca0bbc3ab1f1205dc7b4823b15d905de2408e2f07c605da240c4810bbe3af2240c0a107563e2411e86df0b1e196c0d9861117663e047a887d7103a208c40f915322ae242c3e7893704c21be4277841f035650f4a0680ed097e0a3c95984808df31ce437c804f1f0a1b9c8a546df87563e247be823d0dbe3e1c212961e8dbf196c1d58f891efa08f4378804f0c221ce450d8f8488634fc425c882a87570f9c1f0805702ef0eac145810d02ee0fa21d5c92927ce0a2c22c810d1efa0eac9f08f88875738bc22c80ed07562cec3e982812a6e3f7a1d5d3e708b21304308944b0aee38bc1d5887f22ae20dc7a88f81281a50cc25f843100c21f4c3ad94ed298a128c36f47d388b2184439c85771c5e0eac44488270b6203b40278f451aa6286c3e98b13164e013477a4929851624a40858e7092531164487c5e30e9123fe9f280610519235618e953289f313e44df4853a7ce01144c248419a5e54dc867483f83ea0cba3ebc57923811f263a887570a5516763eb8f3e8a671ebc93644d99506088a120c2411f163b1c0c98fb888ef03941c68c5887bf10f48e6437d896a59c21bcc42123450c4606f845c855b13542e341a18342024c26a940f1072159423b40dd81ba0de41be8334852f39a4731404b809602143e44241848206440c68f3284833c040c790c4842b08540c8818f1dfd085672d90c283f3063479987411e69078e0fa81a283af078ca3d41b38bc652ea0acc5c7125a485a0a6c39703ad0526081814882730bac7e9406d8d5626f2030c28103f211641bc810d0216040422b844d0272056403085f3136e1844aba87b90f1e114c03681b320d22d940a6973701121bc40d541b383d60562036c45927c2512c30881790c1e24ec5f88da100d9053641b84590c2249245d08b8316ca13fc1ae9737025a1be2036c0b720ae3f0c7678c6680c301840808139021a01b402b838f07aa0f842268457050207e422c837916b6083c19583df19025cdc5058d6c80c3042c0808139021a01b402b838f07aa0f840ac844d08ae0a040fc845901da0de40d9821506560f7c0a6806108b23f0cb9b86ab08fe06ac04484ff0a6613620a6cc81150220fc5aa8b43029a2d7210ac05707c2115c1998571005e415c64082e5245906ce09c810d00da015c1c783d507c2056422b81b30976015c05b8af91b4256f438541b3821604e457280c508fe245a036c1590272113422b810b050211643c7838f00da06cc0f5821515c623fc5778af72ada23848ec88a5262a4f44878824307d62bcc4d494eb238e0ab210ac159027201b4a238ae508b207e4140844d02b21e3c0808139071e01b40d9837906560f7c22c81eb2e6e2b8c57b86ab0c3e26cc57d41b380da2bb2059c3cb07d101b622b844d00da1e3c059832b041d02ce3c7806d0166)))) (q (q (ReplayFast.packedGroup 6 0x60c3b7891e918700cc1f080010756380c68b8def1bf206846e981532dea32ca375c03307c21bac4618d1702a637ba461c3ab1186343c6ee96e51176236641396ee91870eaca6188c311625b944e38d0a8dd700cc37583e3194d1bae01983ab2dca22c448c83e30756199c01983e1196632ac64482cf28111a561ea80338066122a0d0c41d11b100ce55480331b3633fc0d0810509ab054c64d41a18342030c55443ff8126024458541a1875600040198da71ae61d0428c85250a462ef428a8bc880672aa41d581a107fe32ac0198d0f15565ba464e8ddd10fe13548aa91df155a10f46da43ff83422aa41ff8ab7194632241d5803d0d2a32cc2938523193a5ba44428ca7118e1354a0784bd23be1bac649844b0bcd2ade1d580332cf2054c43f96e922aa2ab46818d0728ea342a1ffc00107fe00cc0a988971a350ffe00083ff196d2aae0008df31a1e372c01e8896834300040d08df31552041400a80410756343c01e96e9112e37745558dca83432adc0008d1b03420ffc68341a19552041400a80411c6a06842434ab787562aa408280150082000401e96e90d2a0f9c7018de3112e374c555c1a11c692aa601683ab199631fc65f48979556225caad4aa78a4a149c29197051871194e29485272ab9116e04185290a4a107cb698aa6805b116c00083ab005a37cc6d383d507c20f8c6e08e03196e50442ba86e722aa23ec11e882a805b116c1d585290a4e194c554802d07c20f8c6de8cb300a20efc44888b707c25b946f184790d2610a46fc402d955214a42938d8d1b460f9c64d8051077e2254413802d24ee35ca554c3d507b6368a329caa907aa0eac22d86530dce14a429285270a4612f446191571162526cb728d911b2a10f434984291b3e13545d44aa98756116c32986e70a4e148c5548d8d097a230c45896e51b6211e434984291b712aa6329890f8dce149c2918ab68ca7366c1ea83e31b6a2b1c655445b80020eac01c845b0ca61a546f98db50f2a2aa2329c45b0ca600e400083ab1a7221fc8aa8693084e380c6e083e7155a32da349c5270a4616042248aaf08da30e22c0c5290a4a149cb7e8c2c88b7194c1d5858108b600e400085290a4a0f6c69c890f110a380c6e988db084e5b8421e86931bf1243e1d5858108b600e400085290a4a34e434a88851be6372c46d84272dc210f46f5869389aa30ba329c3ab00725ba40008de7155221fc8aa85051b620f6c6f186951bb91416a088aad0613378c1f38ca680030eac28286930ca6160418480010072116c55896e9121e3722000c5290a4e335cb7496e5000200cc4598c85111a0f741df8cce86130eac28286930612196c462828b198e149c291817905da33743078cc50dd6178c25e8cd31186455c2ee48c58a52149429188c486130c2448dcab1121d231622b844d18b622862368adc86130eac34986530b02116c01c8d7b1a72222441383088d27163c28283ab07aa0f8434981b316251a4e1f083d50b1e14a429285270a4622846da8ccf1b7a020c37384bd118623148ab891b0bba101c69f854f297e1ce434948a187c614a429388a128220efc0288cb29143224444788c71136177459094c31142351a590c8a11a852c4e29385231ba636bc6e586e7156f348ca0846538a52149c0bc8ab707ce0f6c64d8d8d00a20efc447889b0ca652f48de8b0b9a7a17746c84ab79b360eac2948da30dce2adc22b844905161c445d74ab78a462adc1458711178d2ade294852308b211343088add1cf6318232bc6570eb21842325c64b2b551a5629385230d292a9e2928523083e5b5a4e3c1531bb923f62c08d3923fa22042a688fc91bb271c9c34795a34e504234ac6951a711de62c187948edf2374284450582161dba20bc5250a46105c282476f8cb62a9c05085f32912070630881b78ef214940db81c10ede148c95692c518e2487453d4aa78cb6508430880c302ca0a4a450c65b05d90eae5538e0b11420eac6ed48a1954e382c4508e0707ce0f6c2c3865319763714556888f113652f42ee8d4a91432adc67688a119760f748a28dc51a96504444c85dc91432c2c6a585dd267e2282585cb0b154e382c41b828b1ae205440274b0b956e33b455380f11c152ade55b8dab07c60f541f08cbb1b8a381c563d57128212ade2c2845a956314a4291845508962eaa557c5250a462ef2554c57d292d2a9e5538dab2c962aa2556c5290a4e5b3a555c4192db12aa65538dab15523622553caa707c2381a553caa70a52241440e915529460f546e24aa799762a9c67683e31b56109c6c492e9155353bc0274aa7954e0f8c6d54aa787fe5bd46ed43ff8a5214942eb841907fe455c43f9542954b1e443c4878107d234c478c847095232a447f790ea8fbb1f748734aa38602591c5fd86d32d612a862898cd8953f166c50941ed83da5a5a4f0c9e106612a6e22f960a952f53841484a7d928a1ca450046f5825a0422116c22d0de90cc68ce833114f908b6116823b1dad278654b89e1084e1bd254bc22d04763b5c2138ffe950740f41188fc68e6f2e8c39b8a4a82734f9c09c487da7ce21f20d0d3e7034111de9f3847692474f9c49142f5a7ce0bd211bd3e7046d072e9f381ca812b4f9c04a461ba7ce186a0a0d3e70281087e9f3821e931f4f9c4c743fda7ce0ff2540d3e7187d29969f38b2088a74f9c22945f7a7ce) (ReplayFast.packedGroup 6 0x341c20c8c388067001468183dd0065044600283dd1a0500ce0028d0300660f6c68b40339912342c019810582ae33e2019c0010a4a149c4a4887f105222c423381a1022233d464a82dd05ca0412002c033023200fc002841722aa21fc1d685771bde345c0a98cb2806700140198d17023250448aa887f27d900ce08c8033000a031c9f6887f22aa194c9268d36823304646cd8309023200146d194110752031a002c1c107ce00146f98cb702a6346a002c0050382031c050865508b6502c46281b7018500160e080051bce195422d81a483830f9c0e043a9911e226c1ff918c838304640e08d9b0613326c0a98cfe838300142be81c108460e9c43f91550d2614120e0c005000200fc1d6887f22aa2ab4653847b195d0696063810b0142379ca44865b038104661f18001000a11f41d4400588be06940028d0f07c604646554005834a00146cd41a5800a0694459888d061233fc0a98c9b28220f9c6d14309834a22cc44683e107c6105a0d2c0050a52149429396d50342119c23280090222153433183c5112a22443ed88c70002149c29184bd19fe33d41f08d1707c61bbc6448cf9192a0b4ca4c82dd020b377c67740058a521494293810508ce11940028408820b14a429388b3116e223444283bd077e151421940c7861206941d58105018e00e429485250a4e0f442338465081300242a49453077d0f4606381a50756041401c85290a4e22cc45b888d110a53a41de4309834a0eac00083d108f6031c6858ddd02a600cc18441a580020f4423d83dd034a0ea66858ddd02a6329a0d2c001034a0f4422a86f1018e04142048d0f1be6109c1d44409800206941e884550de2031c082841b1a36109c2858408883700040d283d108aa1bc41ee80c7020a0ea40a98427196d0eae00083d108f6041406380391a0636d420d8db1075636f220dcd0307ce10060a98c9e87a310040d280010a52149c224845516760f442c0850f18591006082841b084a12cc200915710fe550c06344b38836109406381050a4a148c6e78d07031e141c46d88852a85106e0d2850b020a031c204841b084e375c0d280010eb62a72204c1a50a5214942248c2e834b149429185dd08122b6c2948c5b020a11340d28c40881310242918b9e881317740828523081211646b54409820a19d405580c7084e12cc2ee80010a4e148c375801509ca29dc37883c70a2a346c6e084090066380c2c488dc8dd714a4291844d175519d62ee85290a462b4c33a844d146d19d608285230bba348456444b3896604142ee84590a461a52272c5290a462b4c61880ab14e912ce29485230dd630c429186eb18921774564800109662a9c27294c10c1a47ac33a44b38a461bac2ee8ac90002102421e8b3b0cea4e8c2938523187227dc0008aa70d6a45940e684b28dd700042128b3b07a11a566b58b9e8ceb041468d818f1bf917760d58513155d10960638105083610946e74515818e0414000841b084e10946eb86f11b9d143e29485250a1210f4617819393721e040c9450989562a4c256445b967600021e8c0c7020a109c2128dfc834b02ac53d41938efe260a063c001018e143c22583d10de2369c08280c703260694287844b07a2116c29285230a26147463a85f918e1116e29285230a2631021e8c0c70a12143c1e38015034a04140c98cff0002367c89891ed07a212b433a845b1b225bfc6d38429154d143e0d2850f15621172287c0c719fe043464d81531b35069608280c7032614a4292844908aa4ab454e8da7034a317461785f918bd064e67f85290a4a064c22484570a1e2b0c617818f0a16367a287c0890a5202ac52641938a52148c0c98ad3186202ac6cd8a75021a13520c9c5230a1e064c564450f889a148c6b54509820a149c29185090a1e2b5c56e844d187202ac53b450f8a52149c22b844915a230b40558a728a13031c29485250a4e142428a84490a1e315228ac5250a4e148c6328add0a2a112c61c8c6d0c225c0c6354509818e278c6cf41a58a1e05d40fb81a4832706346b940c780020f8c1ea83e1032611fc23e80c71912327c65396dd082d031e063811902a636d208ccaad02a62244b6f8ddc818f00042c885250a4e148c6878d031a2e344c6858aad018e0464448866319ea231c46d8157097a142467c86e10e720b4c35e44bf8592339a0c9c00108fe0f8c08284bf1a26064c08441198a52149408c942f0edd12fe0c78deb02a632ba20bd411155a32ca082c105197d0686339811928c104160828ccb082e338425f887f11625b5466b81a119d2108c34944bf820a332c01e841719c251dc67481a18342246c6694417820a332c01e800108f6335cb6a88b7110a37ec67284bf19d215f41d641a1820a332c01e8001112e33a40d08ce1097e11ec6728cd7075715dc94496d4834300040828ccb007a225c674858d0cb652f466285dd113a236c63e8416820b33741f18153190900ce3ca917c805b17d429f8944800300b40008033075633741ea8ccf121e0f846724001806600041d586eb08f2230c0828df31bd606846e586952dea32aa34ac03307aa36d468783ab0a52528c46c8894820b00cc375847911860eac48781050d2a1dbe1ea8d028d2b0eaca6188d9119504161d580330dd611e4461890f0dce1a546818001075614942918c9f1b723704082873f034236bc1678e3503b6)) (q (ReplayFast.packedGroup 6 0x512c30885e104523ea4073433d878a196c19e43c584ee590a19ec3e700be0f1419e860d0b1a3ddc10083cf13923f042f18f6f238a1bc420f8f74879f1d5430843c58c1a017c4ff810d1ff50d6632d8748867b177c75d42fd906e289c9be42f982f2177c0d98ebb2c423dba14bc3e31ed616748bc420b8d120b1c16d86891eee1c449fa41778cd200fcb0140c7975e0c8c5c540b9864a0c8c58e400f818e197c180800f0d56031c22c80152cf6182405c40c7860259ec3c78292817314743d9875d08c600544c58292801f147405c800f002a05dc180967b03fe4f9414987b50c52251439280c70eca081435b82f9044221f2063c1ff0f6a18a44a2967b21160bf411080c7226107fe98e80c10a69072e3a887571289003e28e800f2d1202e6180967b2609003e180817701821474b3d85350172003c00c820b130d02e60f9931f002a02e40d54177860259ecb3a8bda82af0304073412f973e14045d24119a3b25afa088c6e700760b3c699917f10461534485940881d71e0c3c8899f207500a632f81110e1a03ac0148015025e04640488157231a015a08cc6af0cb6116408c86ff036a1a7402b41198d5e1eecb58894502920fa423f8118825f112c32d87bb08b21c443858311008a36a41d896f10369044600a862281d7197c2ed865f08b251a4634832d01ca00a43dd83e9008a36a432893e5197227fc359936480c7018c13a8c2480d3116403480c2813b4dbc23d83ad081e16a44448801052d01a6330806908b231a41ea844b07b60f741ef809323ba10cc2ae833d07a6128c27481cb14360a0c552406987aa0ac422a83db07ba00a403480eb08b20a2c1418337056a0cd40a2809d04ea286c9d681050b52054ca488264813b027416980de81d70a0c1808a170e6a5434916406987aa0ac41ed86610ca2115422583dd00520d64a9b845928d20a2c9f280eb00d2072c0bb40eba7ca0e3422c8c6901d654dc14580a10222072c42e859b02c605d409781ff070f0c9c89a41ff866607fc88484fd09e22492088c3cb08b20a2c19e81112a350d6615895370cc2194422c946907aa0a2c22a844b07b60f7401480a1011a024404783d7071a069c464833d00d20f2c088c145066613bc22c80152ace144c28e8f5d221225340f78b3f2e8627c2034c0692a1a0f14193811085630f7402b4177aa1a04149168aec825f392c60240298ca2197c32d87bb002a0f542258455005204bc92b898524aa34c463994b7081610cc4a2852d06021a2435983d90e621254975847b09323f645ce8b89173e53ec5d2412f80521eec32883d513a6115422583dd0cbe116400a805706221bfc35589c50d661abc7ae899b00ae0c0432d86e108b218dc1da80a118d251a41e982b1013a04bc1419109129a27c43f787f3114a239c4348eb52c6e05dc3a28b5306b22e945c39747178505de0f7857b0a761e8c5d8412f9fb24bac6408f6302ee390483f812f15c100a651487bb0ca20f544e9845508960f7432f80150aa615742d688df07960f3c1c383df0d6600a42418cf32a3637a4643883e80530c043dd89ab0aa6116400a855d25c61b3c2ca865b0dc2144c904946900522ccc1418069143900a619c964508b2005431b93e504c2041c014802b08ca17dc39a8eb5245a1db42ec8d6d04920094942883488cb3f646408f63016e23acb1b82b91c8d116e32889448867282c1ef4425a2e2268a0d0ca57148a068452942978262054c14b441b806238c214bc113052d105e4cf903b129505860f787a900ea12ec1929627270a05843bd81bd03724dc2204c63f0519100622c88fe87ff46446df426780c20b4c13343d18e0e0cda1e2c2e700ad010e08683e9021e04042268043142a21721c8c52b239d081635a820480370bcc2d5822900362652102c3c50f6a14742e482052d124ffa102c51d078a1ed4a8d867b040a4c7443e83910d560f4419b82fc87a30b4c17ec95b05f90f1628e8293072319ec0fa87b907225c9c169931f05610efe89f96aa81831d6c0d5810b0181069634d81a527c9030632d875b2a361d5414981f507222324060828a877b0984142896a87730cbc110869a876f306c25b84bb183d000600083b6875700048ad43a980024c8a1bdc0011029070e00081c2861300043ec42e3800223e20e0c00111ed06de00088f2834b294419a41a18f5212ec0f593cd0d860c4c09a87a90976200c42b892727320b8cb948a3882af1bfc5078a61105e16ba08cc6ab0cee1e2c3dd86ff06021b8422c80150142112c22a80c318d251a40a48d9707d256f40228da908fa1364273838d02325264510894682333c7497590ad098627ac1bd8c8107722b646104111a45a1272082ca910fb9031e3c484590186154ca9886130d2e5ae46e8827e8067114cb9b40058b121e742b74001800a0f6c01980c7000230046f740c7800232ac1ee8005800200146da4033800200146da83d51b3500060198105018e00041ed8cb28003054c0004033820a0004019803d1bf622240a9882729de3262082c3dd018f0014000803327da222441394ef1aed00ce0008005006636341f1840080670f5400083dd09a9000600280010ede33fa000c0c7021600cc000847b018e04143058d1b089200cc68984230b0104160888c89074a046468d828b020904660028d032df200cc45080051a06149c291843d078e) (q (ReplayFast.packedGroup 6 0xfa2029c605024100b6224802c809b47740fb971b23be068a015c455009a0f2c015969d0d5e1a7c368801508f615bc25783db22e2075485b8a61226e25cc47f402b809a064c224802b2d224af4b348839046e217429f84a5014500ae0318053009a0f540158457054a126428c80c280c7013401583d5054a26a4029c04d07ba075a015c04d07aa0a9422483dd08aa064c01587c5113e46ac031948919fa17d495e9669107208da015c02b066a18d2015c635009a0f5415283cd08920f6cb2283dd002a065c0c981450dba45c423d889f00a6060c0d383ef02e205cc4c9943116fa4bac01585a9020a0b4c0a9809d04c9014e8b8847b0a861dfc44f8635009a0f7422b83cd032e030c56087d7024e0b4c3d28840809b095422b801500ee1aec0a084ab0f221e24284853f04a207540e68d2f2b3e427422a804d05a60acc17a920303b9013612a845700ee1aec284847f0a325c5c1288d2f032e064c13494890112077c00a8141056a12ac3c887890a1214fc27781cd02661a2422a8449054a123402685f10486211c1b3967d00a609ac0cd8f0921ca435486882291fcd09ae81f9033206a3b7c7e382298afe26720cdc0890ce60a749f583751176213c14f83390336314c6198a6f159a302406882288337059c3c98c51188e30d453887a70e4609aa029c1cd04de066a026c08903be00540a085d1056a14242778d1108920a9424683eb22c2103c1aa807b1aaa0ad41b3804d1db63b7c15d8ef2809b0ad4344818d009a42940c6803b2576014c4788adf0f42054c3a589390fea21bc8e592c1185d01368708d9921d6013480a426984aa11540c9844904d20a3c20743679d7e3e647c8942724e50a3e68897170a1211fc22b8961144e0fa2134c25508ae005403b86bb028212ac3c887890a1211fc28c97171a2234bc22a8197054a17c44b083e91a4e48a415a826913525244b30808884d30cec45c83151e2101de12a850908fe1464b8b84571a5e065c0c98449184e103403b8569054a030c199956280ef09540cb85090a321a2422a819300ed095623d8253913e253a128c4ad096211ec66041dd84a20a3a0ebc45500c7018c359844908ae1cdc57640638d12065c0c980630f8a11548d580778112077c5ad812d17422e945ce87a106d209a2031c197089201dc0fb92990a32115c0eb847d0cf249c41f484a503ba0cdc8bd95530356018c54f41d78a32028ea8a850880ef028c22a8076814711ec8b8830309de065c4aa80890d12064c37a8bdf17de46e45f44077832e01dc4aa80890d12064c22480a308ae5a7436881c7096212bc1da83db08be42dc1808acb13b6075c43c8533182e303c4198bde83af1874044880d115a10ec48381bb146a4dac52d40a3832e25540448193021201dc246812d07a62f7c0518bee832f4acc4a740a38646075c439891d10f221bc40687ab03be12341b380a302d213ecb05856d032e4b04069874d08be1a24345812907d602842438469116a226ca4d887110be21e400a83d507620ecc2568141212234a4099824304aa094c89d92f717a5028e1b3832303ae21dc4888879115a1fd43d581df032612346218449185e187422b960f0c8a29ac2d992d323964a9c48380a327de226420243d38306305462993811b8e21e4439880d10de2474622880b09f6065cb05856d0e3604a433391b31a59064e2858192879f482438a43c98f661142081c103136d03fe012911c817f03fc04680be80670ad401982c6874f0e3c3e3411d85b60b6408e82e705650b2e16482cb009d0e6e307845d0bc61d9a1a1c3d507920a9478a8343130235fc2f086112ca201841acd483066d0d0e3088981220a1ae4176c09f05b105e638a89ab07d1038e46082a50de2062c0bc82ed0cae105c36980e305f31c44090c3e700ad038e30785e30c9618443a984c108ba005414591051b1611e409081cf0766038a152c457153a196c22141c3a116181c19a418b8de2039a0c2c4fd1531013608a839b0bb215fc0408037042247e495d88f100a620744128821019e1e848a98ce30fd61fa49fc93fd0e3a063c0c581850e9624e43fa81c3009a03ea14ec84d053908a60b381c310ce0d0a0c0c18104510a5e06780fb25224f4212fc9092331082e2bf83f8815f0a5c12f80af1ed611fc027820b1ee50a5e05783e11ed502be05782f91ef102be02b80af07ce3dda057c2a51d76010405785b1052d0a960528e2d07ce02947168f69084e00e42be825f2a86587c6aa83e51106167415a82c71eaa1fa4086867b1e9e09bc96693d90aa616ac3e486bd16662a5a12fc2a504be11d2152c3591ed60be47bc82a5021600fc1d3804107ce0a5cb788f6f051a4574130893b1e9d0e9e0528e2c854b0d647b58f7505f23de4211865f1eee18dc15242f985f2015a152c57d074e220c8c785b10bfe0a948cc854b1ede3d3ca6f8cb10b390d660498f6f07c23ddc7ba83e307aa38b47b68f73079e0f4c02787110dce0d649f8848d01e23de420e873f286a185462943d39ee60f547b683e31c5a0f847bb847d1ee20d64b8e43cf879e03c47bc43cf87c23ddc1ea8f6d0b2e3dcc1f18e2d073215cc2eb83592e3a4fc47b8848d29e611f47aa804f0dce19a411e935086b30f847bb83e32ae238b2049c093067b01143e842f9867a0f9c2ce83e305f23daa19ec33d078a017c086865b06b2) (ReplayFast.packedGroup 6 0xa96147846d22e2066a150c197178a02245c9831706c62b1427a8bbf051e531c5e54285852a0a846ea8b8284cb4d649d4837c80ef1d7c03b876084432e4c1b18b652b5e397411081cd06460c2c5e5833f16e90886abb830b16e903d657b807501e905461b48150843702745d041ff85622d6a0e1d3891745066619085b911560e2c3bb86f2817313bc0cc80b9038605d49568af309e22bd20e1c1c3021613bc0d581988387066405c84ef035651a49f282930c5207fc34b87b506ce086c4a38ff92a3637441eb81c3065e015a0e1c52d0c52098414282fb0442070c37c421ba7ca0a4c31487b503fe25143928697048659d41598dd105ca0f5a05cc4ef0436227c05c421b843602e615280b884370b7c14987c1033102e616f819909de28fc132929915f2227c58e80b904361f045a0421b8c86086a132c2df09de06642fe826502eb05d4a594265947e2cf458e9281168209941748349167a2cd425d934f15f20cbc37d42e9967a0ba459a84bb08da2be4359848484cb2c7418083230cbe0c5c3508af904ca2c0a174c3a906020c8c32f831705d22be21d4ca3f069307bc42442df833213bc22b85fd02ea52b2152c4fd15e906660cc865908ae066432c84ef054a227c16f42a5833219642778503147e02ac44f935d05490b7e545834905be0c5c1858a8508262a1a16fca2d08aa0b7c54a4349945a2be41a4845515290d2619182df8c86112454742a5963a28fc2248b2f25a611545a0421b88922cba0ccc349032e2bd209dc963054904561c780e48193032457a84ef022a2bac935851126b904560648511022a28e40448af515f604ec572836915da05463d1859326ed04ee0448af515f64da447387f311c6201c47288570f46045451c80c912fe2bb419d9377033239e40dd81bd019a033c065803115d257444b4892d15ce0a540a8812905c20b7c364821a822b03240448af503ca116457b851108062bea064c08915ea07942778af30a3e032451c845915ee2bb451588ed10f601845758ac5256a0c0466a91e323a62ba436995da819303b428f808915e605a457a81e509de2bb419d80c301921da43b887b10f521eb45758af915ee1aac08a893511a6235c46687f3101e238407b86b102a614da08ac16907da2bbc313813b15ce03e409a83a881f3033c20b40c995ea2bb40768af302d207944bf84ef232e14ec47288e111c6239c45f88cd11461fcc07c80f7277603240de80cd019e032c0188aef15c618cc20d83eb0ece10ec2178443022a003444489492c0a112c57b4443876a110a21dc3eb0875110e2688773094217ea21dc5f315da112c0378d8b19f9106e0f2853b11c6228c47088cd02d2465c267842b085a04542be800d11120eb220bc28315c5104e36986b306524f22205c45f1af910169dc86d6836b196c0da43fd847a3a9a1fcc4b5272e490c1be436f8e820dba1f7cf430592597a1f2c47f03550d9e3da86de854b145c1529188802f1ecc00b41d983b20d9a105c421041505862dc816080371e0400d43df8afe466209cc1cd027105be0e6816e85fb071c17e406d802a01b20e8ca0b03a10946008825087931aac1e443d98182081201fc03f083503ae32480ea87a707d450443cda10618ba04ac1c501290dc61b889448737073c20941b1acd206c2000c63b00010d9ea4285b686af3f6c5194355883240b20b8c5890c3505be0b8816e827727b409d42fd83aa0ff217ac2310fa5080e1018a6085d7248c16c42bb813a295a158c09d148506e6394851113f906563d191d482bb23944718803100e05740dc8194853f14bca7b429da3560222147c6d113bd055e0ab968a84d7481435142698f66420a132c6d30d662c3212acabf1601094601080911971090e35c82d8846f17a42f6846082f348240bc42299a5e3d1a0eec2eb10b9005e35480168177170c05d40058c9e00120ebc6290c4a189c5f095e88367196c152845c834704b4044419b978a2f2c5fb8b64831704241628b228267196c4f0411b82120b1480e4105915a0702071c92b247d02969018105051a0294073858d0c1e178c1588766814b27d491181c90b0e046c05280e28237488c0e48587051a18cc0d98f9c820b018422e40e3974e0a32052c061051a1ee407185550bc20294528913725660e6a071c60f0b1e0a2c052d20308b9028e0d58e2301110276055808880ef1d6c03b87110cb6036c07340778caa036c0c587590ea61c542c380150eb6401c68e87850bca015c914810d05260a344be92228083029473a83e301c6423404e9077014a39d403b803f021a0a34130826f201a028c02096f112764202051c0e3014a39d403b810d013a0a34137900d04c2423483b8585007e3ba4051944f1a75038e03b80a51cea1f2c04e9077021a06cc17e85df051a42048068ee904c224dc41d888713ad027632d80a51cea01dc02f865f0cc2087c071804108b2112c22a809c81c701dc0528e7500be197c330821f211a116431b9077007e112c22a809d01fa5bc480590810832518a04ec0a50146046a03bc077014a4c0203bc0a51cea0f9c4ee809d211a41dc1ab8825110e01dc5fe8ee880ef029473a810d07ce277483b8357104a221c01f809d211a0104b788076813b029473a83e30bbe038c84483e70139038e32d80e28147029473a83e32b4902764ee8f2c80ef556c840406380d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1de04f818308ae295410d80c301a62edc03b8bcb09722e845e68503026e336c794850b03f62efa03bcbcd00ee1acc5b2815d013d01de5e682f908ae29541498ba1013e140c1968b6506d203d2025c45714a9003604f81df03062e840698bb7026e26bc5e284b709fe057c0548077179a330c3d18f8311ca2384471812b0252200c42f891d259200345e5819306e61c746468dd525ee059c1b0916f23664f8c0258918801b077c25b8cc311ca200c96488e3114623844668927117e3e0c094812b0f4613fc36082630d161a3c9da956f2d6a01442cb80d508d622ec45b800d110a154405383ad07ee10aa06ad2c10a360fcc397407781522d945e2809f03062e8427f815f01a62edc25b81df026e26bc39c81b9177e05a403b8bcb1df61b041fc837d139a0a8446888e1025604a440188bf0aea2294a73956f03a61a6402883a112320fb4b959519092101de0548b650d722f1404f8183174213fc0af87b9002a0cb44b1807681532f1404f8ba109fe034c5db84b7026e04b4937409f9742022404f8bcb01e62e4c0fa96b716ca02a45e692ad0d560594b3d8bc5177e0cac278851d0f0e4c7c155931a815302a4044809f179603cc5c996b716ca034c5db9299178a07ac25b853911ca200c42b815702ee4b241958af716ea01d406a8a5505022d3a0abc089013e2f2c0798b932d6e0ac45b240a9813e2f2c0448ba109fa02a2079d3c5013e2f2c044815701e62f320abc08901a62edc9568bc5096e5af2079c18901534a645e2409f8112034c5db809f178a02a45c981e90fce0c8ca3d868910ea146445f95bb090902a6044809f12f62f1204fc0d3176e1b845d0813703d61ea40b68bcd001e02a45ba80f317261ee44f2896d177e2d9427889cd07f20b34344851d02ae5a2c04f89a481e705b45e6800f1742034c5db91b5158a21d427888bf177e102c9da40a981a62edc25c81a7172602a48da88751006215c49380f2834f05b45e6800f0f5207ac5d080d3176e04dc4f28bbf09e227341fc82650d120a5416082d916c905b63d481eb01a62edc25c8ba1073a13f4472892711aa2d940b68b75062609949d783f882db2e841ce88ed10f646d45c980d3176e12e43d488e5124e23545b288bf2ade0ed447088cd09fa07ac09b896912da2e0c3c18373034e2efc4bc92cf02da2eb41f588430611069e0698bb709721ea45d0839d11ca249c46a8b6511da21ec8da8b9312da1dfc45f93b508be2a820cdc32515ed064e0698bb7096e330c47288030f7e04dc5c1819316ca0cb44b4876b16ea295457b830f00ea4e620c9c0d3176e12dc158824682ef034c5db84b70081057e5c980d3176e12dc9198221158903aeba18e7881a7057c52a80d3179603ac5e281eb2a46239c3f98af7064a12a20afc15f00c22e4a0afc0eb01a6066c5e540f3864604d4079830d12524e841548c3681a7057c1f3815f15ee069c52a807501a603ac5e281932d6e2d9437080570e0e0f8457e83db0db61b545e68abd160e156c0bb8e8e834f03ac5e2815f00c2064e0c98af70b8a172c00a8b93063e2b142778293021a015c5d082390e0e13f46b18bcc83271dfc3c187bf10c21c620afc6d101a6057c38581932d425c5c0e681c708f6069a0c9c6d102be1c2c63983012d0e2f340758bc501a600541ee83cb078e27a40c48b9316662bdc89b8061290e5bb20c4cad51741057e3689687179a03ac5e280d30efe1efc6828b93177e13cc5628301062e176c5b240eb81a625ec0698b9303d24a645e5832328f621e443788ad255a2f340c98bbf0e3646ac3c0844908ae2eb452a8ba107da034427b84cd086e117c29e40d38112077c0758bcd03122e4c72e815f16ea0c2c4a98bc50566371c43c886f01a613ec97992c108422e820afc0eb179a02240c48b931b8e21e4437814502be2f2c346828e82bf03ac5e6808903122e4c6e3887911d2057c1918bc5032645c48718bbe83130a94180808901d62f341428b6506d2062444f845709de295407a8ba08567064c5df42a5a4060622147d17115362efa142c189240606240758bcd01120c9c5ba8375026a064c5df8457174229540fdc81308922eb20c4c0eb179a02245e287a3031207ec5e5936302be23944018857124e0a14193828e850b03ac5e68bc5011206240fd8bcb02be238442f88e5124e215c40193630f460a14147cb7527421b0c99d972915ed0a16142917a83f71b4435987bf065a1c3a0c4c08901d62f345b2815d86d21bd2075c08901d62d940ae87b30d5a06245c9832d142106265b286ad0f660e040c48bc5051e28445df8301131906260fd829282bb05740cb8bc482bb2f2c0ae80eb16ca022477d818916ea548c47088ed119a21ec8da8b9312d206e45c18bbf02ce1c8c27a84d108be45c2150c4bb10ea23948da83a3172606e45df41898976277c5df8189074505763688bcb02ba2e4c0cb819b93de2f120aec6dd16ea1b443c480eb16ca02240ae92b3178905765e581df1df612ec4fe84ef069503ae150806105620a843dc8197056a0224152835d17061cac075815d0dba066a0aeca550562065c5e282a10f720224152835d17061cac0759363179604b40ef89df177e13d41d1821b02b903ae36886ab1bc25a1c075894485630c6457b42a594aa2f1409682b5054a2efc21a84931df6202436893cb10060cac57b880516e9) (ReplayFast.packedGroup 6 0x8fc053407782f601dc085806107aa012c1f08457021a04dc23f806d0d724c7448b95bd076e0d8c445413788fe0224085810d122e04dc084407788ae05ec23f810b00c2043409d80772482245c56084bb0d66498a09dc01502f6042c030859107aa0f8422b810d08fe245c9f2813b03021b8435989c515820cbc318899b1519060603083d5066a34bc82b417b82160f920bcc061066905de285816882e34b7c4d68d6e82df3ebc0b241698bea137420790dd1072217400c802106e105960129550827f07a430b413b8f161e0c3c88a790c5a268419b86a70d760ef2091c091024504962bf821082470d7c9f2825b071e251208fc2e5071a0e3c73e40e1a80a22a4155409592a215642f187bd012a01e432d8611027e483405c967b06763baa04ac04b12a101e60868951036625442ac85e308961d2202ec12100c21c04196832b00560f843df8015090e06b404a805d046e096413989f280bb048c1f0802b0b9a122c243832b065a1f8c0548c0b002a0e34146898f04c22c241ed812500ba217413c80e108c225bc26b8d011906521c03c813a80bb00542438125161209842458c0b0b9a075408f805d1bfe25cc13f8a03290e11cc03c8cb50277059c09d412588de5a84a8b8a0282470cac196802b07c2173424381ad012a17140e78123051a04940b2856512e6533ca2a416587c200ac195832d0b9a02a424381ad0f7e0f9c14687010dc2005450189f3211e18cc270845d235652240b48164824b08dc12e40958e021efc00a81250f9a1ccc0e6809504e611820b6c03f042105a60b384d30ff1059e1438ae482cb212c2238b5b160e39841c48e8e82c709cc51e41598bde25ca0a0c61f134d049e2fc84fd2c09004600c801129ed015612a8319061e2f62015c3e70055011e75796331c4100b62a390a48057015c002c00508aa011a002c04700560054002870701520c042c486890b620f842e795ad2772167c093885b005a14fc2a08171271628944e780890dfa0ad40ef8339213e01541c086f72701049e00280c308ae011e02387070b121164ad6844d247e058c01580a9024e0a0434d810b02b20f849c5820e824f1004023c65f0526001401587070b12173c1c785a10b3e4ee4ad6923f008e0b4c22e839b024e10248008916824f001406140559aaa3e4c4368f0a808f1c1c2c48337071e197c91f92670b9e28942d080548057197c023802b0f724acc3838589247e0f6c0308a2500ab1174395840880571c1c02a865f07c20504023802b000a02a4093806101862f8a093c14109061c1c02389610b42167c9dc86a70d06059491b8127270e07342e3834c82cb1e3426f816682831c1c023896100560f9c0a0800508fe147c0b284db02cf0e3c38a41658152522467e4141808e00ac00287070152227c22a845708920f841f3850b277210340618cfc820f15fc8eb40478cbe0a4c0b185890e0e48fc072802b002a00141e883352b5a101435c844d008e1a6c8b093e5002a02a48b59163020e1f5c1f089a8824f00542c486a70ade16842cf86b9270e0e3c1e74055a4ce1c1c613926502c900ae1ed8707060216c401586b900aa50d422b84552566059a02acd2f066500ae38383010b6200ac02a8455113e115c224822906690156383805508fa50d4697846d0cbe0cd41f38707286a1a0c2c489612b5a48dc0e681d5074e01840bc845d069a171c7ce405580560f84241402b802a0014383858908f600ac28f94350282266431583e70cbe1174023c10b024d00ae38380050112077c18085b10a16115422484570a8200ac61d91f526e61874a8180d1008e303461e8c4518a605a438d946b0f4241e493283271805011e383946b0b8630ec594844908ae47d43a19372800b015402387070a3a00549328c27000a499a0b3d37318763034a81844923e9015602383d1008e1c1c2c480550b9e005438380a9000a057c613405583ea011c38385a30666007c98f951f2a364efa023c055035e005416987070b120f841f3865f008e173c202816f03c60cd2094c015008a136202ac65f07c204a40fb971b0a3200ac6e880548253042c38393b90b1256b41ed82d308ba04a40b38513237e39da0b3c0152a3652cc202833482cb0054002416384ce1a0a0afd31d0a59055e19382ea82770844a48881d1d2252e472b40c18c220304061413782a6388a054c65b068602a2095c69b13fe0692002c65d000904a60e7930e81eb48b406440f3855e2b9206dc00d2532196c0fa970f050600a422c968d08962b8c57a8a3915ce2bec5778aed06ee033c0f78135032a2384452830921e2058c7528af281ab12ec02040d381f61fcc1bd40a980960a2a053c71115f1027e2bf8fd080ef37dc6fa404b8f1e01840bd804b156601dc1768269066d01de22c944b00ee2acc41b832f066a2c3c04f872b0e52043c0c0869a813f2acc02580db286d01de559810b01b606aa025cab30e9e11643ad83fb138a018419b86b915650036006804b001a0c0404f8183174201dc5c9831706162d945ba86b30da64f245e284ff02bd01de04f818300ee295410d800d06022e840698bb7014e480c5e240a78306030c0ef84b709fe14dc47387f31e3e39e203bc00d0602027c0c18ba108ae2f1427f815f0fc2012e0cd8bca801b00340258077013e060c00a821b256611245c98bad01a207b43d5813b1795)) (q (ReplayFast.packedGroup 6 0x10422a8c731ad9003e007865f0ca219841c9809fa60a0c0c9088784801f2ae41c9800f08aa2f1c5c887ab08b201bc978844b013d003e55c839308b2003c52b8aff01a9003e2258ab9016e0e4c22a806f01ba554ca868041001e031c59f8dba81bb2ae41c9806f1286010406e80ed020307bc99c91ca81db2e549c98b6a81bb12ec5d740b787264f9413a89c3249a029c16d80b703550366a868040816f11541ee91e30082543423d8b6e814f017c2e687bb043d027e5c88a5313ce2eaa021d2770086208c2a7885081371f2496640778272026442e406189b6147a028c2890081012e08d82c3059202ba024c583013d010e3a0810680473d6c97e401785ce527a004c9410046005c021804b00a225040048457173d002603b804300960124004845700c202bc08589510a3a068c5b14061821601840118049065e012c19b86d300860f243d9809b00ee002422b84591cbe03742438b63055a036486e81d119be043c17888fe813701dc011804300c2012c024845716c6026c19b87b30202043c16880328137012c004810d015e042c0a98a8880ef008c00b80430096014656284ef0ec9008e02186ab0046115c03093ac804704ac3448023002e1ebc22b8bc703d2066457a40238046005c56284ff0112012c0118017158a01dc277844d03e6477408581a88047005c0249564802f018422b8b9100c2005c0248b58802f0184024801716d60c1c0118b9500a20cbc02040518086018402484b7171a1b4419793ca802f116447f80610086014400b86d3096e2e3469783db2d0d005e22c800d03d655b447088cd00a21b4c02187b300c2012c2268b8b17121874b1385b1002e3ea453e87290e5601dc09e4017932e1e2c31680170cdd014622c800d03d601845ca84bb089a2e2c4b38aea8087010c0288061009240a2028c061009201445608457008602240978d0880a30144021806108ae4eb45d28b9f268a34246b684ef09e603b45ce4051821e042c02180610092115c975921909de363a021c78f002a0c0422b806100923f64087810b08b20034053804b0012113404d8043000a134c0308049065e0f6c69785cb0b8a1c24002844d0da6012c22b810d08b2179c8b08a01141a244c50184e3132209f415382e72862337c0289340808702dc085804b0012010c0b240b780c20c0422b810b08b200340258009021a16c4021844d1f5e026e05b8aea808711348b0806100920cbc22c88ff02020024086844d07d204dc021809b09c612540ac413788b223fc03080490b4a0ee2076c6d105fa4dba053c0a70093012435c810b01da01243c780a9002a115c22689bd02f20c9c09b820f0012115c086816f05ad04de226800908ae0f6c6978c1081db01243c780a90eca1e5c00a8b0f089a26f48b084dd14fa05e43dc8049161e1164080810f03ba1a6a06ec00902164e2a03bc00902163762024c459001a01dc024845708b211349d1806124822bd45c88bab063e4b4203bc049011201dc57d80dd00c22e5a06ec31f158a13fc5d24077809202249b488ed10f6371c0308b8901124da4476887b1b8e079422c800d136618742268b8a80931164024806100ee0c54030804908ae0b5c3c780a92d1901de03b878f01525a2c35c807780ee11343c783010092115c22c800d2856037458b92d1165903765758459001a2b144d880b9163d01de08581f324c1014e3438b9e8093043402b810b08ae01240f9926100c2014c054894103565a2c2778b7d1a11014e35993ac809302a40f98009021a1164024810b24c2040447f8cfd000a00240f98459242e179c896885d00a62c244224049821602a4004810d02de113487d4047971e3eea004c049008e0024030812b00ee113422b8b9117164aac0f5958a80ef0f8403b8009008e04ac2268711060203b430e80dd173102de57680b715f504ae22c800c81db07a4b0740dd88ae1874a948ad5176102de05c8ac5027e2cb2023c07700960f8402493651bc100260048457008e5964023800908ae02dc03b83e1008e116473d8314808f0f541f0810d008e0374024971701da042c4e5842908f2392a076c3d501ba0124b5081c72e2e0f8403b8711089a08044ab81390aba042c13783b308da10344c440dd8012115ca86800908ae014403b83e126ca012c6f040478012115c6b6810b00c2043402b830100ee0f541f0845708b2011cb508e7b27462e945c48953158a0224277913080a335b422c8b708093002422b950d008f0184086857108e1002603b83d5089a012c1f0810d01da011c3708049001220c49a9806102160cd419b82e5056a24fc0288f2b20a214c410c91612035014622c85b90019002603b83e1021a0f5407680091d5a446487e805110a90026025807707c2043402386e100123ac4374804100c2037419b4009821a0f8402583d500ee011c02486e108ae03b4018812b2c5a085cb1591011fe20024374804100c2042c19a90d31e2e0b7417292c700d504ae02386e102560c74020412b856a029e0308336809303b488d90d9059e3eca023c3d500960f840868047222e3abc98890fe808f04dc030807707c2012c22680a708ae4d1422c806108ae056c9a9895f11fe098400693652b0a043c0858041021a03b42fc8c290f660d64b53812b03b20ad402484dd008e0914298413780c201dc1f080a708ae3aa2053c10d0602) (q (ReplayFast.packedGroup 6 0x4033c2bd0211013633180090c6e16c473092012c6e000414682e5056a09d42768292803b0e54678400b80f20024900823b2c6e08c40008071003a09841378e55009a026c0548e8d23f238642ec80790af2084440e882522a61ffc125800b00f657940c181310211013603c8579282a39fa00ec0a91d1a01e42bc800905aa007470c92731042463c1bc8e83051a198432881d127ca0e34063401daa6e0b540548e8d0012007414880bd071a0e3c1938139044a088c2d391bb137e154c2ae80770c8e214c7438c6f1876019c1cd804c803b0b540918e5501523a3400486610ca200a44a2845500ee3a1c2408e83003a24dc8a9881d01d900760508009067a0064a648223064e288c53f83b7003a03da03bce7f240e108c20c8e891cca3a0a038c001240202a403c963704760024038828d2c6e01e411d92010152000403882310012290c5a180cf03ce03ec3f791d91ade112c5ae40719d1a0024130826f1caa47e470c800d00520a0c5b38a4316b24abc1c24001a40202a474680790af258dc00486370b6a16e403b8e5500e223fc1308277010a2d9c0828001012203f41ca83971cfe043e1ea8e80800302a4746863b0c7215e464b81b70e2e27147478de10cca00044e880fc820b00243f780f714850246336866b1cc21a147424085a40201e411d96370af218dc0548e8d0c7218ec2da85b911fe0984004807700e2386472a8085065244dc7408397012203f62ec881b1032207441e91510249024607e80911cc103f61948e5505a604247478c7f19a2199c73f8e831d0a0a64a02936526fd024633486b31d1d0216130800901523a3431b807700e239542ec8c970122021416e82e51cc203f408286710cda06da082c1090076044ca46821081fb00243f7887101ee53fc533408581523a342ec8c97226e3a041cb80ed103a454c8aa881b0496092449b8007010a1c841e183c10d8a041421c40ed81523a34092809b80760422048c009064e295c4da8b7701ee04d43f887ef1006215c0488977103200ec9ef407784de019416a829116ce0e343df832b137e169c04c4071ade63952032c26f05aa0a44193838d071e09ec2d3807680a315e448291c11c3100be0388057005e1aac01786b900e2488c0e3920300a21e24032807280a311640388c8324460714141802f24061ed432d87630136014491295f91b0201ce1cf80d880a3547c17b804b0ad20142038c02f0d56043c19982dd005e1ed432d844b05060c04344810708b201c422a807314ae29045268a532a461e6447091d9046235ba039c30103ce01d45ff87f1100601cc06e94e7169a2eac5cf8bb5052e36842b8814507d6019422340738fde22945d78b51174643c45e087290a221d8a038c45915f22b8c5778c570c42116451c81e712fe11540768af515da01cc03887a92a4612ec05c93671a1a03f4470410f8d7200ba07ac1e700ea03d45ff8baf16a22ddc8d887ee81eb079c03a80dd17fe2dcc34095010fe100be32f802f05b600bc32d87972d5a353c14190c70f6a1a9416c867f0eca041c22c838d064e055c1e992531346320cac4844f2a1a03d2017c10f0506196c6a78015091613bc86387250e4e155c08b838d06660e1c32d90c70e4e116400a87250aae0b443da802f00665cdc06289472a1a113cac4402f846600ba08bc65b0f6a1144163844b0911043e141865b1a9e041c00a8765218e1e5cb45823308f21c94393855707c6043c02b811f084a0324a868ed481eb33ec07a410f8506015c19983870d99041e083845924a1042e1dd8056820f042c083410d801e015a085c4590186546c32d876508b20f6432f8029263a31a408581f502521ae4141814906660bfca9b83e88217196c3b292e10e56057c3f2845907b200a400a93e52d1209ac199410788b2015c00780c2809b3a34744804d083a3a0a07ec3f106ee476445e8d6f135a087450293b5105a0c2408b87d481db079c07d87f10fde200c8ec88a529ce05c206ec5612a45035e0048292818f0c9c4df4091826a1b1c0db867105c1022e8f18cd515f615ac8e94053811602840488053014502462138ba080a7109c27780390122261422a80528123198432880791d0235d4a3192010bae17647418e55242e171c13782d5233d022e21380791af24cfc444407981fa41ac05490c900f2022c8518acf012258dc1f491e11631024603c80fd20d602a486480912186022c851842701ba432c85e8d55056a3d8c1ee90af0daa11ec85c848f17350246277809081170244084808b08fe432a048c10900f20284076408b81fa41ac05490c908f242e41fa90bc80f342f4084808b00123bfc34e810900f2428c85e83e30117054c745407980f202448c680c680f303f483580a92192009408480d7007a42d4809808b2a8a432c1d78d5500f249fc43f847b057a1e848a991572172093449b940d099613241a088652385035e861901301fa41ac05490c9004a42d46c1803d075e21fc4419157231e50cca0684c7098a454c045857d0bae49fc8a7824d126e187439e80d7228e0eac48a890d115a476442f92df04da4f04336814c81fb04240aa90bc81db085423a40dd82120f8caa290a281ab26ec07e40c7801231a46d490a301fa58dc8bc407987fe0eba007c39308b2289ca0b800f0cb6112c1f180c72ac646bc03c40c788aa4eb405bc66107ce) (ReplayFast.packedGroup 6 0x9a031c995064e251a013c02700c500a657c8afb0f3e0a8a013c44b29121f04034833d0e06023409b80b5009a00a402b80b5067a023c3818123012604d40228301020e028419a83371b6e0b9415a847d08fe0d3491e812f16fe028c5be933300ea1fc440180272a1a4b240c28bb4816b00a416b4069a91201140fa81252a361464a4481f500ae048c09487c3067a02343288033008a0494a8d84ef050604e404787030052024c32d8069016a48b4a8693290512559c79d81af023902d608380a115ea033c07c8b3f092d028e06180a306b602f2056c0bf25ba27bc061806d015902c65c580bd17222e240689377115e2e5c3d4806d1729024615e867c810711ec06f4081938a309a030c06d15810166225800f011211540378067173e2e648e587f311ce548c9b48ba313ea2e9201dc14900ad00de090898100ae00dc772907b07ba02bc838803b249a3f3402c82f504c2077447f403780c2260402b80a520fa4fdc0508037210a020404190090122098405a91f881230244041c05f04de0044a57408180c22604052908520fa41cc2eb93f71f9a0cc48e0820b019e350440e81e10c6e20a48ab88ff29360984a6a935480c3020c4c080572dea02c4804808100c20246052907d20121764772803727ee23fc31b825f07be2d2c481915322660d74830406181025bd477280950122027406788ff27ca0cc422a8661005e017c03083908123003c47f4081814a41f42ec96f51dca020401b93f720f609848fc824b056a454c41e881d2cee0cc413a80b507ba41c41cb85971032198c0488089001e035c64581f514250246b7a809507ba3b94055907100821b54048848f215641d205ac5d9010209841259153120620ec3f580b51a2a0da483040b19302015cb7a8ee5006e4fdc83d8cb111de3f3419882610b32218c02c81e28107260402b80a520fa407c04196f51dca02bc15e9273103a20a407d9009196223bc7e68331016103eeb7a8ee5014a41f480f821920c102c613094d503c5020e4c0901f00ae4fdc83980831dca451480480b101f600ec05740b18162207207dc211057a02ba058c98122a602c483040839302029483e90730bae0e6480f93f720f6359401b90850106079440e88251042455c3f5918f2936076405a94a72346180c068871b03c203ec31d863926aa1fbc0db85970cda206a0f2d3f7086241820f1c3dd20e10776007948883b3108463d41d3856a0c64096815d174a01b419980ae839b08f47f541c79d3e38842108eae81ff00940cf80ff083e44320e2c817145e070eb88885c81fb03f48c441bd81a239ca0d2c4b50d82127c0de81a483770e044a741119e0601e40888108837302e418d401b8f22006a09cc1c7027106ce052968a80db029403641af8cb60d3a0c8c19103f106b6330845a834f07940f080be834b0efc9ba41a182f62d9c3488d191e5d029632d86110cb602a405280d68337465c0dd8496823b047442e4165aabe0f8c0b241998e76019a0c9ce37041a3e7a0c4c2b91eb101960129116801300240324181801206820b3c00902cd02ee00482ba802b005405d40a5801202920bdc00903fd05e6004840882eb002414d417180121cda0afc0090d29056e004833a829b002436c413f80120c4209ec00908ed04ee0049282826f00241eb405b8012016a09ac00906fd04c600484c2825f005474a412b802a3f82092c0091431048e0048c68823700245824117801229a2087c0091905041600a8f5c81fb00544b140f7802a1702076c0092bc5039e0048a62819f002451c40c7801228ea061c00914b103060048a42817f002452940bd80122922056c00914ad028e0048a468137002453640918012293a042c009146101ee0048a3e80ef002422e40678012292a029c00914bd01462898174809b000411e8078807349ec5e3401da73e13aa000c01d0146000473f847f1d0e3a3c0488108801709bc16a4001803a386403b8039240258dc0548e8d00a601dc90080a91d1a002cb1b801d1c3201e40048637000239541378291023e019c7304039803a01dc03c8051104a221c70c80391bf5007603b80790af201ec31b86610ca2041c22580691d02165c00e800b0b7a2404413946c803b007474782cf0211007615a804d1d1a00743ce8c270d7a47342c88e8306aa39fa03dc00901860134746801d1d0e01ec08480911d1e02140e1851909764e8a048c07700f20b3c0058110810b04240c1804d00ee01e42bc800908fe081423d8e7f1cc2399c15e8b1080f73a1c00480c30306013403b80790af201ec04282051cc2042415e800b0ff90216743804d1d1a00740e180d70976227c9d1407b809a3a3400e807700f23a3c3b286e70385013600e80090cb601ec073401d810a01dc02696370016042416782bd1d1e398400e91e107d101360848e8700ee01e404280a91d1a15cc370954b103e1f3c4158e810076522c2df8e45009a5c0472a404d80ee01e404280a91d1a15cc370954b103e1f3c4158e81103a454c2cc8e45022254dc89b8e8f04c21b4c382893700990216014893c80f70024060407780ee0f8473f80051d1e31fc0844077815a39ba038c65f00ba035a026c4331d05007602282b5001211fc08480bf057a398433d87b705ca3d7c41f9464800315cc2ec86370b6a0024000801d1cfe0a34130922f072e043a000c04d0b62)))) (q (q (ReplayFast.packedGroup 6 0xf8c32f80150506112c00c801100b6196c009802700de0594007838d005e1f0c00e86372c8a26a46ec865107ba3f242298ec1059236940238fe31d962b945b480c116c6044c3d18db32285011e1958d2f1115006600a800f005e007432f8013004e196c31b8019135205bc5f180f301b60ccca86808322e1006600a800f005e007432f80270c6e012c199801901b602e40ad80f31dfa11fc088401980960f5400783330dc2112c00a865f05061f0c00c811f05aa089438585950d1211fc0234019802a197c02682830026009c32d8eb51396006c012842108fe3fcc00c404b802a0074007832b0ae2543200ac01d0cbe003c18080e5066e0cbc3dd86d321061a2435593e50c52020438b804b0b2211f48b8845507aa18c408292eb009a0052025c65f27ca115400783370f7618a40408717003a0cbc84186ab0d1203941808013004e196c025816f17c6329423d91710029012e32f84550896003c19b87bb003a0cbc84186ab06022e2402580b50cbe1eec00e90830d56003c180809700ea2b1408b934f0261012ea38961b028a1a342fe40478cb6004c013865f01fe449400783010c6e15e411e85bb0cfa24044138211008e0af40c94021a09a499200ec013004e196c010938b0042197c009865b0c6e01941f18579003a126c4828821231e0f54013865b0c6e3c5c87f837921f1008601080590f820222010c0210332019c030804b173d01860178ba480971e8c6dd80548043003c1808b89011e2e2409a800f0602012c19b96bd00422fac1b2806d1899012e009800f01ca0ad40254059801e004c04a80e500b20ad402580951712003c180809080b302545c4805903be060c007830100c206640dd8020812f11540ba409580b2003c195832d01272bb40e98b5a81231154047d6bd02e90166007805500b20cdc15a80e5002606640254059805e11545cf8067167e06646dd405588962e62025c0270cb618dc7578e211d3e175c2c5400f801e015a00ec0270cb6071a007c66107ce0f8c0378013004e196c00e956302ca4e2c00786ef00be087c02c401d803a112c22a806f154602d2007c6510cc200741f383e3001e01bc00980270cb6558c02585db013d012e013865b2ac605949c586ef15f202ec11a804a803b007402a89210082015400e84552085015600e80b707ce2ccc2ed8054803b0a0c01787c307ce0f8c007845500de004c013865b2ac605945f1851f011e1c4c3888227242200740da817d02fe095a047c0270cb64e2c377805984762be2025ced31db2106476840138896004a010c38310f21fd4b5e871f26b6026a00dc0270cb6412a009c01300421154025830100b2006c045c0b92c61006e04580590026008422a804b0602196c00d80bf017a2b1456a84ef01fa030a00dc05900260084045832927ca098437080e50cbe0ad48b080270cb601d404783d5003638947138d671c2638742cb813b11f624048a9882722a2084200dc013004211540258027013a06ac02c93e522c21944013801300424774048827f011617d40d689c526fe006c16c409183923a9441c408f804e196c1f491372c9a3ad48fc876c8117115402c813500420c0416b808b1d52046c03a80dd175625c45c8408b80b2008419a80e508aa004c32f865b2a1a15c405986dd2ace244c0d6405988aa0084009830107d600bc19683270506060402c80f515ea2bbc5718b3f0976356202cc18101ea2be2025c301173e019c0f7819901ba02d41968ba28043260432f805708aa003c04481a700b2015c22a800f0112069c00884110aba01bc32f83eb004e196c0108283259a278404b402188aa0f74007808900de02c40568e790fe621dc6e380212452029c69791e301b10086013865b011e278404540138122004c049804107ba0f8c03784550cbe008401380a3011e017c05a80950bea198410f81ad0a420bcc697804b111502d605a8b9e811f023c013822d0266057c05acb8900ce04045cc40a38026008422a809301220f8c04780890082197c1f58027005e0a0c051822d0266057c5cc8ba5199a2d1a051c2830f86017c0a1821f2a19024e04883e300de115432f802100260fac0138cd501121f0c0178283034e025c04992cd00be154c2af821f0d7a0b1c0d0409399aa009c0498ff702662ccc8214097819e2bbc14b8ae28127009c116813302f60c145b640918026015a047c02715da032404a4021821a004e8b0808f00260084314918b0bd606b43c08081a8ae0cda010c01327c9005658a8b3528e202e44ac4013811e0fac1c682830032194401787c3002a1e246d080210102004c0e7803280332d0c5ae80c102ce079c14b4013805e00543c48da1004202043e1916106a62a0400c840f0026016c02897371e46059c0004013805e1f0c42e82ef0666004c09e8051006640e47918e408043104427180198032008404b913d10b9005601787c307d6009c5008a0b128a10442fa872d0022270404480151ffa11545718aef15ea333457d408f83ae023c3e1838d05060b5409c8a0b03a2070a047c1d722c24f940728337065e1b843dd86d303621e1458d8a0b14fa17d426f872d01ee4bac0009171033232b4856804d0171011e32d80b9011e10a40238091047a416a048c0270cb60242047c0270cb6067c11e867d057a383a046c4ff01d5009e0a4802680d327540ab40278cbe) (q (ReplayFast.packedGroup 6 0x1cb87805d15f22bc4ab786c1140e0ed40db80410c3a0094577863f2c7e00a43448022800f016c01380310112014c574871d001a49d4470885f11ca215c45f88e90f422b9c003830100da01bc57892d500c2003c9db40078ace015c42c800680df2b9c57480310112009c036806f15f207c4199406fad6e0384640804080db00c4044805b0016009c8f88af92d6e014402088f515e501760068d2f2cce0ed44838aee80b7007457d4031803a2bec576800b001a033c0188af480170074014801d04a614642858449011213bc006800b00f62cac59b8b2f0156229c0b5400b804e002c57c82530a32142c224808903be00343d3805b018e2c7c0cc87f680b700345778af30e8e1c6c3d3861d0a3618f427c88cf0dc606fc171401d804e016c020801d0346017400e948902b63b0a02ec19700da596200ed67b00b601b41998af9032e279400e91f1004a2594052800d15da2bd40678af32a462384452816b15de599c3b3805d15e20ed405081a480b7009c1278197014a0324b4440318f46016c9bb8031019a032c05593790a02066c0a881ef032a238c45188e5117e17e4093973f004610bc21687750c32327443f88fd22aa455c458868b1262101cab79559112501a67a4822f1c71019e1188f3c802b0054b1b4065818601d457d406186ea1b2c0e0405d8ece0f549c5405b83de023202cd1f9202d014e00c8c8a80970b14084404784ea527a019c2d31ebd00be13b8275008e0e3c1c6801f806601a40204019803205cca4440198032015c00f81f50205007e0858019a91200bc0208019003e07d4025833300a6286c5328145190225eca86405384e20092017c019004a09c400c838f003e286c193946f0246051c029835105b21e2423d95b9005d014ea3783270246051c381838f004a058c16984a6803307d4029832726fe1dfc01294eb003e46ac78e82d326fe1e2c00c8a1b04fe26ec6a8923d251e11e4708813e80a74dfc3bf81f50f163c7422991ab004a0066074801880971efc6c2832b065a014c0fa801f00ba0164a37804a80b3009402080d506be09c450d803328de048c0a38f3b0405014e6c2832d00820cac3df800b014251740258025071a0d7c02e827100da0d5c4968f6301121e6c006815d15f6030c5e4823d2281012e196804106561efc02e834d192a0f32023c2c705b601060068b5b008e11245ae80c1008202ac02581e103790106023804116b21f1414e404b808e065c5b44047801a2d8c060804700822d643df8b6301820034029927511ce24440f787ad00da2da40b3804b0c82008c2d88689191e5acc8b3973d16bd014e5b1805300da2da427e8b5a80a72d8c060800d008f2d9c0b08ae480830e04013400ba406002c195832d2532024c044400b80164a64a44400b913e112419680a90dc207f43e2804707c21df423f83b102d25104ac29365025617c400583e3224a0f54020804d00f230ac823404187c6065c1658040808f227c22481fd0f8a05dc0548ec113520b2400680a913523b049c5844906560cb40fe929902a6065c0a7814b008e016404280e700a606342fc8c7f1e21016606891cb0fde1fd448a881117ba2aec1ba81870611014e0cb80e70efa1d1c029404785922ad45f9818d0bf25244788404180963ad4572403d9612009201dc00700ad00de0238aec802f075400b40078076001c05283e71dde01bc01b93ed1112209c0579095097e41b2003c00700de00dc9f68889104e02bca7783e700f1001e03780370b0a4fb444087cf000e00ec441918f00b2222441380af29de010449786010bfe00f42a585d30baa16ec37286ed1ac2000c0db818f12650166037803700b24fb2003c06f006e4fb40038059815e222441394ef074a029401d90de800f01642da83dd007601bc01b93ed1112209c05794ef10fe45542c28041292200f4831800720ca01bc01b80af27da2224413892f29de41bc037803729224fb44448827015e53bc020847b031635840014007891e04b41e18007202100f6057806f006e4fb4444882729de3b8a001c03d0afa0eb444487ed00de4044001807f00fa053c0a580d280b301bc8bc803680ab0ad4a48401d804e06cc00e80a5263a58a44f287b903ea27ec0e881a8801f18740a04009801e0022006c00f0019012e0078c76808f003c0b8402f801e0532014c00f0629009e00780d6803b145c007802700ee10f400e85110b8e486c0bc4027801e01dc220801d102e0564012c00f11fd007635c800f0eae1d44295801d03961aac35a851708fe01dc21e923f24ae1fec71f92291a5e01ca00ec00f087e437428680768037003c0714019801e01da00aceb50e82004e7288ff4801f1154009806d002a003c19683010cbe1eec00c808b003a009c2258025003613bc35f4025972202fc5d58bc900ea452200dc4b7158a2e3435996b28027005400783010026039470b844b08aa0a0c00d80f50301006e007801301ca00bc22a80151c2e00a2009c01d08aa596400c801b004e0064009865b0cbe003c00a816f08aa0074a868571247a0cd423e8283023e0b6200dc01d0cbe004c013865b02de006c75a89cb08f211fc012842107fa3a741fa8e328033007422a904308aa005400e865f13f235b200ac01d002a115422580190506003c0cc806715da2d1c02a904303ce2ffc19587ef02322db200cc4550032) (ReplayFast.packedGroup 5 0x8c0058027071a001c018803b00820b241658047004100ee0058041000e00c4164802305ca0082018c00300990086001803a8017008c0549645004a098400182b505a605b440e9153004e0e041c6838f064e001c018800904ea09dc00f80192922000c010823d001500f601e822f039900f60018c06807701a411e8e28805300a41b6403980063a641178fec806f000c7ea40318006302c0b6882310d6242c01f96371d6a0054009836d06725014a48804303b658e46f8402986722fe200ece1b003a3a62011c00300ad008670d8e991a76395a00ed3f91cad005e02091790ac5000e001800680230b0c025400ba1e60164787400387c6000c15a80a5021e05247e48011002e0b6c16c8c0b01ca045470b838d0702002c1e28009004a53f44ea806304c2208c4108a1f067200344358089005a003c1b687410bf23c4c3f49018801f3bcc8fc900e8017004400583e7001d002e0a480a500060ad40088017003a0b6c072838107ce302ca7e882310d643d452e836f001500762d8965d2cbe3fa47a1800b0dce1d047eb892e802f00440a48fc900060ad4052802b002e0cc452e8f4300160b4c541802b2cb649cc41287ff2305005e052802b00220524001801700f23e5c87990e91e1e00740aa803a803b00ac1698009207a086480b401780be084c0088003021e052411d803b01ca04547298e1705a60e340438009004a27242ae82750e2e00342dc8b7704862f3c3d0801708f648f45dc89d90456205c30e8e11175d005e0d5889f01123c3401c90a080230154001c041000600441f1856280230f8c01580030082004401d823b12b9004601580030082043c1f787b700220b24910401183120422001c041040e082408780110292000c16182c9057200ec0728115071a0b2c015801d00420adc00b8c95209a547c011803d29d600a4505841480530e940528ec1006d008e1a38345128a2174222827301da0a7a010c0671ec5007608a83a5014a043c00883c500be38fc3db89451d723d945fe806b11061fa47a6826f01324c247f192cd244a0082001c041014a052400183e7003a00ec11d82c51f49007600183a50082029408780110292039408a838d225204244d483dd057a008c36a801d2951008e76e8427205d007615b801714160712001c109008200740c18149058a0b3c15e803b01ca322c02080a5021e008c78180c5219a361c001402380820294a8f8edd19023534001902e803b01040d18108801f0f8cb2f400baa0e43ca003c00b15ea00c40448007004e007402881b8800f033c02d802700162594018808900a62ba438e8373001a49d447088a511ca249c45f87a1003a))) (q (ReplayFast.packedGroup 4 0x11fc48b85432a19003e00482d8801b524401e400180125cdc0008005047a3d8a005c2cb033a08bc15f40018012000c00082c9057238aa004c0090082002c1f08011001a02bc00382c9006100360058009004e003c33d804107c20e34003800d023e09d4019400f80160f840048041059600c4003400d80620b2401040098006002416980568013009c004800b00460c9c19680250032501401783e1000e03c4001800f0026008400a922d125e01945e787790dce3aaa004c2b500160f840018025004e0e0401180a905a60c9c196838d071e4494024800700620844411886b002e00248f0827704ea007c33f833906d60db4006847916de1f7c4a2864d1376354442e40178092000c89282110062008400a89cb1046063472c400f81e2011416882510fa1003612081910e82013a005c00d0016000c00780170036015a00bc00b002e0034020802b00060b2c08482cf12e9005e006800b0056005a007c07100150036005802b00460ad4012803b007e00a40048c9125f20ce4a4880030152302c0b6881d22a6209413083351a9e00640068053003a0224032802d0bf23c4c0078741006a013a014c027001600ac00182b50046001ca488e9b006e02a4605816d104600e43a0803b10d60e04014403f80460cb4013403b80460c9c013400b804a) (q (ReplayFast.packedGroup 2 0x340208027071a00240099489024604a416c40138006003c01889cb002600841f280ee8027009c0078381002d003e013838f071a0094001827504ee003ca4481230032000400f804102520c9c8d6400f801e0004002801180120b64020400f8002009c1c7838d00060104193913707d20104007847d247a) (ReplayFast.packedGroup 1 0x528023000e009c001832d00020102001c0090006003c006800500160042006c001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34721 : (runProg 6 (evenMask 217) (s34721,get4 s34721 0) p34721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6449 := (m.poolC false [27, 29] [30] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 57] [30] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h22 h74 h82 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s34721 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,Z7396,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4628,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1893,(R Z5620 u102 102),Z1893,Z1893⟩,⟨(R Z2777 u22 22),Z6700,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3633,(R Z7662 u108 108),(R u1 Z200 1)⟩,⟨(R u88 Z1216 88),Z4900,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5934 u108 108),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u113 Z2955 113),(R Z6830 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3800,(R Z7790 u108 108),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1394,(R (R Z5226 u84 84) u102 102),Z1394,Z1394⟩,⟨Z2364,(R Z6132 u74 74),Z2364,Z2364⟩,⟨Z3106,(R Z6990 u94 94),Z3106,Z3106⟩⟩,⟨⟨Z669,(R Z4202 u84 84),Z669,Z669⟩,⟨Z1606,(R (R Z5359 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2549 49),(R Z6520 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3249 127),(R (R Z7120 u74 74) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,(R Z7573 u108 108),(R u65 Z28 65)⟩,⟨Z961,Z4708,Z961,Z961⟩,⟨Z1934,Z5742,Z1934,Z1934⟩,⟨(R u63 Z2826 63),(R Z6726 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z247,Z3670,(R Z7693 u94 94),Z247⟩,⟨Z1262,(R (R Z5077 u22 22) u86 86),Z1262,Z1262⟩,⟨Z2215,Z5996,Z2215,Z2215⟩,⟨Z2995,Z6859,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z449 65),Z3849,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,(R (R Z5279 u84 84) u102 102),Z1412,Z1412⟩,⟨Z2401,(R Z6168 u74 74),Z2401,Z2401⟩,⟨(R u63 Z3137 63),Z7014,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z712,(R (R Z4284 u22 22) u86 86),Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z6556,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3266 63),(R Z7142 u74 74),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3539,Z7596,(R u65 Z62 65)⟩,⟨(R Z995 u24 24),(R (R Z4784 u22 22) u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u104 Z2007 104),(R Z5807 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6766,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3722,(R (R Z7726 u94 94) u108 108),(R (R Z296 u86 86) u102 102)⟩,⟨Z1298,Z5147,Z1298,Z1298⟩,⟨Z2300,(R Z6032 u74 74),Z2300,Z2300⟩,⟨(R u63 Z3024 63),(R Z6893 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3882,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,(R Z5311 u84 84),Z1470,Z1470⟩,⟨(R u104 Z2495 104),Z6316,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3195,(R (R Z7057 u74 74) u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z739 15),Z4340,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1788 u36 36),(R (R Z5410 u22 22) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2678,Z6595,Z2678,Z2678⟩,⟨(R u127 Z3298 127),(R Z7296 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R Z7633 u94 94),(R u65 Z118 65)⟩,⟨Z1129,Z4822,Z1129,Z1129⟩,⟨Z2095,Z5833,Z2095,Z2095⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6807 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3758,(R Z7754 u108 108),(R u79 Z340 79)⟩,⟨Z1364,Z5192,Z1364,Z1364⟩,⟨Z2339,Z6087,Z2339,Z2339⟩,⟨Z3071,Z6970,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z591 12),Z4044,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨Z1510,(R (R Z5335 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2532 113),(R Z6449 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3226 u94 94),(R Z7103 u74 74),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z760 15),Z4464,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5538,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2731 113),Z6660,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3353,(R Z7350 u94 94),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3454,Z7424,(R u1 Z9 1)⟩,⟨(R u18 Z879 18),Z4644,(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1911,Z5700,Z1911,Z1911⟩,⟨Z2790,Z6708,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z212 1),Z3641,(R Z7678 u108 108),(R u1 Z212 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5061 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z5959 u74 74),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z2965,(R Z6835 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u104 Z394 104),Z3817,(R Z7810 u108 108),(R u104 Z394 104)⟩,⟨Z1399,(R Z5245 u84 84),Z1399,Z1399⟩,⟨(R Z2371 u42 42),(R Z6140 u74 74),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3115,Z6995,Z3115,Z3115⟩⟩,⟨⟨Z679,(R Z4246 u84 84),Z679,Z679⟩,⟨(R Z1630 u24 24),(R (R (R Z5364 u22 22) u86 86) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2569 113),(R Z6531 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3253 127),(R (R Z7125 u74 74) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R (R Z7583 u94 94) u108 108),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),Z4724,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1944,Z5748,Z1944,Z1944⟩,⟨(R u127 Z2841 127),(R Z6732 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z260,Z3683,(R Z7697 u94 94),Z260⟩,⟨Z1274,(R (R Z5083 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2235,Z6008,Z2235,Z2235⟩,⟨Z3002,Z6870,Z3002,Z3002⟩⟩,⟨⟨(R u12 Z460 12),Z3861,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1424,(R (R Z5283 u84 84) u102 102),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6252 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3153 127),(R Z7027 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4298 u22 22) u86 86),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z5392 u22 22) u86 86),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2634 113),Z6564,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3270 63),(R Z7150 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z88,Z3557,Z7611,Z88⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z4788 u22 22) u86 86),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z5811 u102 102),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2886,(R Z6774 u108 108),Z2886,Z2886⟩⟩,⟨⟨Z300,Z3730,(R Z7730 u94 94),Z300⟩,⟨(R u18 Z1305 18),(R Z5161 u102 102),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2312,(R Z6060 u94 94),Z2312,Z2312⟩,⟨(R u63 Z3036 63),(R Z6900 u74 74),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u12 Z567 12),Z3886,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1492,(R (R Z5319 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u49 Z2511 49),Z6340,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3199,(R Z7065 u74 74),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z744 79),Z4364,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1798 100),(R (R Z5414 u22 22) u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2685 100),Z6607,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3317,Z7330,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R Z7639 u94 94),(R u65 Z129 65)⟩,⟨(R Z1151 u24 24),(R Z4870 u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2107 u42 42),Z5856,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2921 49),Z6814,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3762,(R Z7760 u108 108),(R u79 Z346 79)⟩,⟨Z1371,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1371,Z1371⟩,⟨Z2344,Z6095,Z2344,Z2344⟩,⟨Z3086,(R Z6977 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4128 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,(R (R Z5339 u22 22) u86 86),Z1519,Z1519⟩,⟨(R u113 Z2536 113),Z6460,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3232 63),(R (R Z7107 u74 74) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4500,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5554 u102 102),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2739 113),Z6668,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3375,(R Z7357 u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R (R Z7439 u94 94) u108 108),(R u65 Z20 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z4680,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R Z1920 u102 102),(R Z5721 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6715,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3647,Z7682,(R u65 Z226 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5067 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2192,Z5979,Z2192,Z2192⟩,⟨Z2978,Z6840,Z2978,Z2978⟩⟩,⟨⟨Z406,Z3829,(R Z7834 u108 108),Z406⟩,⟨Z1403,(R Z5257 u84 84),Z1403,Z1403⟩,⟨(R u106 Z2380 106),(R (R Z6152 u74 74) u108 108),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3121 u108 108),Z6999,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z690,(R (R Z4259 u22 22) u86 86),Z690,Z690⟩,⟨(R Z1655 u94 94),(R (R Z5369 u22 22) u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2575 113),Z6539,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3257 127),(R Z7131 u74 74),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3512,(R Z7587 u94 94),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z974 18),Z4754,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1977,(R Z5792 u102 102),Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R Z6738 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z270 u22 22),Z3697,(R Z7706 u94 94),(R Z270 u22 22)⟩,⟨Z1286,(R (R Z5087 u22 22) u86 86),Z1286,Z1286⟩,⟨(R Z2240 u108 108),Z6016,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3006,(R Z6877 u108 108),Z3006,Z3006⟩⟩,⟨⟨(R Z484 u42 42),Z3868,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1443 u76 76),(R Z5299 u84 84),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6272,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3164 127),Z7031,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4304 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R (R Z5396 u22 22) u86 86),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨Z2647,Z6579,Z2647,Z2647⟩,⟨(R u63 Z3274 63),(R (R Z7164 u74 74) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,(R Z7624 u108 108),(R u1 Z92 1)⟩,⟨Z1064,(R (R Z4794 u22 22) u86 86),Z1064,Z1064⟩,⟨(R u104 Z2065 104),(R Z5815 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6778,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3737,Z7735,(R u15 Z309 15)⟩,⟨Z1311,Z5166,Z1311,Z1311⟩,⟨Z2318,Z6068,Z2318,Z2318⟩,⟨(R u127 Z3050 127),Z6922,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z3988 u22 22) u86 86),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1496 u94 94),(R (R Z5325 u22 22) u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6412,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3209,(R (R Z7071 u74 74) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z749 79),Z4419,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,(R Z5422 u102 102),Z1808,Z1808⟩,⟨Z2700,Z6616,Z2700,Z2700⟩,⟨Z3322,Z7340,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3614,Z7643,(R u12 Z146 12)⟩,⟨(R u88 Z1158 88),(R Z4875 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2113 106),Z5863,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2930 49),Z6819,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z364,Z3767,Z7764,Z364⟩,⟨Z1381,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1381,Z1381⟩,⟨Z2350,(R Z6108 u74 74),Z2350,Z2350⟩,⟨Z3092,Z6981,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z646 79),Z4168,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5346 u22 22) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z6491,Z2541,Z2541⟩,⟨(R u63 Z3236 63),(R Z7112 u74 74),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4592 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1875,Z5562,Z1875,Z1875⟩,⟨Z2750,(R Z6680 u108 108),Z2750,Z2750⟩,⟨Z3394,(R Z7365 u108 108),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,Z7452,(R u65 Z24 65)⟩,⟨Z937,Z4692,Z937,Z937⟩,⟨Z1930,Z5726,Z1930,Z1930⟩,⟨(R u63 Z2808 63),(R Z6720 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3663,(R Z7688 u94 94),(R u65 Z237 65)⟩,⟨Z1241,(R Z5072 u84 84),Z1241,Z1241⟩,⟨Z2203,(R Z5987 u94 94),Z2203,Z2203⟩,⟨(R Z2990 u42 42),Z6846,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z426 1),Z3842,(R Z7847 u108 108),(R u1 Z426 1)⟩,⟨(R u12 Z1408 12),(R Z5265 u84 84),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u106 Z2387 106),(R Z6160 u74 74),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3125 63),Z7007,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z695,(R (R Z4272 u22 22) u86 86),Z695,Z695⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6549 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3261 127),(R Z7135 u74 74),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3522,(R Z7592 u108 108),(R u1 Z42 1)⟩,⟨(R u18 Z984 18),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R Z2001 u40 40),(R Z5803 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2860,(R Z6745 u74 74),Z2860,Z2860⟩⟩,⟨⟨Z275,Z3704,(R Z7720 u94 94),Z275⟩,⟨(R u18 Z1293 18),Z5111,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u12 Z2252 12),Z6024,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u106 Z3010 106),(R Z6888 u74 74),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z524 15),Z3878,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1447,(R Z5307 u84 84),Z1447,Z1447⟩,⟨Z2477,Z6288,Z2477,Z2477⟩,⟨Z3177,Z7035,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4310 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1783,(R (R Z5406 u22 22) u86 86),Z1783,Z1783⟩,⟨Z2665,Z6587,Z2665,Z2665⟩,⟨(R u127 Z3294 127),(R Z7168 u74 74),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3577,Z7629,(R u1 Z104 1)⟩,⟨(R Z1071 u86 86),(R (R Z4798 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5826,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u88 Z2900 88),(R Z6788 u108 108),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3742,Z7744,(R u79 Z328 79)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),Z5182,(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2328,Z6080,Z2328,Z2328⟩,⟨(R u127 Z3061 127),Z6930,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u12 Z586 12),Z4020,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1503,(R (R Z5329 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u113 Z2528 113),Z6440,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3217,(R Z7097 u74 74),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z754 79),(R Z4436 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1848 100),(R Z5512 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2707 49),Z6624,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3327,(R Z7344 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3618,Z7648,(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1165 88),Z4892,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2167 106),Z5870,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2946 113),Z6826,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3774,(R Z7771 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1389,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1389,Z1389⟩,⟨Z2357,(R Z6123 u74 74),Z2357,Z2357⟩,⟨Z3096,(R Z6986 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z657 79),Z4184,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5351 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6500 u94 94),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3244 63),(R Z7116 u74 74),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4608 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1885,Z5583,Z1885,Z1885⟩,⟨Z2767,Z6691,Z2767,Z2767⟩,⟨Z3405,(R Z7390 u108 108),Z3405,Z3405⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3434,Z7413,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4632,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1894,(R Z5623 u102 102),Z1894,Z1894⟩,⟨(R Z2778 u22 22),Z6703,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3635,Z7663,(R u1 Z201 1)⟩,⟨(R u88 Z1217 88),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5942,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u113 Z2956 113),(R Z6831 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3810,Z7806,(R u88 Z391 88)⟩,⟨Z1395,(R Z5234 u84 84),Z1395,Z1395⟩,⟨Z2368,(R Z6135 u74 74),Z2368,Z2368⟩,⟨Z3108,(R Z6991 u94 94),Z3108,Z3108⟩⟩,⟨⟨Z671,(R Z4206 u84 84),Z671,Z671⟩,⟨(R Z1627 u24 24),(R (R Z5360 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6521 u94 94),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3250 127),(R (R Z7122 u74 74) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,Z7576,(R u65 Z29 65)⟩,⟨(R Z964 u84 84),Z4712,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1941,Z5743,Z1941,Z1941⟩,⟨(R u127 Z2834 127),Z6727,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z249,Z3672,(R Z7694 u94 94),Z249⟩,⟨Z1264,(R (R (R Z5079 u22 22) u86 86) u102 102),Z1264,Z1264⟩,⟨Z2229,Z5999,Z2229,Z2229⟩,⟨(R u106 Z2997 106),Z6860,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z450 65),Z3854,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u12 Z1413 12),(R (R Z5280 u84 84) u102 102),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6236,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3140 63),Z7015,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R (R Z4290 u22 22) u86 86),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2624 113),Z6559,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3267 63),(R Z7144 u74 74),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R Z7600 u108 108),(R u65 Z65 65)⟩,⟨Z1023,(R (R Z4785 u22 22) u86 86),Z1023,Z1023⟩,⟨(R u104 Z2009 104),(R Z5808 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6767,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3725,(R Z7727 u94 94),(R (R Z297 u86 86) u102 102)⟩,⟨(R u18 Z1299 18),(R Z5157 u102 102),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2301,Z6040,Z2301,Z2301⟩,⟨(R u63 Z3025 63),(R (R Z6896 u74 74) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3883,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,(R (R Z5313 u22 22) u86 86),Z1471,Z1471⟩,⟨(R Z2503 u108 108),(R Z6331 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3196,(R Z7058 u74 74),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z741 15),Z4348,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),(R (R Z5411 u22 22) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2679 100),Z6596,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨(R u127 Z3299 127),Z7304,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,(R Z7634 u94 94),(R u65 Z126 65)⟩,⟨Z1141,Z4825,Z1141,Z1141⟩,⟨Z2096,Z5834,Z2096,Z2096⟩,⟨Z2912,Z6808,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z3759,Z7756,(R u79 Z341 79)⟩,⟨Z1366,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1366,Z1366⟩,⟨Z2341,Z6088,Z2341,Z2341⟩,⟨Z3073,(R Z6971 u94 94),Z3073,Z3073⟩⟩,⟨⟨Z618,Z4048,Z618,Z618⟩,⟨Z1512,(R (R Z5336 u22 22) u86 86),Z1512,Z1512⟩,⟨(R u113 Z2533 113),(R Z6452 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3227 u94 94),(R Z7104 u74 74),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z761 15),Z4468,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5540,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2732 113),Z6663,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3357,(R Z7351 u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3455,Z7426,(R u1 Z12 1)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),Z4648,(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z1917,(R Z5717 u102 102),Z1917,Z1917⟩,⟨(R Z2800 u102 102),Z6711,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3642,(R Z7679 u108 108),(R u1 Z213 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5062 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R Z5960 u74 74),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z2966,(R Z6836 u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3823,Z7813,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u12 Z1400 12),(R Z5246 u84 84),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u106 Z2375 106),(R Z6147 u74 74),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3118 u108 108),(R Z6996 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z682,(R (R Z4254 u22 22) u86 86),Z682,Z682⟩,⟨(R Z1631 u24 24),(R (R Z5365 u22 22) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2570 113),(R Z6532 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3254 127),(R (R Z7126 u74 74) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R Z7584 u94 94),Z35⟩,⟨Z969,Z4732,Z969,Z969⟩,⟨(R Z1946 u40 40),Z5749,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z2846 127),(R Z6735 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z262,Z3684,(R (R Z7700 u94 94) u108 108),Z262⟩,⟨Z1282,(R (R Z5084 u22 22) u86 86),Z1282,Z1282⟩,⟨(R Z2236 u108 108),(R Z6011 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u106 Z3003 106),Z6871,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u12 Z470 12),Z3863,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1427,(R (R Z5284 u84 84) u102 102),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6256,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3154 127),(R Z7028 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R Z4300 u22 22) u86 86),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R Z1735 u36 36),(R (R Z5393 u22 22) u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2635 113),Z6567,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3271 63),(R Z7151 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3559,(R Z7618 u108 108),(R u1 Z89 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R (R Z4790 u22 22) u86 86) u102 102),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5812 u102 102),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u104 Z2888 104),Z6775,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z302 15),Z3732,(R Z7731 u94 94),(R u15 Z302 15)⟩,⟨(R u18 Z1306 18),(R Z5162 u102 102),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2313,Z6063,Z2313,Z2313⟩,⟨(R u63 Z3037 63),Z6919,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z3911 u22 22) u86 86),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1493,(R (R Z5321 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u49 Z2514 49),Z6347,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3200,(R Z7067 u74 74),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z746 79),Z4368,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1799 100),(R (R Z5415 u22 22) u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2687 100),(R Z6611 u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3318,Z7331,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3602,(R Z7640 u94 94),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R Z4871 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2108 u42 42),Z5857,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2926 49),Z6816,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z349,Z3763,(R Z7761 u108 108),Z349⟩,⟨Z1375,(R (R (R Z5197 u22 22) u84 84) u86 86),Z1375,Z1375⟩,⟨Z2345,Z6096,Z2345,Z2345⟩,⟨Z3087,Z6978,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z630 15),Z4140,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1521 u22 22),(R (R Z5341 u22 22) u86 86),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2537 113),(R Z6473 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3233 63),(R Z7108 u74 74),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4506,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1871,(R Z5555 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2743 113),(R Z6675 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3378,Z7359,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R Z7441 u94 94),(R u65 Z21 65)⟩,⟨Z917,Z4684,Z917,Z917⟩,⟨(R Z1922 u102 102),(R Z5722 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6716,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,Z7683,(R u65 Z227 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5069 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2193,Z5983,Z2193,Z2193⟩,⟨(R Z2986 u42 42),(R Z6843 u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z3830,(R Z7843 u108 108),(R u1 Z414 1)⟩,⟨(R u12 Z1404 12),(R (R Z5259 u84 84) u102 102),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u106 Z2381 106),(R Z6155 u74 74),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3122 u108 108),Z7000,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z691,(R (R Z4262 u22 22) u86 86),Z691,Z691⟩,⟨Z1659,(R (R Z5370 u22 22) u86 86),Z1659,Z1659⟩,⟨(R Z2593 u82 82),Z6540,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3258 127),(R (R Z7132 u74 74) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,Z7588,(R u1 Z39 1)⟩,⟨Z978,Z4757,Z978,Z978⟩,⟨Z1989,(R Z5794 u102 102),Z1989,Z1989⟩,⟨(R u127 Z2852 127),(R Z6740 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z271 u22 22),Z3699,(R Z7708 u94 94),(R Z271 u22 22)⟩,⟨Z1287,(R Z5106 u102 102),Z1287,Z1287⟩,⟨Z2241,Z6019,Z2241,Z2241⟩,⟨(R u106 Z3007 106),Z6878,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z512,Z3873,Z512,Z512⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5301 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2454,(R Z6276 u108 108),Z2454,Z2454⟩,⟨(R u127 Z3165 127),Z7032,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4306 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R Z5403 u22 22) u86 86),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2652,Z6580,Z2652,Z2652⟩,⟨(R u127 Z3291 127),(R (R Z7165 u74 74) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R Z7625 u108 108),(R u1 Z100 1)⟩,⟨Z1065,(R (R Z4795 u22 22) u86 86),Z1065,Z1065⟩,⟨(R u104 Z2066 104),(R Z5816 u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 Z2897 104),Z6781,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z315 15),Z3738,Z7739,(R u15 Z315 15)⟩,⟨Z1318,Z5168,Z1318,Z1318⟩,⟨Z2319,Z6071,Z2319,Z2319⟩,⟨(R u127 Z3051 127),Z6924,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u12 Z580 12),Z3992,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1497 u94 94),(R (R Z5326 u22 22) u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2525 113),Z6416,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3211,(R Z7081 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z750 79),Z4420,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,(R Z5445 u102 102),Z1817,Z1817⟩,⟨(R u49 Z2701 49),Z6619,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3324,Z7341,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3615,Z7644,(R u12 Z152 12)⟩,⟨(R u88 Z1159 88),Z4877,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2115 106),Z5864,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2932 49),Z6821,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3769,Z7766,(R Z374 u24 24)⟩,⟨Z1382,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1382,Z1382⟩,⟨Z2351,(R Z6112 u74 74),Z2351,Z2351⟩,⟨Z3093,(R Z6982 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),Z4172,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5348 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6495 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3237 63),(R (R Z7113 u74 74) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4600 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1879,Z5565,Z1879,Z1879⟩,⟨Z2753,(R Z6683 u108 108),Z2753,Z2753⟩,⟨Z3395,Z7371,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R Z7480 u108 108),(R u65 Z25 65)⟩,⟨(R Z940 u17 17),Z4696,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1931,Z5739,Z1931,Z1931⟩,⟨(R u63 Z2811 63),Z6721,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3665,(R Z7689 u94 94),(R u65 Z238 65)⟩,⟨Z1242,(R (R Z5073 u22 22) u86 86),Z1242,Z1242⟩,⟨Z2204,Z5991,Z2204,Z2204⟩,⟨(R Z2991 u42 42),Z6847,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z429,Z3843,(R Z7848 u108 108),Z429⟩,⟨Z1409,(R Z5266 u84 84),Z1409,Z1409⟩,⟨Z2390,(R Z6163 u74 74),Z2390,Z2390⟩,⟨(R u63 Z3127 63),Z7010,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z696,(R (R (R Z4278 u22 22) u86 86) u102 102),Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5384 u22 22) u86 86) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6551 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3262 127),(R Z7136 u74 74),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3524,Z7593,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z985 18),(R (R Z4775 u84 84) u102 102),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z2002 u40 40),(R Z5804 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2870,(R Z6746 u74 74),Z2870,Z2870⟩⟩,⟨⟨Z284,Z3706,(R (R Z7723 u94 94) u108 108),Z284⟩,⟨Z1294,Z5114,Z1294,Z1294⟩,⟨(R u12 Z2261 12),Z6027,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u106 Z3011 106),(R Z6889 u74 74),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z531 15),Z3879,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,(R Z5308 u84 84),Z1452,Z1452⟩,⟨(R Z2478 u40 40),Z6292,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3182,Z7036,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4312 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1785,(R (R Z5407 u22 22) u86 86),Z1785,Z1785⟩,⟨(R Z2668 u36 36),Z6588,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u127 Z3295 127),(R Z7170 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,Z7630,(R u65 Z115 65)⟩,⟨(R Z1072 u86 86),(R Z4817 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2076 104),Z5828,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6789,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3746,Z7745,(R u79 Z331 79)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),Z5183,(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2329,(R Z6081 u108 108),Z2329,Z2329⟩,⟨(R u127 Z3062 127),Z6936,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u12 Z587 12),Z4028,(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1504,(R (R (R Z5331 u22 22) u86 86) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2529 113),Z6445,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3220,(R Z7098 u74 74),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z755 79),Z4456,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5519,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u49 Z2717 49),Z6627,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3328,(R Z7345 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z194,Z3619,Z7649,Z194⟩,⟨Z1167,Z4894,Z1167,Z1167⟩,⟨(R u106 Z2168 106),Z5871,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2947 113),Z6827,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3793,Z7774,(R (R Z378 u24 24) u40 40)⟩,⟨Z1390,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1390,Z1390⟩,⟨Z2358,(R Z6124 u74 74),Z2358,Z2358⟩,⟨Z3097,(R (R Z6987 u94 94) u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z658 79),Z4188,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5352 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6503 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3245 63),(R Z7117 u74 74),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4612 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1886,(R Z5599 u102 102),Z1886,Z1886⟩,⟨Z2774,Z6692,Z2774,Z2774⟩,⟨Z3412,(R Z7391 u108 108),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,Z7422,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4636,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1896,(R Z5675 u102 102),Z1896,Z1896⟩,⟨(R Z2779 u22 22),Z6704,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z206 1),Z3637,Z7665,(R u1 Z206 1)⟩,⟨(R u88 Z1218 88),(R Z5059 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5955,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u113 Z2958 113),(R Z6833 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3813,(R Z7808 u108 108),(R u104 Z392 104)⟩,⟨Z1396,(R Z5236 u84 84),Z1396,Z1396⟩,⟨(R Z2369 u42 42),(R Z6136 u74 74),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3110,Z6992,Z3110,Z3110⟩⟩,⟨⟨Z676,(R Z4222 u84 84),Z676,Z676⟩,⟨(R Z1628 u24 24),(R (R Z5361 u22 22) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6524 u94 94),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3251 127),(R (R (R Z7123 u74 74) u94 94) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,Z7577,(R u65 Z30 65)⟩,⟨(R Z965 u84 84),Z4714,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1942,Z5746,Z1942,Z1942⟩,⟨(R u127 Z2837 127),Z6728,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z251,Z3680,(R Z7695 u94 94),Z251⟩,⟨Z1265,(R (R Z5080 u22 22) u86 86),Z1265,Z1265⟩,⟨Z2230,Z6000,Z2230,Z2230⟩,⟨Z2998,Z6861,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z452 65),Z3858,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u12 Z1414 12),(R (R Z5281 u84 84) u102 102),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6244,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3151 127),Z7024,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4292 u22 22) u86 86),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1712,(R (R (R Z5389 u22 22) u86 86) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2632 113),Z6560,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3268 63),(R Z7148 u74 74),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,Z7604,(R u65 Z68 65)⟩,⟨Z1037,(R (R Z4786 u22 22) u86 86),Z1037,Z1037⟩,⟨(R u104 Z2013 104),(R Z5809 u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6768 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3726,(R Z7728 u94 94),(R (R Z298 u86 86) u102 102)⟩,⟨(R u18 Z1302 18),(R Z5159 u102 102),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2303,Z6043,Z2303,Z2303⟩,⟨(R u63 Z3030 63),(R Z6898 u74 74),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z557 79),Z3884,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,(R (R Z5314 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u49 Z2509 49),Z6336,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3197,(R Z7060 u74 74),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z742 79),Z4352,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1791,(R (R Z5412 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u100 Z2681 100),Z6599,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨(R u127 Z3300 127),(R Z7321 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3594,(R Z7637 u94 94),(R u65 Z127 65)⟩,⟨Z1142,Z4855,Z1142,Z1142⟩,⟨(R Z2104 u42 42),Z5853,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2917 49),Z6809,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3760,Z7757,(R u79 Z343 79)⟩,⟨Z1369,(R (R (R Z5194 u22 22) u84 84) u86 86),Z1369,Z1369⟩,⟨Z2342,Z6091,Z2342,Z2342⟩,⟨Z3079,Z6972,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4126 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1513,(R (R Z5337 u22 22) u86 86),Z1513,Z1513⟩,⟨(R u113 Z2534 113),Z6453,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3228 u94 94),(R Z7105 u74 74),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z762 15),Z4470,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1860 100),(R Z5551 u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2733 113),Z6664,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3372,(R Z7352 u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3456,(R Z7429 u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z4676,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1918 u102 102),(R Z5719 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2801 u86 86),Z6712,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,(R Z7680 u108 108),(R u65 Z221 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5064 u84 84) u102 102),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2189,Z5967,Z2189,Z2189⟩,⟨Z2972,(R Z6837 u94 94),Z2972,Z2972⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3826,Z7815,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1401,(R Z5247 u84 84),Z1401,Z1401⟩,⟨Z2377,(R Z6148 u74 74),Z2377,Z2377⟩,⟨Z3119,Z6997,Z3119,Z3119⟩⟩,⟨⟨Z688,(R (R Z4256 u22 22) u86 86),Z688,Z688⟩,⟨(R u88 Z1649 88),(R (R Z5367 u22 22) u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2572 113),Z6535,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3255 127),(R (R Z7127 u74 74) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R Z7585 u94 94),(R u1 Z36 1)⟩,⟨(R u18 Z972 18),(R Z4751 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1948 u40 40),(R Z5790 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2847 127),(R Z6736 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3686,(R Z7701 u94 94),(R Z268 u22 22)⟩,⟨Z1283,(R (R Z5085 u22 22) u86 86),Z1283,Z1283⟩,⟨(R Z2237 u108 108),(R Z6012 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3004,(R Z6875 u108 108),Z3004,Z3004⟩⟩,⟨⟨(R u12 Z471 12),Z3864,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1433,(R Z5288 u84 84),Z1433,Z1433⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6260,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3162 127),(R Z7029 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z4302 u22 22) u86 86),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5394 u22 22) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2636 113),Z6568,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3272 63),(R Z7160 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3560,Z7620,(R u1 Z90 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z4791 u22 22) u86 86),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5813 u102 102),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u88 Z2889 88),Z6776,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z305 15),Z3733,(R Z7732 u94 94),(R u15 Z305 15)⟩,⟨Z1307,(R Z5163 u102 102),Z1307,Z1307⟩,⟨Z2316,Z6064,Z2316,Z2316⟩,⟨(R u127 Z3045 127),Z6920,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u12 Z576 12),Z3980,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R Z1494 u94 94),(R (R Z5323 u22 22) u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2515 49),(R Z6405 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3201,(R Z7069 u74 74),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z747 79),(R Z4388 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1800 100),(R (R Z5416 u22 22) u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2690 100),(R Z6612 u108 108),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3319,Z7333,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3603,(R Z7641 u94 94),Z139⟩,⟨(R Z1154 u24 24),(R Z4872 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2110 106),Z5859,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2927 49),Z6817,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z353,Z3764,(R Z7762 u108 108),Z353⟩,⟨Z1376,(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),Z1376,Z1376⟩,⟨Z2347,Z6099,Z2347,Z2347⟩,⟨Z3088,Z6979,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z634 15),(R Z4156 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1522 u22 22),(R (R (R Z5343 u22 22) u86 86) u102 102),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2538 113),(R Z6474 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3234 63),(R Z7109 u74 74),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4508,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1873,(R Z5556 u102 102),Z1873,Z1873⟩,⟨(R u113 Z2744 113),(R Z6676 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3380,Z7360,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R Z7448 u108 108),(R u65 Z22 65)⟩,⟨Z922,Z4686,Z922,Z922⟩,⟨Z1923,(R Z5723 u102 102),Z1923,Z1923⟩,⟨(R (R Z2805 u86 86) u102 102),Z6718,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,Z7685,(R u65 Z232 65)⟩,⟨Z1235,(R Z5070 u84 84),Z1235,Z1235⟩,⟨Z2198,Z5984,Z2198,Z2198⟩,⟨(R Z2988 u42 42),Z6844,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z3831,(R Z7844 u108 108),(R u1 Z415 1)⟩,⟨Z1405,(R Z5262 u84 84),Z1405,Z1405⟩,⟨Z2384,(R Z6156 u74 74),Z2384,Z2384⟩,⟨(R Z3123 u108 108),Z7001,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z693,(R (R Z4266 u22 22) u86 86),Z693,Z693⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5371 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2594,Z6547,Z2594,Z2594⟩,⟨(R u127 Z3259 127),(R Z7133 u74 74),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,Z7589,(R u1 Z40 1)⟩,⟨Z979,(R Z4759 u102 102),Z979,Z979⟩,⟨Z1990,(R Z5795 u102 102),Z1990,Z1990⟩,⟨Z2855,(R (R Z6743 u74 74) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R Z272 u22 22),Z3701,(R Z7709 u94 94),(R Z272 u22 22)⟩,⟨Z1288,Z5107,Z1288,Z1288⟩,⟨Z2248,Z6020,Z2248,Z2248⟩,⟨(R u106 Z3008 106),Z6881,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3874,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5302 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2475 u40 40),Z6280,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3166 127),Z7033,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4307 u22 22) u86 86),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1765,(R (R Z5404 u22 22) u86 86),Z1765,Z1765⟩,⟨Z2654,(R Z6583 u108 108),Z2654,Z2654⟩,⟨(R u127 Z3292 127),(R (R Z7166 u74 74) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,(R Z7626 u108 108),(R u1 Z101 1)⟩,⟨Z1069,(R (R Z4796 u22 22) u86 86),Z1069,Z1069⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5823,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u88 Z2898 88),(R Z6782 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z318 15),Z3739,Z7742,(R u15 Z318 15)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5178,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2326,Z6072,Z2326,Z2326⟩,⟨(R u127 Z3056 127),(R Z6927 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u12 Z581 12),Z4000,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1499,(R (R Z5327 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2526 113),(R Z6432 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3214,(R Z7095 u74 74),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z751 79),Z4422,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5486,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2705 49),Z6620,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3325,Z7342,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3616,Z7646,(R u12 Z158 12)⟩,⟨(R u88 Z1161 88),Z4879,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2116 106),Z5865,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2940 113),(R Z6824 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3771,Z7767,(R Z375 u40 40)⟩,⟨Z1383,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1383,Z1383⟩,⟨Z2352,(R Z6119 u74 74),Z2352,Z2352⟩,⟨Z3094,(R Z6983 u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z648 79),Z4176,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5349 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6496 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3238 63),(R Z7114 u74 74),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4604 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1880,Z5573,Z1880,Z1880⟩,⟨Z2755,(R Z6684 u108 108),Z2755,Z2755⟩,⟨Z3397,(R Z7383 u108 108),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R Z7567 u94 94),(R u65 Z26 65)⟩,⟨(R Z941 u17 17),Z4700,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1932,Z5740,Z1932,Z1932⟩,⟨(R u63 Z2814 63),Z6722,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3666,(R Z7691 u94 94),(R u65 Z239 65)⟩,⟨(R Z1259 u17 17),(R (R Z5074 u22 22) u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2212,Z5992,Z2212,Z2212⟩,⟨Z2992,Z6857,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),Z3847,Z7849,(R u65 Z446 65)⟩,⟨(R u12 Z1410 12),(R Z5267 u84 84),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u106 Z2393 106),(R Z6164 u74 74),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3128 63),(R Z7011 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z697,(R (R (R Z4280 u22 22) u86 86) u102 102),Z697,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6552 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3263 127),(R (R Z7140 u74 74) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,Z7594,(R u1 Z44 1)⟩,⟨(R u18 Z986 18),(R Z4780 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R u104 Z2004 104),(R Z5805 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2880 u40 40),(R Z6747 u74 74),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z294 u86 86),Z3716,(R (R Z7724 u94 94) u108 108),(R Z294 u86 86)⟩,⟨(R u18 Z1296 18),(R Z5139 u102 102),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6028,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3013,(R (R Z6890 u74 74) u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z550 79),Z3880,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1456,(R Z5309 u84 84),Z1456,Z1456⟩,⟨(R Z2479 u40 40),Z6311,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3191,(R Z7055 u74 74),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z735 15),Z4320,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1786 u36 36),(R (R Z5408 u22 22) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2670 u36 36),Z6591,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u127 Z3296 127),(R Z7171 u74 74),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,Z7631,(R u65 Z116 65)⟩,⟨(R Z1074 u86 86),Z4820,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5829,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u88 Z2903 88),Z6790,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z334 79),Z3747,Z7746,(R u79 Z334 79)⟩,⟨Z1341,Z5188,Z1341,Z1341⟩,⟨Z2330,(R Z6083 u108 108),Z2330,Z2330⟩,⟨(R u127 Z3063 127),(R Z6960 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u12 Z588 12),Z4032,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1506,(R (R Z5332 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u113 Z2530 113),Z6446,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3224,(R Z7101 u74 74),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z757 79),Z4460,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5520,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u49 Z2719 49),(R Z6655 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3351,(R (R Z7348 u94 94) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3620,Z7650,(R u1 Z195 1)⟩,⟨Z1174,Z4897,Z1174,Z1174⟩,⟨(R u106 Z2170 106),(R Z5882 u74 74),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2952 113),Z6828,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3794,(R Z7788 u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨Z1392,(R Z5222 u84 84),Z1392,Z1392⟩,⟨Z2362,(R (R Z6128 u74 74) u94 94),Z2362,Z2362⟩,⟨Z3099,(R Z6988 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6504 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3247 63),(R (R Z7118 u74 74) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4616 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1891,Z5606,Z1891,Z1891⟩,⟨(R Z2775 u22 22),Z6695,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3417,Z7392,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3452,(R Z7423 u94 94),(R u1 Z8 1)⟩,⟨(R u18 Z878 18),Z4640,(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1897,(R Z5678 u102 102),Z1897,Z1897⟩,⟨Z2781,Z6707,Z2781,Z2781⟩⟩,⟨⟨(R u1 Z211 1),Z3639,(R Z7673 u108 108),(R u1 Z211 1)⟩,⟨(R u88 Z1228 88),(R Z5060 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5956,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨Z2961,(R (R Z6834 u94 94) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u88 Z393 88),Z3816,(R Z7809 u108 108),(R u88 Z393 88)⟩,⟨(R u12 Z1397 12),(R (R Z5238 u84 84) u102 102),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R Z2370 u42 42),(R Z6139 u74 74),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3112,Z6993,Z3112,Z3112⟩⟩,⟨⟨Z677,(R Z4230 u84 84),Z677,Z677⟩,⟨Z1629,(R (R Z5362 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2568 113),(R Z6529 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3252 127),(R (R Z7124 u74 74) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R Z7578 u94 94),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),Z4716,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1943,Z5747,Z1943,Z1943⟩,⟨(R u127 Z2840 127),Z6729,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z256,Z3682,(R Z7696 u94 94),Z256⟩,⟨Z1268,(R (R Z5082 u22 22) u86 86),Z1268,Z1268⟩,⟨Z2231,Z6007,Z2231,Z2231⟩,⟨(R u106 Z3001 106),Z6862,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z455 u74 74),Z3860,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1421,(R (R Z5282 u84 84) u102 102),Z1421,Z1421⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6248,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3152 127),Z7025,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z4294 u22 22) u86 86),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z5391 u22 22) u86 86),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2633 113),Z6563,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3269 63),(R Z7149 u74 74),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3553,Z7609,(R (R Z87 u74 74) u82 82)⟩,⟨Z1038,(R (R Z4787 u22 22) u86 86),Z1038,Z1038⟩,⟨Z2029,(R Z5810 u102 102),Z2029,Z2029⟩,⟨(R (R Z2885 u24 24) u40 40),Z6769,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3729,(R Z7729 u94 94),(R (R Z299 u86 86) u102 102)⟩,⟨(R u18 Z1303 18),(R Z5160 u102 102),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2304,Z6055,Z2304,Z2304⟩,⟨(R u63 Z3031 63),(R Z6899 u74 74),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z562 u76 76),Z3885,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1491,(R (R (R Z5318 u22 22) u86 86) u102 102),Z1491,Z1491⟩,⟨(R u49 Z2510 49),Z6339,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3198,(R (R Z7063 u74 74) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z743 79),Z4356,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1796 100),(R (R Z5413 u22 22) u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2684,Z6600,Z2684,Z2684⟩,⟨Z3316,Z7322,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,(R (R Z7638 u94 94) u108 108),(R u65 Z128 65)⟩,⟨Z1145,Z4857,Z1145,Z1145⟩,⟨(R Z2105 u42 42),Z5855,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2920 49),Z6812,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3761,(R Z7759 u108 108),(R u79 Z344 79)⟩,⟨Z1370,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1370,Z1370⟩,⟨Z2343,Z6092,Z2343,Z2343⟩,⟨Z3085,Z6974,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4127 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,(R (R Z5338 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u113 Z2535 113),Z6456,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3229 u94 94),(R Z7106 u74 74),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4496,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5553 u102 102),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2738 113),Z6667,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3373,Z7356,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R Z7434 u94 94),(R u65 Z19 65)⟩,⟨(R u18 (R Z888 u17 17) 18),Z4678,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1919 u102 102),(R Z5720 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6713 u74 74),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3645,(R Z7681 u108 108),(R u65 Z225 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5065 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2191,Z5968,Z2191,Z2191⟩,⟨Z2976,(R Z6838 u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3828,Z7817,(R u104 (R u88 Z399 88) 104)⟩,⟨(R u12 Z1402 12),(R Z5254 u84 84),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2378,(R (R Z6151 u74 74) u108 108),Z2378,Z2378⟩,⟨(R Z3120 u108 108),Z6998,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z689,(R (R Z4258 u22 22) u86 86),Z689,Z689⟩,⟨(R u88 Z1650 88),(R (R Z5368 u22 22) u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2573 113),Z6536,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3256 127),(R Z7129 u74 74),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3506,(R Z7586 u94 94),(R u1 Z37 1)⟩,⟨(R u18 Z973 18),(R (R Z4752 u22 22) u86 86),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z1950 u40 40),(R Z5791 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2849 127),(R (R Z6737 u74 74) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z269,Z3688,(R Z7702 u94 94),Z269⟩,⟨Z1285,(R (R Z5086 u22 22) u86 86),Z1285,Z1285⟩,⟨(R Z2238 u108 108),Z6015,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u106 Z3005 106),(R Z6876 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u12 Z473 12),Z3866,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5291 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6264,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3163 127),(R Z7030 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4303 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1737 u42 42),(R (R Z5395 u22 22) u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2645,Z6571,Z2645,Z2645⟩,⟨(R u63 Z3273 63),(R (R Z7163 u74 74) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3561,(R Z7623 u108 108),(R u1 Z91 1)⟩,⟨Z1063,(R (R Z4793 u22 22) u86 86),Z1063,Z1063⟩,⟨(R u104 Z2064 104),(R Z5814 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u88 Z2892 88),Z6777,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3735,Z7733,(R u15 Z308 15)⟩,⟨(R u18 Z1308 18),(R Z5164 u102 102),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2317,Z6067,Z2317,Z2317⟩,⟨(R u127 Z3049 127),(R Z6921 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u12 Z578 12),(R (R Z3986 u22 22) u86 86),(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R Z1495 u94 94),(R (R Z5324 u22 22) u86 86),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2518 49),Z6409,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3208,(R Z7070 u74 74),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z748 79),Z4400,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1801 100),(R (R Z5417 u22 22) u86 86),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2695 u84 84),Z6615,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3320,(R Z7338 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z141,Z3613,(R Z7642 u94 94),Z141⟩,⟨(R u88 Z1156 88),(R Z4874 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2112 106),Z5860,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2929 49),(R Z6818 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z354,Z3765,Z7763,Z354⟩,⟨Z1377,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1377,Z1377⟩,⟨Z2348,(R Z6107 u74 74),Z2348,Z2348⟩,⟨Z3091,Z6980,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z645 79),Z4160,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1526 u22 22),(R (R Z5344 u22 22) u86 86),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2540 113),(R Z6476 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3235 63),(R Z7110 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4548,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1874,(R Z5558 u102 102),Z1874,Z1874⟩,⟨(R u113 Z2745 113),(R Z6679 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3392,Z7361,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,Z7450,(R u65 Z23 65)⟩,⟨Z924,Z4688,Z924,Z924⟩,⟨Z1929,(R Z5724 u102 102),Z1929,Z1929⟩,⟨Z2806,Z6719,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),Z3661,Z7687,(R u65 Z233 65)⟩,⟨Z1236,(R Z5071 u84 84),Z1236,Z1236⟩,⟨Z2199,(R Z5985 u94 94),Z2199,Z2199⟩,⟨(R Z2989 u42 42),Z6845,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z424 1),Z3832,(R Z7846 u108 108),(R u1 Z424 1)⟩,⟨(R u12 Z1406 12),(R Z5264 u84 84),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u106 Z2386 106),(R Z6159 u74 74),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3124,(R Z7004 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z694,(R (R Z4270 u22 22) u86 86),Z694,Z694⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5372 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6548,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3260 127),(R Z7134 u74 74),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3521,Z7591,(R u18 (R u1 Z41 1) 18)⟩,⟨Z980,Z4764,Z980,Z980⟩,⟨(R Z1999 u40 40),(R Z5802 u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2859,(R Z6744 u74 74),Z2859,Z2859⟩⟩,⟨⟨(R Z273 u22 22),Z3703,(R Z7710 u94 94),(R Z273 u22 22)⟩,⟨(R u18 Z1290 18),Z5110,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u12 Z2249 12),Z6023,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3009,Z6882,Z3009,Z3009⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3875,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5306 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2476 u40 40),Z6283,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3175,Z7034,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4308 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1782,(R (R Z5405 u22 22) u86 86),Z1782,Z1782⟩,⟨Z2658,(R Z6584 u108 108),Z2658,Z2658⟩,⟨(R u127 Z3293 127),(R Z7167 u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,Z7628,(R u1 Z103 1)⟩,⟨(R Z1070 u86 86),(R (R Z4797 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5824,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u104 Z2899 104),Z6783,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3741,(R Z7743 u108 108),(R u15 Z320 15)⟩,⟨(R (R Z1338 u74 74) u82 82),Z5179,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2327,Z6079,Z2327,Z2327⟩,⟨(R u127 Z3057 127),Z6929,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4016 u102 102),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1501,(R (R Z5328 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u113 Z2527 113),Z6436,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3215,(R (R Z7096 u74 74) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z753 79),Z4428,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1847 100),Z5510,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2706 49),Z6623,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3326,(R Z7343 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3617,(R Z7647 u108 108),(R Z164 u36 36)⟩,⟨(R u88 Z1162 88),Z4890,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2135,Z5869,Z2135,Z2135⟩,⟨(R u113 Z2943 113),Z6825,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3773,Z7768,(R (R Z376 u24 24) u40 40)⟩,⟨Z1388,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1388,Z1388⟩,⟨Z2356,(R Z6120 u74 74),Z2356,Z2356⟩,⟨Z3095,(R Z6984 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z656 79),Z4180,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5350 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6499 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3241 63),(R Z7115 u74 74),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4606 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1881,Z5577,Z1881,Z1881⟩,⟨Z2761,(R Z6688 u108 108),Z2761,Z2761⟩,⟨Z3399,(R Z7389 u108 108),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,Z7568,(R u65 Z27 65)⟩,⟨Z960,Z4704,Z960,Z960⟩,⟨Z1933,Z5741,Z1933,Z1933⟩,⟨(R u63 Z2815 63),Z6723,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z244,Z3668,(R (R Z7692 u94 94) u108 108),Z244⟩,⟨(R Z1260 u17 17),(R (R Z5075 u22 22) u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2214,Z5995,Z2214,Z2214⟩,⟨(R u106 Z2994 106),(R Z6858 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z447 65),Z3848,Z7852,(R u65 Z447 65)⟩,⟨(R u12 Z1411 12),(R (R Z5277 u84 84) u102 102),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R Z2398 u102 102),(R Z6166 u74 74),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3136 63),Z7012,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z706,(R (R Z4282 u22 22) u86 86),Z706,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5386 u22 22) u86 86) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),Z6555,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3265 63),(R Z7141 u74 74),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3536,Z7595,(R u18 (R u1 Z45 1) 18)⟩,⟨Z990,(R Z4783 u84 84),Z990,Z990⟩,⟨(R u104 Z2006 104),(R Z5806 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2881 u24 24),Z6764,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z295 u102 102),Z3719,(R (R Z7725 u94 94) u108 108),(R Z295 u102 102)⟩,⟨(R u18 Z1297 18),Z5144,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2295,(R Z6031 u74 74),Z2295,Z2295⟩,⟨Z3018,(R Z6891 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z551 79),Z3881,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1465,(R Z5310 u84 84),Z1465,Z1465⟩,⟨(R u104 Z2494 104),Z6315,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3194,(R Z7056 u74 74),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z738 15),(R Z4336 u102 102),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1787 u36 36),(R (R Z5409 u22 22) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2671 u36 36),Z6592,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨(R u127 Z3297 127),(R Z7172 u74 74),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,Z7632,(R u65 Z117 65)⟩,⟨Z1075,Z4821,Z1075,Z1075⟩,⟨Z2083,Z5831,Z2083,Z2083⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6806,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3756,Z7747,(R u79 Z335 79)⟩,⟨Z1362,Z5189,Z1362,Z1362⟩,⟨Z2338,(R Z6084 u108 108),Z2338,Z2338⟩,⟨Z3068,Z6961,Z3068,Z3068⟩⟩,⟨⟨(R u12 Z590 12),Z4036,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1507,(R (R Z5334 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u113 Z2531 113),Z6447,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3225 u94 94),(R (R Z7102 u74 74) u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4462,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u100 Z1854 100),(R Z5533 u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2727 113),(R Z6656 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3352,(R Z7349 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3632,(R Z7655 u108 108),(R u1 Z199 1)⟩,⟨Z1181,Z4899,Z1181,Z1181⟩,⟨(R u106 Z2179 106),Z5890,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u113 Z2953 113),(R Z6829 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3799,(R Z7789 u108 108),(R u88 Z382 88)⟩,⟨Z1393,(R Z5224 u84 84),Z1393,Z1393⟩,⟨Z2363,(R Z6131 u74 74),Z2363,Z2363⟩,⟨Z3101,(R Z6989 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5355 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z6516 u94 94) u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3248 127),(R (R Z7119 u74 74) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z810 u76 76),(R Z4620 u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1892,Z5607,Z1892,Z1892⟩,⟨(R Z2776 u22 22),Z6696,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3418,Z7395,Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34721 ok34721)
