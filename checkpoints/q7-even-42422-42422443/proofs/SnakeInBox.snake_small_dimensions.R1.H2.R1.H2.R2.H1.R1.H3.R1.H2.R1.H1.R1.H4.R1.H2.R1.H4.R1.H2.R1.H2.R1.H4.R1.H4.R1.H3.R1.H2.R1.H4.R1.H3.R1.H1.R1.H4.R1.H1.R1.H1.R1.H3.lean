import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s38934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105535) (lf 8117315066942334484492) (lf 57349)) (node (lf 188431) (lf 138549404860456) (lf 1062977062656868440) (lf 188431)) (node (lf 33539064504349) (lf 7896125283639350624284) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 122605478903828) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3375389) (lf 990873288056471572) (lf 13624254603)) (node (lf 1035927981061849222) (lf 684626310882066448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 8855247898978539700270) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 1099000915765919782) (lf 16846250187) (lf 16846250187))) (node (node (lf 5570453523) (lf 3342667) (lf 765703200144965670) (lf 5570453523)) (node (lf 92487031301390908245950482) (lf 8855355968876922372112) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 925769) (lf 927843783054786618) (lf 925769) (lf 925769)) (node (lf 16577880243) (lf 127558314950744) (lf 16577880243) (lf 16577880243))) (node (node (lf 48932092846089) (lf 3506557) (lf 9003056040948131495986) (lf 48932092846089)) (node (lf 9076653869361651925158) (lf 1134990677303164952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765561280206010400794) (lf 9150566958536455831630) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 141303956283625) (lf 1044928579017981960) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1204363) (lf 8658034801) (lf 1044912086343712780) (lf 1204363)) (node (lf 8191210140627507527822) (lf 837769597188259894) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1581247) (lf 9298275991627431346204) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 1062972117538930708) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797112474236461060) (lf 3424553) (lf 801731996492808228) (lf 9887797112474236461060)) (node (lf 58827831894059) (lf 7895909104260166680592) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173398212746) (lf 7527109350565335220276) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 15906726093) (lf 1004423675128807474) (lf 15906726093) (lf 15906726093))) (node (node (lf 83417800140907063963435012) (lf 3244381) (lf 8707691956389057855526) (lf 83417800140907063963435012)) (node (lf 31339638579237) (lf 7084252369413516525592) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569875) (lf 7600977398250670227520) (lf 14698569875) (lf 14698569875)) (node (lf 16712114419) (lf 666609712007053320) (lf 16712114419) (lf 16712114419))) (node (node (lf 1946378251) (lf 734172510832263184) (lf 8707773031077955321912) (lf 1946378251)) (node (lf 35737953542169) (lf 9298275989428408090648) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241869853) (lf 122605478772744) (lf 6241869853) (lf 6241869853)) (node (lf 8255135803) (lf 1062950674377408520) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 1062930883167944724) (lf 4764803079)) (node (lf 12953329809) (lf 918839888039215168) (lf 12953329809) (lf 12953329809)) (node (lf 1876173) (lf 1116992771199516712) (lf 1876173) (lf 1876173)) (node (lf 66528037642341) (lf 122609640030244) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13758603405) (lf 3375413) (lf 1044932977064558628) (lf 13758603405)) (node (lf 1433647) (lf 6715425569931664982032) (lf 1433647) (lf 1433647)) (node (lf 121509793849485) (lf 9298077846437966217268) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194343) (lf 12818513980) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268876933) (lf 3309929) (lf 1098969576328855590) (lf 10268876933)) (node (lf 64325524299813) (lf 1134990677302902808) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587159) (lf 1135019264605519944) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147495) (lf 909808493555515400) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 810737553325326360) (lf 1044943972181000252) (lf 15944730714125)) (node (lf 136902151184565) (lf 6715425576528734748700) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980353181) (lf 5906096136) (lf 16980353181) (lf 16980353181)) (node (lf 70926889492541) (lf 111056580591624) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 40134926016521) (lf 3244301) (lf 801722103438393364) (lf 40134926016521)) (node (lf 10773348927598900822020) (lf 963882481382768716) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127007486173319) (lf 119852807815208) (lf 127007486173319) (lf 127007486173319)) (node (lf 131957033582820) (lf 105014501015590) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7600842263877932630150) (lf 3408193) (lf 129749620326436) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 864770298124697616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770998050958) (lf 918834384642572342) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194345) (lf 1004423676739420234) (lf 16175194345) (lf 16175194345))) (node (node (lf 10268893331) (lf 3228021) (lf 1044928579018358826) (lf 10268893331)) (node (lf 31339772796967) (lf 837753098406936600) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401625) (lf 7896134317226884448332) (lf 5973401625) (lf 5973401625)) (node (lf 2039929) (lf 127550328438792) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230797) (lf 918823944650850332) (lf 990900775847395398) (lf 121506572230797)) (node (lf 67623924883483) (lf 9297996768450533867548) (lf 67623924883483) (lf 67623924883483)) (node (lf 942183) (lf 1004403881369075724) (lf 942183) (lf 942183)) (node (lf 139104664527069) (lf 666609714691473420) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 548869) (lf 2056383) (lf 801717703512834060) (lf 548869)) (node (lf 1319055) (lf 95662344003630) (lf 9003074078436385194076) (lf 1319055)) (node (lf 68723839311925) (lf 9298077833243826683932) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852630117) (lf 1004400583371014164) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624500363) (lf 3359007) (lf 9002902902068126203924) (lf 13624500363)) (node (lf 57727112241189) (lf 684626313029550096) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291179273090748661770) (lf 9298023799943902789678) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 1004423674591936554) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 3227987) (lf 8707628905994274553894) (lf 14161191059)) (node (lf 133602945179827) (lf 8043708236831480463376) (lf 133602945179827) (lf 133602945179827)) (node (lf 12396716463577138528272) (lf 8855355991966666555450) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 9224480056519836713138) (lf 134155384815704) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84628054252200188107210760) (lf 3408255) (lf 945857082320977976) (lf 84628054252200188107210760)) (node (lf 1515577) (lf 8855355973274968883224) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 9150566962934502342742) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284712) (lf 97862440861704) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1089541) (lf 8657969217) (lf 8560235083095773691916) (lf 1089541)) (node (lf 270365) (lf 1080963977066709046) (lf 270365) (lf 270365)) (node (lf 1581121) (lf 864790088797028392) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 122606686879780) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537246859) (lf 3309867) (lf 91265370996772) (lf 10537246859)) (node (lf 10994736881380117200906) (lf 810727101253877776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5167996941) (lf 7527136372163099492404) (lf 5167996941) (lf 5167996941)) (node (lf 139104396091597) (lf 1062972119552196658) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10182836931262867980292) (lf 3440993) (lf 990883183661121574) (lf 10182836931262867980292)) (node (lf 33538661834773) (lf 9150287705672744402968) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443482323) (lf 9298077853035035983936) (lf 16443482323) (lf 16443482323)) (node (lf 16443662517) (lf 76969840574472) (lf 16443662517) (lf 16443662517))) (node (node (lf 6107389979) (lf 819744752043212816) (lf 990893079266000952) (lf 6107389979)) (node (lf 66524279119897) (lf 85766739132444) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241755165) (lf 122606686879752) (lf 6241755165) (lf 6241755165)) (node (lf 16980598971) (lf 115454224334856) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 79187223900077411688054791) (lf 3318163) (lf 747678906030800916) (lf 79187223900077411688054791)) (node (lf 319523) (lf 1080969474624847936) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 918836583665713192) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 122610311200804) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3154255887) (lf 3473719) (lf 909828284765110308) (lf 3154255887)) (node (lf 11142112669538808283150) (lf 8855247882485865283600) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15906480269) (lf 8855401024664405458996) (lf 15906480269) (lf 15906480269)) (node (lf 16040943791) (lf 129757338239036) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147990677) (lf 3244397) (lf 8707908129171172032550) (lf 12147990677)) (node (lf 93091568025198314593337380) (lf 810731500642664472) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104419557713788998) (lf 1117005965339246664) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798679) (lf 1062930883167813640) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537050976269) (lf 918823944382414872) (lf 1044950569250865212) (lf 33537050976269)) (node (lf 1116998273120780468) (lf 7527082315773431414812) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827031) (lf 122610311200776) (lf 1827031) (lf 1827031)) (node (lf 68726792364093) (lf 120952453791752) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 79791760605864921497911300) (lf 3408145) (lf 7305739396888977145876) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 1117004868713644108) (lf 56628003282983) (lf 56628003282983)) (node (lf 126458200121478) (lf 927853678659469352) (lf 126458200121478) (lf 126458200121478)) (node (lf 1925227) (lf 1004413778718703654) (lf 1925227) (lf 1925227))) (node (node (lf 10035172900632860393480) (lf 3522881) (lf 1044946171204288548) (lf 10035172900632860393480)) (node (lf 1581201) (lf 9150449830861283524624) (lf 1581201) (lf 1581201)) (node (lf 7583948877) (lf 1116992771199664182) (lf 7583948877) (lf 7583948877)) (node (lf 17248952553) (lf 1099000918181838922) (lf 17248952553) (lf 17248952553))) (node (node (lf 12282159251) (lf 3252619) (lf 9002839868166017318962) (lf 12282159251)) (node (lf 65424633258007) (lf 7527136356769936703512) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901705) (lf 9298086866831360507980) (lf 8120901705) (lf 8120901705)) (node (lf 66528306077753) (lf 801731996492808200) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572181645) (lf 1080953531236483100) (lf 9003002008747719229510) (lf 121506572181645)) (node (lf 102816351084699) (lf 8043645193033766928412) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 1004418175020449804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609606910172) (lf 747674506507878412) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1958111) (lf 7453313345080875483148) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 1135002774548742190) (lf 1269903) (lf 1269903)) (node (lf 11658900736126696767540) (lf 8043744272225569259548) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16443580645) (lf 1004413777510744084) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932939) (lf 3522847) (lf 990873288056700948) (lf 42333143932939)) (node (lf 31338833158153) (lf 9297843639466133225488) (lf 31338833158153) (lf 31338833158153)) (node (lf 113813212455051) (lf 6863008549512073887796) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429734148749317144652) (lf 1098983323848310826) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 8117369124431514189862) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 8855401004873196158992) (lf 133603213631667) (lf 133603213631667)) (node (lf 63228026183699) (lf 9298276008120105762874) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727329300533) (lf 1062972122370768988) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 828750302635278484) (lf 3539327) (lf 1062950674377441336) (lf 828750302635278484)) (node (lf 66524279136309) (lf 9150512885654113337368) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 9298276025712291807322) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315186360) (lf 1098976173398310920) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1409392645) (lf 17249050817) (lf 8560280119092047478796) (lf 1409392645)) (node (lf 4362346513) (lf 102265520717882) (lf 4362346513) (lf 4362346513)) (node (lf 11806492703664705601568) (lf 981883680853491752) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911047) (lf 105015708942372) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731940485) (lf 3457327) (lf 1098969576328445988) (lf 9731940485)) (node (lf 12550758539) (lf 918813493921382416) (lf 12550758539) (lf 12550758539)) (node (lf 7315628109) (lf 927840484519903284) (lf 7315628109) (lf 7315628109)) (node (lf 15906676941) (lf 1004418177973239864) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268876947) (lf 3162467) (lf 9002902911963730853926) (lf 10268876947)) (node (lf 64324987412501) (lf 864774695634141208) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443400341) (lf 9150666030031676768320) (lf 16443400341) (lf 16443400341)) (node (lf 136905641205941) (lf 1044912086343319560) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14698127515) (lf 927831143100301328) (lf 8560280143281303289912) (lf 14698127515)) (node (lf 66524279021593) (lf 1116978477548240924) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832853197) (lf 105015708942344) (lf 14832853197) (lf 14832853197)) (node (lf 16846250171) (lf 129749620326408) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13355901063) (lf 3178761) (lf 8707610881700160389140) (lf 13355901063)) (node (lf 1400995) (lf 112161125400648) (lf 1400995) (lf 1400995)) (node (lf 47834057990151) (lf 918839882200645672) (lf 47834057990151) (lf 47834057990151)) (node (lf 108807456308923179341512744) (lf 134153237332004) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731956875) (lf 3391803) (lf 1062950674377408548) (lf 9731956875)) (node (lf 91277957943849737030778894) (lf 819734301850910736) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7449731147) (lf 9298239976024551850036) (lf 7449731147) (lf 7449731147)) (node (lf 8855513644349823500462) (lf 122608834773062) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1677910035) (lf 3285391) (lf 828755793951522858) (lf 1677910035)) (node (lf 134702591025331) (lf 9297969744653746339864) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164807) (lf 1117010363385823304) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 97859890610184) (lf 16712130791) (lf 16712130791))) (node (node (lf 85835946946058649289785356) (lf 89620666974236) (lf 134148203937852) (lf 85835946946058649289785356)) (node (lf 1116998273120764056) (lf 6863008536317934354460) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 6241853473) (lf 134153237331976) (lf 6241853473) (lf 6241853473)) (node (lf 114852675792889672121417788) (lf 1044956066809085960) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2885787659) (lf 3195157) (lf 8117396136133673811988) (lf 2885787659)) (node (lf 88859811084653856798556166) (lf 1135020366734786638) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528713) (lf 1080977167783411752) (lf 4899528713) (lf 4899528713)) (node (lf 8255266891) (lf 122606687289382) (lf 8255266891) (lf 8255266891))) (node (node (lf 1204243) (lf 3227975) (lf 127550328864804) (lf 1204243)) (node (lf 1466419) (lf 963849490866438160) (lf 1466419) (lf 1466419)) (node (lf 925775) (lf 8855364996966898057270) (lf 925775) (lf 925775)) (node (lf 7852679219) (lf 1044950575089516626) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429905047) (lf 3506553) (lf 1062947375842558002) (lf 14429905047)) (node (lf 93696104730989123407757334) (lf 9150449835259330035736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 9298122895628379537484) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 990883183660941320) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 990879889489084556) (lf 102265520603176) (lf 1098989367538155594) (lf 990879889489084556)) (node (lf 855786745484361882) (lf 918820090991411228) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876131) (lf 1004423672578670604) (lf 1876131) (lf 1876131)) (node (lf 1007735) (lf 990868890009763852) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1335429) (lf 8658067577) (lf 8707691942095406694412) (lf 1335429)) (node (lf 1564823) (lf 918833290969448500) (lf 1564823) (lf 1564823)) (node (lf 532543) (lf 9150566931048665137180) (lf 532543) (lf 532543)) (node (lf 2007269) (lf 1004423673115541524) (lf 2007269) (lf 2007269))) (node (node (lf 81000833945388945089052676) (lf 3260709) (lf 9003001981259928535060) (lf 81000833945388945089052676)) (node (lf 10920940896786378440740) (lf 6862891436130552741904) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1053962173398221003) (lf 8855256909476329340980) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 139104396091627) (lf 1004413779524010034) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 29139004465171) (lf 3391835) (lf 828753594928267302) (lf 29139004465171)) (node (lf 8929061900174174208146) (lf 9150666003643397701648) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14698602707) (lf 981890277923422272) (lf 14698602707) (lf 14698602707)) (node (lf 13724918087124272316468) (lf 1099005865245966440) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 101165808427158) (lf 102265520676922) (lf 8560181064089500958776) (lf 101165808427158)) (node (lf 31339772715033) (lf 9150566928849641881624) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956382669815962) (lf 105012755791880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615723) (lf 945857082320945160) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1155205) (lf 3162371) (lf 828743699055018004) (lf 1155205)) (node (lf 10805813393) (lf 1080966176089964602) (lf 10805813393) (lf 10805813393)) (node (lf 1153027620231119008) (lf 100060390408232) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15503777959) (lf 122608834625572) (lf 15503777959) (lf 15503777959))) (node (node (lf 13758505101) (lf 3227955) (lf 828760191729549348) (lf 13758505101)) (node (lf 1941675) (lf 1116971880478474256) (lf 1941675) (lf 1941675)) (node (lf 14832738507) (lf 1116991671688036404) (lf 14832738507) (lf 14832738507)) (node (lf 7449960495) (lf 1098983324787834936) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321931657349) (lf 3309923) (lf 8707773021182350671910) (lf 86321931657349)) (node (lf 31339638464533) (lf 963853888912687128) (lf 31339638464533) (lf 31339638464533)) (node (lf 2007189) (lf 963882476215304264) (lf 2007189) (lf 2007189)) (node (lf 16980549813) (lf 801722100888010760) (lf 16980549813) (lf 16980549813))) (node (node (lf 14698111115) (lf 1116982327450206224) (lf 9003056044246666379320) (lf 14698111115)) (node (lf 106115288719513) (lf 7084333436405832597532) (lf 106115288719513) (lf 106115288719513)) (node (lf 121510733389981) (lf 111063492804616) (lf 121510733389981) (lf 121510733389981)) (node (lf 68727732084845) (lf 990900775847247880) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 22541666164743) (lf 3293449) (lf 8560054943508725055508) (lf 22541666164743)) (node (lf 10773132748219717271556) (lf 131952334995528) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 98531217785703672605851654) (lf 1135012667535654952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803303) (lf 860285396503117862) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892706443) (lf 3277117) (lf 115454224334884) (lf 13892706443)) (node (lf 11745419407) (lf 837748700360425488) (lf 11745419407) (lf 11745419407)) (node (lf 131405532717255) (lf 7527136373262611120182) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194665) (lf 1099000917913403462) (lf 7584194665) (lf 7584194665))) (node (node (lf 3691175955) (lf 3482023) (lf 990885382684377130) (lf 3691175955)) (node (lf 134152768102578) (lf 8855256894083166552088) (lf 134152768102578) (lf 134152768102578)) (node (lf 1108007568553853078) (lf 1135026961187029064) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880247) (lf 111055640756232) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663780156267462668) (lf 837759151358033948) (lf 1062977062656868412) (lf 85837127663780156267462668)) (node (lf 33539064422427) (lf 837755297430192156) (lf 33539064422427) (lf 33539064422427)) (node (lf 843877) (lf 105012755988492) (lf 843877) (lf 843877)) (node (lf 139105067180253) (lf 1099008059235991560) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 5033517067) (lf 3326229) (lf 891794094777925652) (lf 5033517067)) (node (lf 127005875298439) (lf 1080983768276009050) (lf 127005875298439) (lf 127005875298439)) (node (lf 7047159881) (lf 1080983764853276712) (lf 7047159881) (lf 7047159881)) (node (lf 15906726091) (lf 1044957720237375526) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570207763) (lf 3195211) (lf 1098999263142838308) (lf 5570207763)) (node (lf 32439284424723) (lf 1134986279256653840) (lf 32439284424723) (lf 32439284424723)) (node (lf 7583932489) (lf 8855301948771138011194) (lf 7583932489) (lf 7583932489)) (node (lf 16846332147) (lf 1099000918718709842) (lf 16846332147) (lf 16846332147))) (node (node (lf 48932092846103) (lf 3375485) (lf 990889780731117618) (lf 48932092846103)) (node (lf 101717107859607) (lf 963853888912949272) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626206978123) (lf 9298239989218691383372) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955257345633878072) (lf 828755793682972680) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270359) (lf 117658683621416) (lf 990907372917162066) (lf 270359)) (node (lf 9224227823600260169882) (lf 1080949679992668188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 1062972117002059788) (lf 1990891) (lf 1990891)) (node (lf 2105595) (lf 6789149493632830849036) (lf 2105595) (lf 2105595)))))) (node (node (node (node (node (lf 90117) (lf 2056439) (lf 8560036924712169029644) (lf 90117)) (node (lf 10551816850932691550222) (lf 837765199141748782) (lf 1099005860212703320) (lf 10551816850932691550222)) (node (lf 68723570860085) (lf 8043699236229295472668) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315726437) (lf 860278798225293332) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3391773) (lf 1044916484390223892) (lf 11476787339)) (node (lf 8486322024707295297670) (lf 6641512492847125954576) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 9297969756748374245422) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 1004411579963850794) (lf 16846250155) (lf 16846250155))) (node (node (lf 10134659219) (lf 3211601) (lf 7453250308979743342630) (lf 10134659219)) (node (lf 92487031319405306755432466) (lf 9150503874056812068880) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 598033) (lf 963872580610621498) (lf 598033) (lf 598033)) (node (lf 16846315731) (lf 129755190755416) (lf 16846315731) (lf 16846315731))) (node (node (lf 84626873552489231146975240) (lf 3539325) (lf 9003074055346641010738) (lf 84626873552489231146975240)) (node (lf 9076653869361651925142) (lf 7600977376260437671960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696388745191374874) (lf 9298140911126400680014) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 141303956283577) (lf 1062942977795899400) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1335435) (lf 1056889) (lf 1062926485121630220) (lf 1335435)) (node (lf 2214830105) (lf 864791194952532022) (lf 2214830105) (lf 2214830105)) (node (lf 1564859) (lf 864786790262095912) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 1098983322371915796) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720907) (lf 3162411) (lf 828753594659684388) (lf 86321394720907)) (node (lf 10994520702000933650442) (lf 8043483056850111528976) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1679437) (lf 8855274923874838855732) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 1044940128856637490) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10182728842672787832836) (lf 3318163) (lf 9002839861568947552294) (lf 10182728842672787832836)) (node (lf 31339638579221) (lf 702645109585575960) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309182611) (lf 8043699256020504772672) (lf 16309182611) (lf 16309182611)) (node (lf 136905641320629) (lf 76968229961736) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3959660571) (lf 89619861667856) (lf 9002920936257845018680) (lf 3959660571)) (node (lf 66524816023605) (lf 810733698323644444) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605901) (lf 12818087944) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599027) (lf 1098979471933243400) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2617368583) (lf 3260675) (lf 1098959680723779604) (lf 2617368583)) (node (lf 864779649611399312) (lf 927847087293972544) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1679493) (lf 1135007169977434152) (lf 1679493) (lf 1679493)) (node (lf 66527500738601) (lf 12818513956) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7526974222789667537028) (lf 3424565) (lf 1098976173398310948) (lf 7526974222789667537028)) (node (lf 25841409253391) (lf 7084360451406527102992) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871693) (lf 8043708256622689763380) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194319) (lf 14965997628) (lf 16175194319) (lf 16175194319))) (node (node (lf 12147957909) (lf 3342697) (lf 8560280133385698639910) (lf 12147957909)) (node (lf 64325524299797) (lf 6715425574329711493144) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426915254343) (lf 963883575726948424) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147479) (lf 81369766199304) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129237069845) (lf 819744752580083736) (lf 111056580591676) (lf 51129237069845)) (node (lf 136901614280857) (lf 6862999529118679597084) (lf 136901614280857) (lf 136901614280857)) (node (lf 139103053652125) (lf 12818513928) (lf 139103053652125) (lf 139103053652125)) (node (lf 68727329366109) (lf 1044946171204288520) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 40134926082057) (lf 3260685) (lf 8560090972305744085012) (lf 40134926082057)) (node (lf 1368103) (lf 981896879892283468) (lf 1368103) (lf 1368103)) (node (lf 126458200178887) (lf 131948912115752) (lf 126458200178887) (lf 126458200178887)) (node (lf 136355080093924) (lf 122606687060006) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1187857) (lf 3440961) (lf 134148203708452) (lf 1187857)) (node (lf 1581231) (lf 7527136352371890192400) (lf 1581231) (lf 1581231)) (node (lf 1071978770998018190) (lf 927841584031531062) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 141303419347177) (lf 1044946177043005514) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268893319) (lf 3277173) (lf 828760191998033970) (lf 10268893319)) (node (lf 31339772796951) (lf 9150422813661565763608) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526426882121) (lf 8043708269816829296716) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528440295481) (lf 129749620129800) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88521223348365) (lf 927831143905607708) (lf 1044943972181147718) (lf 88521223348365)) (node (lf 94905178124558541550665770) (lf 864776895194464284) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 843843) (lf 1004411577950584844) (lf 843843) (lf 843843)) (node (lf 9445872513900345131228) (lf 8117234002149041668108) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 90119) (lf 2023663) (lf 9002812825677532119052) (lf 90119)) (node (lf 1564833) (lf 918829992434565166) (lf 9003074085033454960744) (lf 1564833)) (node (lf 68723839311901) (lf 8043708243428550230044) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 1004403881905946644) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3408159) (lf 8560199058696801173524) (lf 7453250302387237781643)) (node (lf 31338833174537) (lf 7526956208386795044880) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233316286277107722) (lf 918829986596061230) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930637) (lf 1044940128319766570) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013723795) (lf 3277139) (lf 9002776811174164250662) (lf 12013723795)) (node (lf 102816485367955) (lf 8855364976076177129488) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728595) (lf 9150503897146556252218) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 1044956072647655516) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107194376) (lf 3441023) (lf 101160975827000) (lf 84628054252200188107194376)) (node (lf 35737953558581) (lf 9150503878454858579992) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003542139083) (lf 9150666042126304673878) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812360888) (lf 990889780730806280) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 872488965) (lf 1056833) (lf 990868890010189836) (lf 872488965)) (node (lf 2214797329) (lf 1116992774085738550) (lf 2214797329) (lf 2214797329)) (node (lf 11806208975238779568160) (lf 98960878764072) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577798375) (lf 105014769303588) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093899) (lf 3326251) (lf 990883183660941348) (lf 112710479093899)) (node (lf 12550791339) (lf 819734300642836496) (lf 12550791339) (lf 12550791339)) (node (lf 59929625469003) (lf 8855301945472603127860) (lf 59929625469003) (lf 59929625469003)) (node (lf 16980517101) (lf 1098983324385181746) (lf 16980517101) (lf 16980517101))) (node (node (lf 10182836931263069331460) (lf 3490145) (lf 1044926379994873894) (lf 10182836931263069331460)) (node (lf 64325524299827) (lf 9297861658262689251352) (lf 64325524299827) (lf 64325524299827)) (node (lf 14832787605) (lf 8855365002464456196160) (lf 14832787605) (lf 14832787605)) (node (lf 16980582645) (lf 891789696731021320) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537361555) (lf 837759150552727568) (lf 1044936275599753272) (lf 10537361555)) (node (lf 35737953443865) (lf 918820090991149084) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369885) (lf 105014769303560) (lf 8389369885) (lf 8389369885)) (node (lf 16846315739) (lf 5906071560) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 11208351879) (lf 3326211) (lf 7453232284685629177876) (lf 11208351879)) (node (lf 352291) (lf 1116998271643877440) (lf 352291) (lf 352291)) (node (lf 47834058006599) (lf 1080966172666970152) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 127556167467044) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3154239499) (lf 3506487) (lf 101160975794212) (lf 3154239499)) (node (lf 11142328850567594852390) (lf 9150395787665754980368) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970472097464460) (lf 9298122882434240004148) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911055) (lf 134155384815676) (lf 16040911055) (lf 16040911055))) (node (node (lf 12147925125) (lf 3260781) (lf 9003056034351061729318) (lf 12147925125)) (node (lf 93091568025198314593337364) (lf 7527082313574408159256) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12617969311018801217558) (lf 1135020364117164104) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 7986798647) (lf 1098959680723648520) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129237020685) (lf 963859940656201752) (lf 120952453791804) (lf 51129237020685)) (node (lf 9150449853405433594008) (lf 8043591149838238384156) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1827023) (lf 127556167467016) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419804) (lf 127550328864776) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 79791760605869319544422404) (lf 3457297) (lf 7453313349478921994260) (lf 79791760605869319544422404)) (node (lf 30239724199943) (lf 1135019267223158860) (lf 30239724199943) (lf 30239724199943)) (node (lf 1035945575865442438) (lf 1080976068271767592) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7315742795) (lf 945860936248999974) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956877) (lf 3547567) (lf 1098989367538040868) (lf 9731956877)) (node (lf 1974465) (lf 9298023783451228373008) (lf 1974465) (lf 1974465)) (node (lf 647241) (lf 1135007169977581622) (lf 647241) (lf 647241)) (node (lf 1153054011731837160) (lf 115461539430482) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429642899) (lf 3375481) (lf 97862440943666) (lf 14429642899)) (node (lf 93694038668630720082395158) (lf 7600923333064909127704) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973286937) (lf 8043744298613848326220) (lf 5973286937) (lf 5973286937)) (node (lf 66528305946681) (lf 828753594659684360) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 720662262378037388) (lf 1116982328255512604) (lf 8560235117180634153034) (lf 720662262378037388)) (node (lf 138001260109995) (lf 8855301932278463594524) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 105012756414476) (lf 1892581) (lf 1892581)) (node (lf 1139548161054703836) (lf 828739301008506892) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1106053) (lf 1958079) (lf 828739303156154380) (lf 1106053)) (node (lf 1564827) (lf 819754099167117364) (lf 1564827) (lf 1564827)) (node (lf 11658900734477227950108) (lf 9150548916650155622428) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1908965) (lf 1004418175557320724) (lf 1908965) (lf 1908965))) (node (node (lf 15944059559941) (lf 3178789) (lf 1044916484390453268) (lf 15944059559941)) (node (lf 57728185999397) (lf 702640709391581200) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410282221707) (lf 7084369478396991160372) (lf 120410282221707) (lf 120410282221707)) (node (lf 13429788193594314408012) (lf 1099000916034355242) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1220629) (lf 3424599) (lf 8560090982201348735014) (lf 1220629)) (node (lf 6863008549520194945170) (lf 9150548910053085855760) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12470404365078690807826) (lf 918839882200711232) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250681444) (lf 1099000919389798492) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 87971199107220) (lf 89619861889040) (lf 1098979471933276216) (lf 87971199107220)) (node (lf 35737953558569) (lf 9298086838244058185752) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191345281055680184474) (lf 122606687084582) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410180968632) (lf 101159096745992) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 2483134469) (lf 17249018097) (lf 9003056020057410568204) (lf 2483134469)) (node (lf 270353) (lf 918836589504331834) (lf 270353) (lf 270353)) (node (lf 11806492703664705568800) (lf 1080962874132037672) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911015) (lf 122607894986788) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787525) (lf 3506479) (lf 828755793682972708) (lf 112709673787525)) (node (lf 15772115115) (lf 927820693310341136) (lf 15772115115) (lf 15772115115)) (node (lf 6241755149) (lf 963869282075738164) (lf 6241755149) (lf 6241755149)) (node (lf 16980484301) (lf 105015709204536) (lf 16980484301) (lf 16980484301))) (node (node (lf 99516339626131) (lf 3195235) (lf 7748542329347709157414) (lf 99516339626131)) (node (lf 33538930286629) (lf 83567715876888) (lf 33538930286629) (lf 33538930286629)) (node (lf 2007261) (lf 9298239982621621616704) (lf 2007261) (lf 2007261)) (node (lf 16712114357) (lf 81366276538376) (lf 16712114357) (lf 16712114357))) (node (node (lf 12550627475) (lf 963859940119330832) (lf 8707854095871248138296) (lf 12550627475)) (node (lf 106115288719541) (lf 1134992876326158364) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353243) (lf 122607894986760) (lf 16980353243) (lf 16980353243)) (node (lf 16846119099) (lf 134148203708424) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13356032135) (lf 3211529) (lf 9002758786880050085908) (lf 13356032135)) (node (lf 1466531) (lf 113260637044808) (lf 1466531) (lf 1466531)) (node (lf 56630687883271) (lf 927847081589604392) (lf 56630687883271) (lf 56630687883271)) (node (lf 108807751456828358694338600) (lf 134155384815652) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731956871) (lf 3440955) (lf 1098979471933243428) (lf 9731956871)) (node (lf 11745452199) (lf 8855256889685120040976) (lf 11745452199) (lf 11745452199)) (node (lf 5302181903) (lf 7084387493895012302902) (lf 5302181903) (lf 5302181903)) (node (lf 1974385) (lf 1004423676470984774) (lf 1974385) (lf 1974385))) (node (node (lf 1677910023) (lf 3408241) (lf 7453313361573549899818) (lf 1677910023)) (node (lf 134702322573461) (lf 7084369463003828371480) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951430) (lf 1135024762163740744) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130775) (lf 101158828146696) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127537679366701088780) (lf 783715955829489692) (lf 1044956066809086012) (lf 85837127537679366701088780)) (node (lf 1531963) (lf 7084369465202851627036) (lf 1531963) (lf 1531963)) (node (lf 1056861) (lf 134155384815624) (lf 1056861) (lf 1056861)) (node (lf 114852675792886373586534460) (lf 1098999263142838280) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 5033271307) (lf 3227925) (lf 8560117993903508357140) (lf 5033271307)) (node (lf 88859811120682653817520134) (lf 1080981569252753494) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745223) (lf 981902372551442472) (lf 57730333745223) (lf 57730333745223)) (node (lf 7181262891) (lf 990896932522786854) (lf 7181262891) (lf 7181262891))) (node (node (lf 1543675923) (lf 3260743) (lf 129749620555812) (lf 1543675923)) (node (lf 32439284441139) (lf 981863889644355600) (lf 32439284441139) (lf 32439284441139)) (node (lf 647185) (lf 864793387868880954) (lf 647185) (lf 647185)) (node (lf 8255332435) (lf 1044957723190165586) (lf 8255332435) (lf 8255332435))) (node (node (lf 7896026202252887867526) (lf 3539321) (lf 1098976173398392882) (lf 7896026202252887867526)) (node (lf 101717107957927) (lf 9298023787849274884120) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 8855419052257054507084) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950812216) (lf 1044926379994693640) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 990878240020267148) (lf 105564055535656) (lf 8560280153176907939914) (lf 990878240020267148)) (node (lf 1126004372998078634) (lf 927827290380369948) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925351) (lf 1044940126306500620) (lf 1925351) (lf 1925351)) (node (lf 1007727) (lf 1044912086343516172) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1138823) (lf 8658067569) (lf 891789696731414540) (lf 1138823)) (node (lf 1826967) (lf 1080962877555081268) (lf 1826967) (lf 1826967)) (node (lf 516155) (lf 9298140883638609985564) (lf 516155) (lf 516155)) (node (lf 1892455) (lf 1044940126843371540) (lf 1892455) (lf 1892455))) (node (node (lf 9887797105876965343236) (lf 3309861) (lf 9003056024455457079316) (lf 9887797105876965343236)) (node (lf 10920940896786378440712) (lf 7084252365015470014480) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 981897982156300426) (lf 9297978767246163886132) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507057873101) (lf 1004418177570586674) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 15944596496389) (lf 3473755) (lf 828753596807315494) (lf 15944596496389)) (node (lf 8929061901273685835922) (lf 9298239956233342550032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16309215443) (lf 1080969471201968192) (lf 16309215443) (lf 16309215443)) (node (lf 13724936101522781798452) (lf 1099005867393450088) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 101165808427156) (lf 105564055560256) (lf 909828285704781880) (lf 101165808427156)) (node (lf 66524279136297) (lf 9298140881439586730008) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 122604941836296) (lf 1810525) (lf 1810525)) (node (lf 8389615707) (lf 101160975794184) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1220741) (lf 3187075) (lf 81367887282196) (lf 1220741)) (node (lf 12953329821) (lf 1116994973108994106) (lf 12953329821) (lf 12953329821)) (node (lf 581699) (lf 918834384642424872) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 111063492804644) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537246853) (lf 3277107) (lf 97860561813540) (lf 10537246853)) (node (lf 15906201741) (lf 1134986279256391696) (lf 15906201741) (lf 15906201741)) (node (lf 15906480331) (lf 1135006070465953844) (lf 15906480331) (lf 15906480331)) (node (lf 7449927727) (lf 1099000916973879352) (lf 7449927727) (lf 7449927727))) (node (node (lf 99516339658901) (lf 3342691) (lf 9002920926362240368678) (lf 99516339658901)) (node (lf 64325255864357) (lf 981868287690604568) (lf 64325255864357) (lf 64325255864357)) (node (lf 134155184259220) (lf 981896874993221704) (lf 134155184259220) (lf 134155184259220)) (node (lf 16443547829) (lf 828743699054886920) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698373275) (lf 1134996725959720976) (lf 9003074058645175894072) (lf 14698373275)) (node (lf 136902151184567) (lf 783712101901647900) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053766813) (lf 122609103093768) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727732019293) (lf 1062958370958917640) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 22541129293829) (lf 3326217) (lf 9002776801278559600660) (lf 22541129293829)) (node (lf 10773348927599102173218) (lf 131948912115779) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 98531217821732469624815622) (lf 112155286896680) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803301) (lf 1004400584578973734) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11745222791) (lf 3326269) (lf 5906071588) (lf 11745222791)) (node (lf 16040452263) (lf 7527109330774125920272) (lf 16040452263) (lf 16040452263)) (node (lf 113813078204559) (lf 8855301946572114755638) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242088) (lf 1004418179181199434) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3691175943) (lf 3506545) (lf 1044928579018129450) (lf 3691175943)) (node (lf 134152566751380) (lf 9150404799263056248856) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798001593970114710) (lf 1117024657037197384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 115454224138248) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736230924) (lf 864780749122306076) (lf 1099005860212703292) (lf 85837127663781805736230924)) (node (lf 67624059232299) (lf 7527109337371195686940) (lf 67624059232299) (lf 67624059232299)) (node (lf 876645) (lf 122604942032908) (lf 876645) (lf 876645)) (node (lf 141304224719085) (lf 666609713080860684) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 9597722763) (lf 3375385) (lf 909808493555843092) (lf 9597722763)) (node (lf 819750800901554310) (lf 1135026963804553306) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5973286921) (lf 1135026961187029032) (lf 5973286921) (lf 5973286921)) (node (lf 15906726059) (lf 1062954526560845862) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422740499) (lf 3244363) (lf 1062977062656868388) (lf 3422740499)) (node (lf 63225878470707) (lf 7600977371862391160848) (lf 63225878470707) (lf 63225878470707)) (node (lf 925773) (lf 9150449853951027707962) (lf 925773) (lf 925773)) (node (lf 16443662547) (lf 120959097602136) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759285257) (lf 3391869) (lf 1062947375842787378) (lf 31337759285257)) (node (lf 135802102669479) (lf 981868287690866712) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398212635) (lf 9298276018015710412876) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775554793) (lf 93462515236872) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270351) (lf 119857706909736) (lf 1044956066809086040) (lf 270351)) (node (lf 35738222026805) (lf 1116978477548503068) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925283) (lf 1098983321835044876) (lf 1925283) (lf 1925283)) (node (lf 2105591) (lf 747674507984289804) (lf 2105591) (lf 2105591)))))) (node (node (node (node (node (lf 155653) (lf 2056431) (lf 9002758782482003574796) (lf 155653)) (node (lf 1319067) (lf 864786796906020910) (lf 1099008059235991640) (lf 1319067)) (node (lf 68723570860061) (lf 8855355975473992138780) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 1004393986301149204) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3490077) (lf 1062930883168141332) (lf 13624270987)) (node (lf 31338833174565) (lf 6715299469142098378768) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979623499) (lf 837765193034842158) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772246187) (lf 105014769680426) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403094675) (lf 3244369) (lf 8117333095634495160358) (lf 10403094675)) (node (lf 102816619602099) (lf 9298077826646756917264) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583899665) (lf 1080966172667084858) (lf 7583899665) (lf 7583899665)) (node (lf 16846315699) (lf 129757338239064) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252200188107210772) (lf 3359103) (lf 891813885987225656) (lf 84628054252200188107210772)) (node (lf 9076653869361651826838) (lf 7896125281440327368728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696388745191309338) (lf 9150666037728258162766) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 136905641238713) (lf 97860561813512) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1335443) (lf 8658034753) (lf 8560181039900245147660) (lf 1335443)) (node (lf 2214830097) (lf 918834390481076278) (lf 2214830097) (lf 2214830097)) (node (lf 1564855) (lf 95662343831592) (lf 1564855) (lf 1564855)) (node (lf 7986798663) (lf 1099000914557960212) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731940491) (lf 3244331) (lf 91263491948580) (lf 9731940491)) (node (lf 10994736881380318601250) (lf 8855139796094808195088) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6241755211) (lf 9297996781644673400884) (lf 6241755211) (lf 6241755211)) (node (lf 132507057823949) (lf 1044957721042681906) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10182836931263069331474) (lf 3375457) (lf 909818389160493094) (lf 10182836931263069331474)) (node (lf 64325255864371) (lf 7895909108658213191704) (lf 64325255864371) (lf 64325255864371)) (node (lf 1089990970954113170) (lf 8855355995265201438784) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16980549875) (lf 747674506507681800) (lf 16980549875) (lf 16980549875))) (node (node (lf 6107144219) (lf 783715955024183312) (lf 945857082723811384) (lf 6107144219)) (node (lf 31339638497305) (lf 837755296490520604) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718605853) (lf 14965571592) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 108856349261832) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 6567788569145960087572) (lf 4764852231)) (node (lf 1335331) (lf 963875884313002048) (lf 1335331) (lf 1335331)) (node (lf 1876101) (lf 864793387331960872) (lf 1876101) (lf 1876101)) (node (lf 66528037642313) (lf 14965997604) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 3359031) (lf 101159096746020) (lf 1171471)) (node (lf 61026049810471) (lf 810727102596153360) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906611405) (lf 8855364995867386429492) (lf 15906611405) (lf 15906611405)) (node (lf 16175194287) (lf 122610311200828) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516339626117) (lf 3178861) (lf 8707854085975643488294) (lf 99516339626117)) (node (lf 64324987297813) (lf 6862999526919656341528) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 981897974504865864) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 990873288056143880) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 837759151089598488) (lf 990902974870536252) (lf 18143888187405)) (node (lf 136902151184537) (lf 7084360458003596869660) (lf 136902151184537) (lf 136902151184537)) (node (lf 1135028616763637916) (lf 14965997576) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 68727329366077) (lf 1098989367538040840) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 79790579942186610048679940) (lf 3293453) (lf 9002812830075578630164) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 1080976071694614604) (lf 30239724216359) (lf 30239724216359)) (node (lf 117661570228358) (lf 136347495497768) (lf 117661570228358) (lf 117661570228358)) (node (lf 136355549880550) (lf 1004411579695415334) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1140973581) (lf 3473729) (lf 1044943972181000228) (lf 1140973581)) (node (lf 1433745) (lf 7600923328666862616592) (lf 1433745) (lf 1433745)) (node (lf 8781650092016033906830) (lf 963870381587365942) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177961) (lf 1044957722653294666) (lf 16175177961) (lf 16175177961))) (node (node (lf 12282175639) (lf 3309941) (lf 828760193877082162) (lf 12282175639)) (node (lf 30239992635415) (lf 9297996766251510611992) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106505241) (lf 8855365009061525962828) (lf 48934106505241) (lf 48934106505241)) (node (lf 70926621122665) (lf 134148203511816) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 121506840682645) (lf 963859940924637212) (lf 1098987168514900038) (lf 121506840682645)) (node (lf 94905178124558541550665754) (lf 7527136358968959959068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843811) (lf 1004413776973873164) (lf 843811) (lf 843811)) (node (lf 1153060609606975724) (lf 8559955859918876213260) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 155655) (lf 2023647) (lf 828739301277106188) (lf 155655)) (node (lf 1826977) (lf 981880387217866798) (lf 1826977) (lf 1826977)) (node (lf 68723570810909) (lf 8855364982673246896156) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564517) (lf 122605479100436) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3440927) (lf 9002920916466635718676) (lf 1155085)) (node (lf 57728185999399) (lf 8855121781696298680336) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410416455883) (lf 1080959575597318190) (lf 120410416455883) (lf 120410416455883)) (node (lf 110016824881924623630630988) (lf 1044957720505810986) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12013756563) (lf 3293523) (lf 801731997163995174) (lf 12013756563)) (node (lf 133603213615283) (lf 9150512881256066826256) (lf 133603213615283) (lf 133603213615283)) (node (lf 63228026216531) (lf 9298077849736501100602) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306159669) (lf 1044957723861254236) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 101715094462613) (lf 3473791) (lf 990893079265771576) (lf 101715094462613)) (node (lf 31339772813353) (lf 9298077831044803428376) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733373595) (lf 9298276023513268551766) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284664) (lf 1044932977064558600) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1409359877) (lf 17249050873) (lf 1044912086343942156) (lf 1409359877)) (node (lf 4362346521) (lf 1135007172595253302) (lf 4362346521) (lf 4362346521)) (node (lf 11806492703664705601592) (lf 918833285130780712) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257863) (lf 122606955348004) (lf 15638257863) (lf 15638257863))) (node (node (lf 13758472331) (lf 3359023) (lf 1044926379994693668) (lf 13758472331)) (node (lf 11745452171) (lf 864770297587630096) (lf 11745452171) (lf 11745452171)) (node (lf 51132458688525) (lf 9298023803242437673012) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177933) (lf 1099000916571226162) (lf 16175177933) (lf 16175177933))) (node (node (lf 86321931657363) (lf 3514795) (lf 1062940778772791334) (lf 86321931657363)) (node (lf 29140480991253) (lf 810731499300388888) (lf 29140480991253) (lf 29140480991253)) (node (lf 2007251) (lf 9298086860234290741312) (lf 2007251) (lf 2007251)) (node (lf 139104933028021) (lf 76971719622664) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537361547) (lf 864780748316999696) (lf 1062950674377670712) (lf 10537361547)) (node (lf 66524816023593) (lf 981870486713860124) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718491165) (lf 105015306240008) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846315707) (lf 120952453562376) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 8117315071340380995604) (lf 13355835527)) (node (lf 417827) (lf 1135012670153392192) (lf 417827) (lf 417827)) (node (lf 56630687899719) (lf 1135009369000722472) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807751488355205487820872) (lf 129755190755364) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3154239495) (lf 3522871) (lf 990893079265738788) (lf 3154239495)) (node (lf 11142328850567594852366) (lf 9297969740255699828752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1695823) (lf 8855419039062914973748) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 1004413780866187334) (lf 16040911023) (lf 16040911023))) (node (node (lf 6641530511650192507012) (lf 3309933) (lf 801734196187250730) (lf 6641530511650192507012)) (node (lf 93091568025198314593222676) (lf 8043591147639215128600) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104419557713788950) (lf 981902372551442504) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986667575) (lf 91262015537160) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569877) (lf 1080953530968047640) (lf 127550328864828) (lf 51131384569877)) (node (lf 1116994424628740248) (lf 8855247889082935050268) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 761945) (lf 127558314950664) (lf 761945) (lf 761945)) (node (lf 114852675792889672658419772) (lf 129749620555784) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 79791760605869320014209028) (lf 3490065) (lf 7748461254658811691028) (lf 79791760605869320014209028)) (node (lf 56628540203047) (lf 1135019264605519939) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 1117004865827602472) (lf 5973286983) (lf 5973286983)) (node (lf 7315742763) (lf 1004418176765280294) (lf 7315742763) (lf 7315742763))) (node (node (lf 10805715085) (lf 3162439) (lf 1044950569250865188) (lf 10805715085)) (node (lf 1974417) (lf 918813493921644560) (lf 1974417) (lf 1974417)) (node (lf 7583948873) (lf 8855355989767643299894) (lf 7583948873) (lf 7583948873)) (node (lf 1990771) (lf 122609640079442) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 3424633) (lf 990889780730888242) (lf 12282159239)) (node (lf 93696104730989123407855654) (lf 7896071238244798824472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901657) (lf 8855401037858544992332) (lf 8120901657) (lf 8120901657)) (node (lf 70926621024313) (lf 91263491948552) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 8117288054694580748428) (lf 1134996726765027356) (lf 1044946171204403274) (lf 8117288054694580748428)) (node (lf 138001260109979) (lf 9150449837458353291292) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 122604942458892) (lf 1925349) (lf 1925349)) (node (lf 1153060609204256988) (lf 76969840771084) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 1138821) (lf 1827007) (lf 8117396131735627300876) (lf 1138821)) (node (lf 1826971) (lf 837768497676632116) (lf 1826971) (lf 1826971)) (node (lf 11658900736126696718364) (lf 9298122869240100470812) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16443613413) (lf 105013293285396) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143965709) (lf 3195173) (lf 1062930883168370708) (lf 42333143965709)) (node (lf 57727112224777) (lf 6641530507245635469328) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314800843) (lf 819754093060210740) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788191944845590604) (lf 1004403883919212594) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 15944596496403) (lf 3490135) (lf 8707664934791293583398) (lf 15944596496403)) (node (lf 8929061901273753084066) (lf 8855419019271705673744) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12470512451469747699730) (lf 927847081589669952) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 112434676557187077582389300) (lf 1062977068226936936) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 828750302635278484) (lf 89620667195420) (lf 7748524324844804292664) (lf 828750302635278484)) (node (lf 35737953558553) (lf 9150548914451132366872) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675162) (lf 14965997631) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 891813885987192840) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483200005) (lf 17249018049) (lf 747678904554389524) (lf 2483200005)) (node (lf 532513) (lf 927843788759089210) (lf 532513) (lf 532513)) (node (lf 12953526433) (lf 1135006070465789992) (lf 12953526433) (lf 12953526433)) (node (lf 16577781959) (lf 12818284580) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537279629) (lf 3522863) (lf 93462515236900) (lf 10537279629)) (node (lf 8633913991695749628042) (lf 963849490866176016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315496973) (lf 981883680853655604) (lf 7315496973) (lf 7315496973)) (node (lf 9298240007368016167116) (lf 122607895248952) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10537312403) (lf 3228003) (lf 8117477210822571278374) (lf 10537312403)) (node (lf 33538930286613) (lf 918817891967893528) (lf 33538930286613) (lf 33538930286613)) (node (lf 1810581) (lf 9298276011418640646208) (lf 1810581) (lf 1810581)) (node (lf 16980549861) (lf 747678904554258440) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111123) (lf 981874338628845584) (lf 9003002001051137835064) (lf 14698111123)) (node (lf 101717107974297) (lf 6641611578635998052380) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853149) (lf 12818284552) (lf 14832853149) (lf 14832853149)) (node (lf 9298289549712696230074) (lf 909835981346619400) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 891803995751956615) (lf 3227913) (lf 6789167512429386874900) (lf 891803995751956615)) (node (lf 29139809902597) (lf 119857706909768) (lf 29139809902597) (lf 29139809902597)) (node (lf 98531217821735768226848834) (lf 1080969471201902632) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 108807751488355205487591464) (lf 860280998456541222) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13892722831) (lf 3506491) (lf 108856349261860) (lf 13892722831)) (node (lf 11745452175) (lf 9150404794865009737744) (lf 11745452175) (lf 11745452175)) (node (lf 61028197556295) (lf 7527109351664846848054) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946281) (lf 1044957722384859206) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691192343) (lf 3441009) (lf 828755795830571050) (lf 3691192343)) (node (lf 134702591025301) (lf 819738699897421848) (lf 134702591025301) (lf 134702591025301)) (node (lf 999917328870719638) (lf 1080983764853276744) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130743) (lf 4026826760) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736280084) (lf 810737553593761820) (lf 1062970465587003452) (lf 85837127663781805736280084)) (node (lf 33539064487979) (lf 7527091322972686172188) (lf 33539064487979) (lf 33539064487979)) (node (lf 761889) (lf 860268902083624972) (lf 761889) (lf 761889)) (node (lf 139105067245805) (lf 1062977062656868360) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2885804043) (lf 3277077) (lf 8707691946493453205524) (lf 2885804043)) (node (lf 100617059360903) (lf 1117010366271782998) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964745) (lf 1080981565829988392) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 1004423674323501094) (lf 16040960235) (lf 16040960235))) (node (node (lf 1812111379) (lf 3342663) (lf 134148203937828) (lf 1812111379)) (node (lf 32439150206995) (lf 1080943082922901520) (lf 32439150206995) (lf 32439150206995)) (node (lf 7583948817) (lf 7527136375461634375738) (lf 7583948817) (lf 7583948817)) (node (lf 7718199347) (lf 1062964973599031378) (lf 7718199347) (lf 7718199347))) (node (node (lf 1253401) (lf 3187075) (lf 9002902918560800620594) (lf 1253401)) (node (lf 101717107957911) (lf 918817891968155672) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626206978131) (lf 9298140910026889052236) (lf 67626206978131) (lf 67626206978131)) (node (lf 113643491687329514818043960) (lf 1062940778772611080) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 990879889489035404) (lf 10939334696) (lf 9003002010946742485066) (lf 990879889489035404)) (node (lf 1126004372998078618) (lf 963856087936204828) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990887) (lf 1044957718492545036) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 6272640659568023879692) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1204359) (lf 1056893) (lf 76971720015884) (lf 1204359)) (node (lf 1564815) (lf 1135006073083625524) (lf 1564815) (lf 1564815)) (node (lf 516151) (lf 9150666010240467468316) (lf 516151) (lf 516151)) (node (lf 7449944167) (lf 1044957719029415956) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797112474236461066) (lf 3326245) (lf 9003074038853966594068) (lf 9887797112474236461066)) (node (lf 1400875) (lf 702640711539064848) (lf 1400875) (lf 1400875)) (node (lf 1053955576194228362) (lf 7084387492795500675124) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16175177963) (lf 105015306551346) (lf 16175177963) (lf 16175177963))) (node (node (lf 29139004497941) (lf 3490139) (lf 8117396146029278461990) (lf 29139004497941)) (node (lf 1482805) (lf 6641530511643681980440) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1116998268757803072) (lf 14430134419) (lf 14430134419)) (node (lf 13724936103172250566708) (lf 1099008064269221996) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1269787) (lf 112161125400643) (lf 8117477220718175928376) (lf 1269787)) (node (lf 66524279136281) (lf 9150666008041444212760) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869901) (lf 81368088477704) (lf 6241869901) (lf 6241869901)) (node (lf 8389615675) (lf 990893079265738760) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1105927) (lf 3219847) (lf 81369766330388) (lf 1105927)) (node (lf 10805780625) (lf 1135009371618508858) (lf 10805780625) (lf 10805780625)) (node (lf 614467) (lf 927841584031383592) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 122609103093796) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 3309875) (lf 97862440861732) (lf 112710479093893)) (node (lf 1941645) (lf 783705504831881232) (lf 1941645) (lf 1941645)) (node (lf 13758980237) (lf 8043699249423435006004) (lf 13758980237) (lf 13758980237)) (node (lf 7449731119) (lf 122608834625596) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537345173) (lf 3178857) (lf 990883183661350950) (lf 10537345173)) (node (lf 64325255864341) (lf 1080947480969150488) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 1080976068271767624) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 81367887151112) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8043618171440365453450) (lf 734172511369134104) (lf 108857557303356) (lf 8043618171440365453450)) (node (lf 136901614297241) (lf 7527055294175667142684) (lf 136901614297241) (lf 136901614297241)) (node (lf 16980353229) (lf 115461539381256) (lf 16980353229) (lf 16980353229)) (node (lf 70926889558125) (lf 1098987168514752520) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 22541666230281) (lf 3178765) (lf 6789203541226405904404) (lf 22541666230281)) (node (lf 10773348921001831055364) (lf 138549404860488) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023109831) (lf 113254932742184) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465828) (lf 860288695038050342) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13892706439) (lf 3350935) (lf 120952453562404) (lf 13892706439)) (node (lf 96218744414351) (lf 8855274904083629555728) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770998051014) (lf 9150449851752004452406) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507192107241) (lf 111063492919370) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838659591) (lf 3539313) (lf 1062942977796046890) (lf 5838659591)) (node (lf 134152768102548) (lf 9297978751853001097240) (lf 134152768102548) (lf 134152768102548)) (node (lf 5973401673) (lf 1135039055815114824) (lf 5973401673) (lf 5973401673)) (node (lf 16577781943) (lf 5905874952) (lf 16577781943) (lf 16577781943))) (node (node (lf 86322065875085) (lf 864776894858919964) (lf 1099008059235991612) (lf 86322065875085)) (node (lf 32439015923739) (lf 8855274910680699322396) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 860278797688422412) (lf 942181) (lf 942181)) (node (lf 141304224719069) (lf 6124985642184786214924) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10403029131) (lf 3424537) (lf 945837291111677972) (lf 10403029131)) (node (lf 1035927981531652258) (lf 1117024659922944112) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047028745) (lf 1117024657037197352) (lf 7047028745) (lf 7047028745)) (node (lf 16040943819) (lf 1062972118746890278) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570224147) (lf 3260747) (lf 1099005860212703268) (lf 5570224147)) (node (lf 92484965266054652776169490) (lf 7896125277042280857616) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 630801) (lf 9298023806540972556346) (lf 630801) (lf 630801)) (node (lf 16443662515) (lf 122610311200856) (lf 16443662515) (lf 16443662515))) (node (node (lf 48929945329673) (lf 3416479) (lf 1098976173398622258) (lf 48929945329673)) (node (lf 100617327796375) (lf 1080947480969412632) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 8855401038958056620110) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775554745) (lf 891806189405683720) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 221207) (lf 131952334995496) (lf 1062970465587003480) (lf 221207)) (node (lf 35738222026781) (lf 1134992876326420508) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 1099000914021089292) (lf 1990819) (lf 1990819)) (node (lf 2105583) (lf 7453232280287582666764) (lf 2105583) (lf 2105583)))))) (node (node (node (node (node (lf 286725) (lf 2056415) (lf 765688906493804556) (lf 286725)) (node (lf 1319063) (lf 95668450951214) (lf 9003056064037875679324) (lf 1319063)) (node (lf 35738221977629) (lf 9150503880653881835548) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047258149) (lf 1004396185324437524) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476885643) (lf 3522845) (lf 1098959680723976212) (lf 11476885643)) (node (lf 22542605918217) (lf 7084234350616960499728) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918146) (lf 864786790799114286) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9224444023324234301610) (lf 122606955724842) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 3162451) (lf 8560054953404329705510) (lf 12013707411)) (node (lf 100617462112403) (lf 7896134284241535614992) (lf 100617462112403) (lf 100617462112403)) (node (lf 925713) (lf 1135009369000837178) (lf 925713) (lf 925713)) (node (lf 16309182643) (lf 134153237332056) (lf 16309182643) (lf 16309182643))) (node (node (lf 84628054252196339615170568) (lf 3383707) (lf 909828284765143096) (lf 84628054252196339615170568)) (node (lf 9076653868811560468630) (lf 8043699234030272217112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696388194831515674) (lf 9298239990318203011150) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141303956185273) (lf 909824986230177800) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 729663413244969092) (lf 1056881) (lf 909804096448970764) (lf 729663413244969092)) (node (lf 4362346525) (lf 981884785264377910) (lf 4362346525) (lf 4362346525)) (node (lf 1564847) (lf 819754091852234792) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 105014500835364) (lf 6912794663) (lf 6912794663))) (node (node (lf 112709673787531) (lf 3260715) (lf 909818389160312868) (lf 112709673787531)) (node (lf 10994736874783047434250) (lf 9297861653864642740240) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7315497035) (lf 864790089333997620) (lf 7315497035) (lf 7315497035)) (node (lf 16175177957) (lf 1062954527366152242) (lf 16175177957) (lf 16175177957))) (node (node (lf 10182836929063844724740) (lf 3408225) (lf 91265371176998) (lf 10182836929063844724740)) (node (lf 33538661834789) (lf 8043483061248158040088) (lf 33538661834789) (lf 33538661834789)) (node (lf 1810643) (lf 9150503900445091135552) (lf 1810643) (lf 1810643)) (node (lf 139104664576181) (lf 828739301008310280) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3959644179) (lf 810737552788455440) (lf 8707809059874974351416) (lf 3959644179)) (node (lf 66524279119913) (lf 864776894657396764) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369933) (lf 105014500835336) (lf 8389369933) (lf 8389369933)) (node (lf 16980599003) (lf 111055640952840) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4765048839) (lf 3293443) (lf 6789149498030877360148) (lf 4765048839)) (node (lf 303139) (lf 981890282822516800) (lf 303139) (lf 303139)) (node (lf 15302492292) (lf 102259413696552) (lf 15302492292) (lf 15302492292)) (node (lf 66528037642281) (lf 120959097602084) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140973575) (lf 3424567) (lf 891813885987192868) (lf 1140973575)) (node (lf 61026049810447) (lf 7600869285471334072336) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832738445) (lf 9298086853637220974644) (lf 14832738445) (lf 14832738445)) (node (lf 16040943823) (lf 127558314950716) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537312389) (lf 3195245) (lf 9003001991155533185062) (lf 10537312389)) (node (lf 93089501971846011145191444) (lf 7084360455804573614104) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 47834326425623) (lf 1080977167783411784) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986896951) (lf 1044916484389896200) (lf 7986896951) (lf 7986896951))) (node (node (lf 33537319477261) (lf 864780748853870616) (lf 1044946171204288572) (lf 33537319477261)) (node (lf 864792845495992472) (lf 810733699665920028) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827035) (lf 120959097602056) (lf 1827035) (lf 1827035)) (node (lf 68727329235005) (lf 1098993765584617480) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 79791760533807327459983364) (lf 3326221) (lf 828743699323617300) (lf 79791760533807327459983364)) (node (lf 25841275035655) (lf 1080976068271767619) (lf 25841275035655) (lf 25841275035655)) (node (lf 126457663250566) (lf 138546787188776) (lf 126457663250566) (lf 126457663250566)) (node (lf 136355549880548) (lf 909832139229970470) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1140957193) (lf 3506497) (lf 1098987168514752548) (lf 1140957193)) (node (lf 1974447) (lf 8855301925681393827856) (lf 1974447) (lf 1974447)) (node (lf 647245) (lf 1080963973643829302) (lf 647245) (lf 647245)) (node (lf 17248952557) (lf 1062972121162809418) (lf 17248952557) (lf 17248952557))) (node (node (lf 14429659287) (lf 3342709) (lf 8560118010396182773810) (lf 14429659287)) (node (lf 65424633258023) (lf 864774696171208728) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882073) (lf 9150512914241415659596) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528306077785) (lf 765703198936973320) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121506840682637) (lf 981874339434151964) (lf 8560280150977884684358) (lf 121506840682637)) (node (lf 94905178124558541550600218) (lf 7600923335263932383260) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 945860934504169484) (lf 942187) (lf 942187)) (node (lf 1153060609606975708) (lf 9002677717688710758412) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 155659) (lf 2023615) (lf 7305739392490930634764) (lf 155659)) (node (lf 1269911) (lf 1080959579020197934) (lf 1269911) (lf 1269911)) (node (lf 11658630518499585720348) (lf 9298086840443081441308) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15906709733) (lf 1004411578487455764) (lf 15906709733) (lf 15906709733))) (node (node (lf 15944059559947) (lf 3490079) (lf 9002956945263654748180) (lf 15944059559947)) (node (lf 57727112241161) (lf 9150269686876188377104) (lf 57727112241161) (lf 57727112241161)) (node (lf 129206509478091) (lf 1135002771931070510) (lf 129206509478091) (lf 129206509478091)) (node (lf 13429788193594314408036) (lf 1062954526829281322) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14161436819) (lf 3342675) (lf 7453286337776762372134) (lf 14161436819)) (node (lf 102816619585683) (lf 9298086833846011674640) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033618214931) (lf 9298239979323086733370) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867061) (lf 1062970471157170268) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 101715631349909) (lf 3506559) (lf 1044936275599523896) (lf 101715631349909)) (node (lf 31339772813337) (lf 8855364980474223640600) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003407855819) (lf 9298239996915272777818) (lf 138003407855819) (lf 138003407855819)) (node (lf 1121531563521933496) (lf 1062947375842476040) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2483101701) (lf 17249050865) (lf 1062926485121859596) (lf 2483101701)) (node (lf 270361) (lf 864793393975787578) (lf 270361) (lf 270361)) (node (lf 96718788228421268288241696) (lf 927840484519739432) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257831) (lf 122607492284452) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720901) (lf 3440943) (lf 1062940778772611108) (lf 86321394720901)) (node (lf 15772016811) (lf 79169669365776) (lf 15772016811) (lf 15772016811)) (node (lf 59928551710733) (lf 918833285130944564) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484325) (lf 1004411580903374904) (lf 16980484325) (lf 16980484325))) (node (node (lf 99516071190675) (lf 3539297) (lf 1098969576328626214) (lf 99516071190675)) (node (lf 64324987412517) (lf 819738698689347608) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728661) (lf 9298140903429819285568) (lf 1728661) (lf 1728661)) (node (lf 16712114405) (lf 990868890009567240) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550643867) (lf 918823943845543952) (lf 1098979471933505592) (lf 12550643867)) (node (lf 66524816023577) (lf 1080949679992406044) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492372788972978204) (lf 122607492284424) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16846250203) (lf 127550328635400) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 11208417415) (lf 3457287) (lf 8560036929110215540756) (lf 11208417415)) (node (lf 1368227) (lf 1135012667535679552) (lf 1368227) (lf 1368227)) (node (lf 56630687948871) (lf 105557948629032) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205487820840) (lf 129757338239012) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5301985295) (lf 3359035) (lf 1044936275599491108) (lf 5301985295)) (node (lf 11142328850567594819598) (lf 7084369458605781860368) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5302214727) (lf 9150666023434607001652) (lf 5302214727) (lf 5302214727)) (node (lf 16040714415) (lf 1004418178912763974) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237015) (lf 3342701) (lf 9002812842170206535722) (lf 1237015)) (node (lf 101716973740181) (lf 8855247886883911794712) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419557713690646) (lf 1080981565829988424) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16712130803) (lf 93461307228168) (lf 16712130803) (lf 16712130803))) (node (node (lf 51131384569869) (lf 1116982327987077144) (lf 129749620555836) (lf 51131384569869)) (node (lf 1116998273120780440) (lf 9297969746852769595420) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8657805401) (lf 129755190755336) (lf 8657805401) (lf 8657805401)) (node (lf 114852675792889672658288700) (lf 134148203937800) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1138699) (lf 3178773) (lf 828743701202665492) (lf 1138699)) (node (lf 56628003266567) (lf 1080977171206242382) (lf 56628003266567) (lf 56628003266567)) (node (lf 7047028807) (lf 981897974504865832) (lf 7047028807) (lf 7047028807)) (node (lf 7449960523) (lf 105014501244966) (lf 7449960523) (lf 7449960523))) (node (node (lf 87970662170764) (lf 3211591) (lf 120952453791780) (lf 87970662170764)) (node (lf 131954281660560) (lf 927820693310603280) (lf 131954281660560) (lf 131954281660560)) (node (lf 5302198289) (lf 9150503894947532996662) (lf 5302198289) (lf 5302198289)) (node (lf 7852679251) (lf 1004423677276291154) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429642887) (lf 3449251) (lf 1044932977064640562) (lf 14429642887)) (node (lf 93696104730989123407855638) (lf 8855301930079440338968) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426767385) (lf 9150548943038434689100) (lf 66526426767385) (lf 66526426767385)) (node (lf 66527500640313) (lf 91265370996744) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 990879889489084564) (lf 100066497314856) (lf 1062960569982320714) (lf 990879889489084564)) (node (lf 138001260044443) (lf 9298023790048298139676) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 990896930777956364) (lf 1990885) (lf 1990885)) (node (lf 1056887) (lf 76971719819276) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1204357) (lf 9445859000902036996286) (lf 8560117989505461846028) (lf 1204357)) (node (lf 1237135) (lf 864790095440904244) (lf 1237135) (lf 1237135)) (node (lf 1564735) (lf 8855419025868775440412) (lf 1564735) (lf 1564735)) (node (lf 1941733) (lf 122605479329812) (lf 1941733) (lf 1941733))) (node (node (lf 9887580933094851559428) (lf 3227941) (lf 1098959680724205588) (lf 9887580933094851559428)) (node (lf 57728185999369) (lf 6715317483540607893520) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410416439435) (lf 7527091336166825705524) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314358860) (lf 1004411580500721714) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 29138736029715) (lf 3359067) (lf 9002812839971183280166) (lf 29138736029715)) (node (lf 8929043885775664726162) (lf 9298140877041540218896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12470512453668770955282) (lf 963875879145504832) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681396) (lf 1062977070374420584) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 101165338640532) (lf 10939293736) (lf 891813887195267128) (lf 101165338640532)) (node (lf 66524816023607) (lf 9298122867041077215256) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 122610311200831) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615731) (lf 909828284765110280) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 10000375941) (lf 17248952513) (lf 801722100888141844) (lf 10000375941)) (node (lf 10805813401) (lf 981886984287633466) (lf 10805813401) (lf 10805813401)) (node (lf 17248559289) (lf 864791188308672552) (lf 17248559289) (lf 17248559289)) (node (lf 16577781927) (lf 14965768228) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479126669) (lf 3162419) (lf 1044928579017981988) (lf 112710479126669)) (node (lf 1400973) (lf 1080943082922639376) (lf 1400973) (lf 1400973)) (node (lf 59929625468941) (lf 1080962874132201524) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584210991) (lf 1044940129259290680) (lf 7584210991) (lf 7584210991))) (node (node (lf 12147925139) (lf 3260771) (lf 8560199068592405823526) (lf 12147925139)) (node (lf 64325524332597) (lf 927825091356852248) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443482261) (lf 927853678659469384) (lf 16443482261) (lf 16443482261)) (node (lf 139104664461493) (lf 765693303332175880) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12550627467) (lf 1080953530431176720) (lf 8707908139066776682552) (lf 12550627467)) (node (lf 136901614297269) (lf 6862972507520915324956) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103053766861) (lf 122608834625544) (lf 139103053766861) (lf 139103053766861)) (node (lf 2072701) (lf 108857557303304) (lf 2072701) (lf 2072701)))) (node (node (node (lf 22541129293831) (lf 3260681) (lf 765693304540315668) (lf 22541129293831)) (node (lf 55528894308389) (lf 131948912115747) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 1116998268757737512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205353373736) (lf 1004396186532397094) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11745222795) (lf 3522875) (lf 111055640952868) (lf 11745222795)) (node (lf 16040452267) (lf 7084387473004291375120) (lf 16040452267) (lf 16040452267)) (node (lf 43435743043599) (lf 864791188845625398) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211049) (lf 1062972120894373958) (lf 7584211049) (lf 7584211049))) (node (node (lf 5838675991) (lf 3457393) (lf 93464394432554) (lf 5838675991)) (node (lf 101167217918100) (lf 7527091320773662916632) (lf 101167217918100) (lf 101167217918100)) (node (lf 1108007568553951382) (lf 1117012562409111624) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880279) (lf 108856349065224) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736280076) (lf 819744752848519196) (lf 1098999263142838332) (lf 85837127663781805736280076)) (node (lf 67624059232307) (lf 7084387479601361141788) (lf 67624059232307) (lf 67624059232307)) (node (lf 1585337443753328672) (lf 1004384090159480844) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 139105067245789) (lf 1099005860212703240) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2885902347) (lf 3293461) (lf 9002839851673342902292) (lf 2885902347)) (node (lf 127005875364007) (lf 1135024764781297750) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 1117010363385823272) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 1044940128051331110) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422724115) (lf 3162443) (lf 1044956066809085988) (lf 3422724115)) (node (lf 63225878454323) (lf 1116971880478736400) (lf 63225878454323) (lf 63225878454323)) (node (lf 630857) (lf 7600923351756606799930) (lf 630857) (lf 630857)) (node (lf 16577896691) (lf 1062972121699680338) (lf 16577896691) (lf 16577896691))) (node (node (lf 48929945346069) (lf 3219847) (lf 9002920932959310135346) (lf 48929945346069)) (node (lf 135802102669491) (lf 927825091357114392) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278171) (lf 9150666036628746534988) (lf 51133398278171) (lf 51133398278171)) (node (lf 113643749955258445145505848) (lf 1098969576328445960) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270363) (lf 112161125400616) (lf 9003056054142271029322) (lf 270363)) (node (lf 1126004372998013082) (lf 981870486714122268) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892515) (lf 1062954524816015372) (lf 1892515) (lf 1892515)) (node (lf 14093889000144529899582) (lf 6567788564747913576460) (lf 14093889000144529899582) (lf 14093889000144529899582))))) (node (node (node (node (lf 1335431) (lf 8658067521) (lf 990868890009960460) (lf 1335431)) (node (lf 1826959) (lf 1135006070465912884) (lf 1826959) (lf 1826959)) (node (lf 516143) (lf 9298239962830412316700) (lf 516143) (lf 516143)) (node (lf 7986815079) (lf 1062954525352886292) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887797112474035109892) (lf 3162407) (lf 765703198936973348) (lf 9887797112474035109892)) (node (lf 32438747488267) (lf 7526974222785304559632) (lf 32438747488267) (lf 32438747488267)) (node (lf 1053962173263995018) (lf 837768491569725492) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16980484331) (lf 122607492595762) (lf 16980484331) (lf 16980484331))) (node (node (lf 29139004465157) (lf 3539291) (lf 8560118003799113007142) (lf 29139004465157)) (node (lf 33538930286643) (lf 6862891440528599253016) (lf 33538930286643) (lf 33538930286643)) (node (lf 16309248211) (lf 1135012667535720512) (lf 16309248211) (lf 16309248211)) (node (lf 139104933028083) (lf 1099008066416705644) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1946378259) (lf 734170311808974864) (lf 8560199078488010473528) (lf 1946378259)) (node (lf 35737953542185) (lf 9298239960631389061144) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369947) (lf 105013292728328) (lf 8389369947) (lf 8389369947)) (node (lf 8255332411) (lf 1044936275599491080) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 2617319431) (lf 3227907) (lf 1044916484390027284) (lf 2617319431)) (node (lf 12953329817) (lf 105564055601216) (lf 12953329817) (lf 12953329817)) (node (lf 680003) (lf 1080963973643681832) (lf 680003) (lf 680003)) (node (lf 62129454243881) (lf 115461539381284) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13758472325) (lf 3326259) (lf 990889780730806308) (lf 13758472325)) (node (lf 15839084684) (lf 8855220860888101011472) (lf 15839084684) (lf 15839084684)) (node (lf 130306960629963) (lf 8855355988668131672116) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194347) (lf 122609640030268) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516071190661) (lf 3211625) (lf 1044926379995103270) (lf 99516071190661)) (node (lf 33538661720085) (lf 1116976278524985368) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587207) (lf 1117004865827602504) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 891794094777597960) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 89620398538776) (lf 990900775847247932) (lf 1286173)) (node (lf 106115288703129) (lf 7895990175650529263644) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832738461) (lf 122609640030216) (lf 14832738461) (lf 14832738461)) (node (lf 70926889558077) (lf 945866977925742600) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 40133852274697) (lf 3195149) (lf 801722101559345172) (lf 40133852274697)) (node (lf 88255274414891845003001860) (lf 927853684363739212) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118211393151111) (lf 117653516124200) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465828) (lf 1004403883113906214) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13892968591) (lf 3375425) (lf 127550328635428) (lf 13892968591)) (node (lf 131403384971431) (lf 9297996761853464100880) (lf 131403384971431) (lf 131403384971431)) (node (lf 999912930287337614) (lf 9298023804341949300790) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194349) (lf 122609103208522) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838921751) (lf 3178869) (lf 990885382684606506) (lf 5838921751)) (node (lf 1499191) (lf 7084387477402337886232) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 1135043453861691464) (lf 8120901719) (lf 8120901719)) (node (lf 16577650871) (lf 120952453365768) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572230805) (lf 89620667236380) (lf 9002920943954426413126) (lf 121506572230805)) (node (lf 67623924949035) (lf 9150422815860589019164) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 1004393985764278284) (lf 876647) (lf 876647)) (node (lf 141304224653533) (lf 6789068428839538032652) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11476770955) (lf 3490073) (lf 81369766526996) (lf 11476770955)) (node (lf 1035923583015338118) (lf 1135039058432458864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745161) (lf 1135039055815114792) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943787) (lf 1098983323579875366) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570256915) (lf 3293515) (lf 6567806593440074252326) (lf 5570256915)) (node (lf 92487031319406406334308386) (lf 8043699229632225706000) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7583932433) (lf 918836583665827898) (lf 7583932433) (lf 7583932433)) (node (lf 16577880275) (lf 127556167467096) (lf 16577880275) (lf 16577880275))) (node (node (lf 48932092846101) (lf 3441021) (lf 9003001997752602951730) (lf 48932092846101)) (node (lf 7010591510958326464662) (lf 1116976278525247512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696388745191374922) (lf 9298122896727891165262) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 136905775456441) (lf 93464394285064) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 221199) (lf 136350381572136) (lf 1098999263142838360) (lf 221199)) (node (lf 68723839311931) (lf 7600977378459460927516) (lf 68723839311931) (lf 68723839311931)) (node (lf 1089999768121016482) (lf 105013292859412) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 2105567) (lf 747674509863337996) (lf 2105567) (lf 2105567)))))))
set_option maxRecDepth 524288 in
private def p38934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c29a1c6850bfd4d068269001039244a21fac42307e922ae46e88aa99bb33741d583951881337662b839919b94cfe106821b03214cf65ad8b3f07262dc299dc6370c66205a99cc2ab07e50c061268300a66f08dc0c853358f520fd2685cd27180e0ff468552b9905e4ae221cc83108714cce5aa839316cd4cc631080410ca601ac997c94110b3248c42c532d849e18bc13e532b884208fc21c532981920b3a1fbc42307ed4c9e21187a907ed4c960d781f0a647206438787cea6434c6498e531f8d9a1b242ff531d849601c4154531b8cda092c03892ff05524c66451885ca62f200c3fc8790a62b35cc2cf8d78a627059c2ab5241887a19cc920930ea62308141078192a61f092c03c82a8a61b03e401a834524f64c2e939812690ef248c43b53098dd21b8440b487991ba21e2983c5f30bea1ed2918c63924614c16307862f25b14c0e41887e892a725ec4be8952a603207c21747ed818202d405487ed0096009a97fc07125454a76304929ca5fb182c336824b00e24a5415388a311254bee96c882d102d4be62e585c908d54bde3bf8787102d4bd60be8126a5e701e415348b792ea22da978c23d0e3f0354077419b8bfe1c7c35a4197832e081c0cd52ef821e14921b7c41d06dd4b0e20c92c284ff093c02982db04fd4bb61b99230a5d7020424d52e98b9248dc01381ab04414b9e28384f115f54b9646f88ad930e22b2971c20b043a03ba970c927110725f444152df847e4b760b38198a5b715b493252c18e8a4b0296cc7a50f4617fa96bc24f04fd48c61279230a5ab108421c52d38c221e1432f52d18f4e16ec3f452cf834a1612966c6b704ca0b3a270c5cb01be1382965c081093d4b263d5851f0b294b1e473892b925a24aa962c41d07264b0e11a8432a583107413286b7059e08041b852bf82ca08fc1dc8198a57b1e840d483e4a577108c3d892b98d7e205a95bc5c708461ecc40b52b58076111a958c72b0fcd07d6383810f062d07ce0f9820503e94a662f492990d294ab6303825ea553189c023845a94db06cc0134949850e24fe12e885380d2213644a884192ee214a41ec83d0c2646aa41ecf9b109a20f48cd8617235a1804865829504ba225c42089490cd624fc36c868e94cf05d4035493f8c2e46b430c91af0f8a462a3c9c7a9102d1e3e3c987fb0f1d213601790ca907b4aa47cd8619235e18042f6883d087e469430b90cb235a0a5495a849f0b12163c8d487c309621b645368a67105e1f8a41ed2a91f3618648d786010bda185c86591ad052a4ad424e92ad202600e412e889d109a243c36c8f9b08fa17b4954849f0ae218042f88895112e20f4420893f129219442ef85e10c42188c8cb911b00a6009c0788691096246a42c492b0a55b133414a825d112a20f4481847d096a4ab295ac4a3097246a43e186d904ba1a4c959d28b112d4ac628b91a4a55f24444c3887aa55b039c36c8508a5570a5412e52a99f360204809802b00de180430b90cb235a0a5412e92a7912e210443092a2a54b1f0c25b8694a54700ac25a92a181ce026a94fc2bd20254a763e28694a53717a494cc94512ea24c294bc7c30e35096e123825aa52b091c0198260a52719ac3485291848e4a3e1a08260a51b19b4348528b92d22522944c341250f1f1438d5285928a1a42422c84512c61c6a941c75f02e20e0a940c6e30dba205a93fc7050f660c6293ec0f9025149ee306834504c149e63af81710aad49de11482030bae22244c38924a4eb04a4939c89910eb254443a5271813613d434848f791ee25d442e526f8ef61e0440b526d8072111a935c1cb096e0282934c1570e8606243bb926790fe24b44b85265883a05543a283710eee23144c3896aa4c71e9c2ca5245894e491234bc62f06f2013c14046938d2e176c3495261a4c2063c0a65261820a08840c6814ca4bf19ac2558694a4bb1a14044849ca4b3177c3284007800e001492c4105820a040c110525b916e25d44af44e18d9e1382908c5cb0d9e13923f6c1dd03c602a4110810324211fae3f587f90fd9484612780c3004e07740f19210a44f094c1a99226a48b00240019244a4b31bc418052578b961382476c97511ed20ee41d88eca48f001c002832b248d495647689751279228e4ba88a2a4a723bc47c52438cda490a928c007000619b4153524f82ce0882485c8451215493600480012497188422c5249907a24fa923c3d50de20c0a45dc845117523be41e88eea48b19ac2445243928a1a52920c489247f2124454523d8d2a23fe47b89751289212642488fe913f25d444f523b917222964b488a4a473188c329486b92b221aa91bc16b02de009a91ac16d02d2009a919c16302c2009a918c053050148be2e3848d09c110c620c8430a45b020c16a82b4a4570d3c0838316a45348a41d1838b073e3102914d22919ba0e3462b522987220e9c61b5227820e1bf418b5225840e083c0f85223971615846b75221835a06c424f521d841208440f8521ba36a0d04866425d848e097290cd21b24324874871832122e5487e40087f905620fda90dd21b066e0c7c19990c2a43b0c9419d90baa433486490dd21b06560d0485c521ba1a60c9c8b45219a18a458c1979192a42f463c36c9190a42b141c576521389fa2bd2908c04f0441483e906920f005600bc7ed520fa41a3ccc0198f20a41b00b401880351e45) (ReplayFast.packedGroup 6 0x1fec40187e8a7b31a549ebc867129d4f5606086b3264a07c43f481ad0f4a0ad415f53d38eae205a9e8c7ad07ea1c063808816a79f08ec99253cd8ca64f2e92488949093212444653c98d060ad29e3c7b107ed4f1628c85951006155a9e1c1a307fa075a9ccc40b27314f063ce83e6a49f172492753bf903e4ef621887d10273258c470412d827204b401353bb9226153a9dcc13d032d4ede28c9312817b02f40a381eca76b085c0c853b3a46a0e129d8c19f03a94ebe35385fea75b02c40528026a7571d340af854ea75305941c153a7806e030a9c7c68b103616b40d2879b09061f449c78584a74b221c4c153a38e4a1f8a65cc1a90b092b2e5658cb8a743082410b8192a73f05941c2539d8c5e4b5a9cdc15703114e6640f8430a72f18e42345395842203ba9c9c1a50b4a4e463cd8584a71f23744c0538d891a165a9c5c60b26ee4acc34a5389846e04f40f65387891a13829c2c48d270706ec3d98596a70320a4218537f90da239a9bec82b08614dae0cb816507914d463088662999f1e9c2cb495d91d2257243fc87f11cd2b2e2808503199e0bb4565495b9256256a99cc6bd059d4cc63cd8582a65304a4007809ea61b085c0cc48ab9156223a982c135004d4c06423888ca5eb080c49c52f38c1e4d3296dc23726e102ae0558026a58b1b0c37552c18f364b3a95cc1710ebe49e428d8387021e0c62958c81d255b16ac2eb52a5821e1c1c18c52978f9e18243e847ed806e1fb20cdc61503354a4623b9330a5130e6c9604949805e2522934c56724d149ee01692f4a4d700c49355265873a4992925c609252d4906306928899bb18249524991873a4b6a4c7c42326d526363d292b8931701e49204989883e4ca24c3c427267125f69a88cdc92f7093c982497788324c024bac247261925be33992f292d310ec9254959806a49ea496c60d2521248e12392ac923b20ac96248eb905a4ac217ec24d05f9096612382588867106421942cd883e0b32152c24b05490aa612582a8854f092c15344558876115222dc43b08b50dc620e837084e709241394271849209c2167c41f059d0b2620f82c8891310f4244436d883a0db21b5c41d06d50f8e20d83e285a3107c16842cb883e0b2a12fc24704bd0a8e12582a284c3091c1304303849a0c0a17fc24d05fd10be20c842e885b1064216442b883210aa28ac43f0a29115e21d845688b310ec22c4513887e144a444c8eb111123a647588e891af23ac46b48cd91d6233245ac8eb1169080e4968202910b24b444248dd925a2472436c92d10d921fe496887e8023237400848db91ba236a44ec8dd1139219e46e886690b7237442d48bf91ba22fa423c923108d21964918864921b248c486404992b201224abc95912ad22c64ac88b0918725bc461491392de244a4b1c97d12f524664be891891a325f44684935930e24d2425c9871095245e4c389169223261c48848cf930e233a462c987118925464a8896291b3254446c492192d22482482c969120923ee4b488fa90c325a4430490392ee240a448c975112120e64ba8838920f25d448347f7931a1fda4c2c9910fed24ee4c487f69273263c3fb493793161fda49ac9850fed17a649b85e8926724d42f44931926617a2448c9310bd1223e49d85e8911b24e42f44203911e080a444c8910405213e4468202909722241014049909e0122008c84b0021211e42380109087210c008483f907e004241cc83900214a3e1238609251d0f9620d83e487cf106c1f3448b887a122a243c43d090d145e21f8516a6c308d49b0535b88464d6a931c5c724c510e62108438a6271724989534384a24d0a99ac42326694dee1df932aa5db18e4976537990564b0a987c673261d4bbe38392eea6ef182c94a527f84a649fa95ec41b25794aa621d92a8a593171c96442e1884e0b82272c5cb09c916462e38590a457094c91544df8b96137a26ec5cb09b9138e2e584e2870310941c04385884a0e121c3c425070d0fe621183f887e7108c1f943f188460fc2140c24f050109f6127827c8507093c141522d84a248b2189c25306250c5e129831684f7093c13d455b8b92156a2acc5c90ab1155e2e4855686ff10941bf4383884a0e0a18dc25306350c5612983148633094c18c42b584a20ad22a9c5c90aa515562e48554a6eb1b0c91745998b8e16622cac5c70b29164e2e385928b2f171c2cb5363877a4d8a93cc5c924f107d612981f4a50710949414697849e1a5a9b9c185125221f64b7887ca6e304f40c9536f8c7209fa445c88b04054db62fa873c914325bc4504915925a2452463c96f118d4dae15583f0a6d306bc0f5536790ee25929b2c0530c7211aa06dc2530f521e8c18d40d781b6035c0135363884a1d540b28382a6c320ac2eb52e789f64b9a90fc1b7243d4cce9b0933316660e5461c533387564cca9b0cb6719ae0e64627535f8c1e198a9aec1d5110f23ac4435345846a4d129adc7a907e54d663178662a6af1b0435f85fea6ab10940b2837ea6a724a44b6c96f12d94d469a8935316620e5c5975353875e0e7461b535187620e6c1d68b52a69f02d40f9533d9f5e3cc40e48f469e8b4cf47a281cd039e3c827a2cf4503923cba9a6c62f0cbd4cf679e8f2903963eb266eccdd26794d2e0d680a903d54d2641786ab0fc94d1e5bf805d15ed2d8e5b883fd16c54d1641585d7258e)) (q (ReplayFast.packedGroup 6 0x537612c94dba986026aa6cc60f29af1324223523b80060014154923b060553563db86b4a953389c6d3802f1cc201b418e94d5056e0af472a8e7b07aa182c130889911b210443e287c9295239faa6acda71bba535421184211bba369c97180e715ad5356713802f1cc20f5472a94d501c6535c15c8e7aa9af389c036831d0c164ddca63889b112e219494594d70142101434a54d7896e14d473954d59cc20f5472a8e2700da0c742138421057239ec30594c726ee0bbc44b86d3251612d434854d38d6e534616588b5130950563a2945710425052a67c12726ce1c62a66ce611cba39fc4048801084a203c2108e7b0fca1f1466f839b0f1a34d2a65c3fd19495326038809ea98f108c21386690cd60ad40448e66a98b19b498e54c390c2225a5e2c1eb03922f0e5e28bc307fe2f3aa60c767159552fe0939273124552f63b083caa97711dc310845b8082116aa5cc035296f049c939825ea96b14e473f54a78a721e32a4fc801101e1e42a4ec62d08d1526637a81010a294f960bf8126969b2d342cf8b50992b32545a48395194d01b6211842508424f94713806d1cb20c540fa941b29321bf47358e031926309c73f897502ea0eaca5a406d9c4e4f944008425101e10840368e7f065e324c613949d1cba0eb43c68acaa93b10942108e2700da39fc19786f1294e0f243b08da7005e52ba5e0c951113101b671394a7084a10845e08321293e39741e383c902ea1d843c28da71cee00bca4e825d084e10840364bc1a7ca2f047304c918a6639ca5e0c4250842324c2118c9110122004105821307aa0ffc1fe8e5519362f0415c82b70fd214d40f554b5878e3972a59d4a10791529ea538e7f0c1a389aa53ce27294e14e470154a79b4e4f9473781130432082c212817d03262cbc12b8b42a94721d444c8260a9371bc438c53e5884a1084a5383c71c4e528c3b0949b0432108c1058da7032600bca0d8e5927ca39dc3c28e7f2963183437894af8e3252b64b394ab913a09829f2ce27005e39bc2128421294e0f1c0ba94a30ec2526c213860708fe0a54491806d9136225442c924900da195c07193e4a94f528c400880f0f1a529c73785cd295314dc73954a7a936108472e94a50432082c0ca54a5a94a0e4c1cc8b46a94b2cb41ca8c28a947526c212842115960f2472e8397073630a2a50c801101e1e22a4dd49b1c4e527ea4c8e59084a1084190832f1cba39fc1e487851cde369c23f8e76a937526472c949b084610942108cf3188e0e2c72e949f0791526621184252931527e6d38e27293b0a541978e770f0a39faa4dc423084a0bcc72c9499862a506c37e8e031cfe0d14713546d8ace51b2a4bc40912ed525620d879d1269507610482112839524ea498ca707fe327aa49c403081233caa48c3ff02be1d34179838b06de25dc46288dea91b5234283948f89e22bbaa46caf509e6351aa45cbc71976101464f47018e0a1c02a44c79d0fa1521e01a8258a90b025411281d6a9071864936548182ce064aa3fc0b7047207c2a3ec02f0522183419d806b109a097aa3dc1bb0f661652a3cc82d0e561e32a3bc0d101a6009a9bfd37f086551d60d1879d07c951ce3ae8386a8e31d340af8370a8df16ac0eb546d82ae1d0c2a6546b913a223aa34c2f10e160d6a6c6c56d0ac23632a33d235004e0c1c1c14d859b0a14042788d48981b14042758c0ca8cb13c45fc54639ab214046c75457873a05543a28370972b2e54a2b54618ad615a4594545fa8be51842af8d570b3e357aa30cbf50b56354aa2fc5690aba36242cf8d8c972b15ac5ca545d82e2156aa2dc59f165551661178188a8af51546a8856d16f151562af856116fd2e562b4855d1729514e3a18772a8a315b49114c1b8b4e16a42ce8c1aa89f14642a9544d877e0642a25c22d0812207c1d0842e961b13f42738b0ca893207c3cd85a327794dc621181af044102ae11b80ab26e102f62df80bd2842009a6c2cd5b09d636129ddc15f0e9a4eec47154478d9e037c271540f82be503aa22c31d28364862a21c8d111c150eea1d8d76a6fb08d49be54418f4232e2a1fd43f161a13ac57b543f8a0613cc6a4543d89ce13f427b8aeea87713ec2808d3e8ccb19942f58666a873057c3a6820311960dbaa1bc1310282009aa1ac5190aad060e427887d030550a6a1481b5062550ce30a873ca86300fc139542983ea50a418a542f83fa060aa16c11d04460752a15c79b0fa15016a0281d4a8531c142ca5427900649fc1c1542581824c92a11c5bf018250860d5813503d9507e0ff83e4a83b03040f5541b820e0c4aa0cc1710ab1505e0b38558a82b23344c2541386260bcc8b65411835e07ba055c5bf041e058c0b09389017a02aaa07c74d06dd503600e814ca8171234a055403a8060622a05c7f90ffa50262cb821124ad501e9d281d6a80b221446a540390fa213aa00c41b119e212c1f2814f05e20e0a9ffc2110b2d4ff69248930a763146493c411982324ec29fdc8090fd14fe63d882b307ed4f4621193d0a7ef3eb4894828721b94e363d3938ca7eb3ec49f9d12d050e43829f8c88303ad4fbe0b28194a7db16f498153eb88624fa60eb93e7910a239a9f2c6d305dd4ba605792e882a3054c0a883011176210a9e0c1a327814f8e0d581ad004d4f0620293c0a7c306c40f853df846e04f498881eaa7bb06ac09a81eea7b7) (q (ReplayFast.packedGroup 6 0x1094213827b003a0c6c2fa827ca79b0c5418985f5003a0a0a93dc071013549c6211842724cb1a1404482b4a47b00bc19789229c07129c348406d80da380c21384250bd609f2911cbc124953bfe9fe86529d7319b44484e7f97a601b273dc013088d39de33984889ce700bc0168dfe9cdf14f42af92229c0701b470184469cd703dc1988ddd26ce49ea6eec60506623772733c51511e7242c4794e618c0e4f3449148458f8e211272ec60d065e097a589cb130ac22a3a72ac801084a203c2108e549cb301ac420889504b939561e783c70e661e22713c0f7065a52fa701c425084e004c13d4ddd8de2105a6d3c60d1e310246449889b107221dc0488128992318e40298282991332246488f070ed23bfa648c76f0ed63c62644ceb31d6e1d9c75c4bd3884a109c996440f8cf24b2a036c8090426103c7018bd31ce601b464484b10966129473d8ddd1cce020433c849f0a5e1652644c40f1c0601b495a840f1c0601b429c8bd31012204c40086130c2e39dc3758e7b0fc61b646448d7880db389c251806d006637742648e7b0c16531c644923d1c4e01b40198ddd099239eca638bd3097a399c00184a31ce6103c6d38e0280db128c5e98e73192239ec26484bb1bba399c039806d1136219404f81cf1cc101b62078e031c4e01b418e82610c1a52d26d3c48b0ae614bc7354c9189462f4c7398e2700da0c746488ddd097a399c6448cd38c160984959925e99132f4c6448e729923531c713860b17a639cc036831d26ee225c945869519131f247304c238036030a5e9c40f0a6a380a5dcc8931136225c4768865251649c42444a4f830201aa4eec89b10ca027a3e0c0e700d11db603c867309151d8e03992a2881f49943b6889912a201b418e8e27006a226c43b81290f82103c3b18e7e881f103c036831d299a1c6c2058e608ec7389c01a926500da0c743b18e730eda226c43b81270252224c45b840f1cde05fc72e83511cc239641fe83030dea14a473547c19c4e1d8c739860d0a6639fa3b6ce27048e25643b68e7e8ec7389c12387c11cfe25647139265006a01b418e87628f834994713803500da0c743b68763913621dc3b1476d9b4e389c01a811300da0c7410c820b084a10843b686071cee521c1488e5d0f0a064c1e7476d9c4e01b418e8260881f103c7304763991204a220bc7670e31103e3b181130846082c1098421149e39642078ddd03d607245eb83d51caa0ae45278e5908421d8c089820b0426103c0f584231bba07245eb83d507ae10945e982fb1c4e324473b860700da0c7401a82611132236420a89dd084e2ee44498247082e39eca6387c11122187430f94d0881f293c72c840f07aa334a207c76300da293c72c876d1cfe389c6488e770c0e0c7401a82611132236444988b724ca0c0c20786f5039a39ac2948e72949f293c6114cd3856e3952527ce27192239dc303806d063a1d8c01a8261113621dc93281290eda39fc7138c911cee181c036831d0ec600d4130889b080a293a611c4230eda39fc7138c911cee01b41a88e5d052653a23b6ce27192239dc303806d063a1d8c01a82611132254444d887702261c2ca66835b29ce39ac93e81c92482377415e8e7a8ec732440368e030ec60d5473b876d1cfe53341a78e591cc2389c303831d184639541ea94e1057a377401994ae98475334713806d063a0adc15c8ddd1cf64ddc3e287159132254438a476d80da0d5473f87671cdd1d8e7138c911cee181c036831d0846109421384211cba0a4c12d88972516334c1a98e611cb252a43b0876d0ec63114611897d07ae0f5409d8ba7080a39547138c911cee181c20b82b929a639eca63868ea95352a47138c911cee3974149842329d3108462254a980da334c1a98e591cba389c6488e770526398421083d529521cb462c8405174e39541058213056e536629a81f0a953389c6488e771cba0a4c2108c5699a7389c6488e771cba0a4c400880f084239fc3c5876918ad3246a5492651c4e00d4089806d063a334c2ee860d1cfe3244094886f120e14cca74873929b153a6105821303dd5366739842117de14b4735859f0a2d32467138cd30c1a39fc64894a8991307347304a4f90ee01b418e8e27006a499409481270446091c2118417084a109c21087330e7234d45278cfd19be3224a2b81a302aa232c10180cd0196211a669ccd31cfe389c036831d295200d4130889b10ee49940948c919cc2073464854cd8de2533472c526581f203dc73594e71cb1334e713806d063a52a401a82611132254444d887729b2334c72c80f70de2389c01a806d063a10942108719024e1d840ba83ce99a7389c036831d295200d4130889912a2226c43b8893120e18f4211842508425334a738e611cd649f44ba80f90e361c6428a87bf080a159c9328cd2a9cf108c21294e5821e1c1c18d54e38cf21ad2a6cc06d0e1652a4089835ca99b108c21286ed0dde0c6c0878e6aa953380c713806d063a108c21294a91cb20d3c1a981071cba39fc18d860d0dda5334a6c826111322544a718718a9b3389c014803329b23772a71c76b1cdd5336a548e5908461094083831b0dda389c03683531cfe18341a78e61063a39ec3e294cd108b211444c54cd9c4e39fc306806d063a533412d54c78cda531c72a54e19cf6398440484231002108473f87e50f8a33f2a6fd28b0d1d) (ReplayFast.packedGroup 6 0x98479e8893113622644838839112221944a885170a2a19bc338871b0e3212142be815d0f7e1d0c4ee809b1272071c063820288a7186c2fa8da11b3e091c18c831707a60ddc1b988ab1e6a3cdc14483eb1e8e18a497b88170dd2199a227c60d0dde15c428b890f113a113a226c03b009203e4a95844d007603e430686ef0886111401482610c1a22644a8871b08a61c622f4c76b1e85114e3db826f1e921ad47a187670dca3d1a137d2411e790126a9586ef088a00ec01485f3009203e4799860d04de22644a88f43089a1c643b087670cc63d1a137c60d089d02461448f470cc6198437092f6809354ac02486ef007600a400980911e663d04123860d00e609bc449844f84c211361a08f3c84df17cc334843f120e224441c85150a7a114caa54091aa5609bc2f4893b2a1a24ec306834504de17a402485f30cd21bbc2218029002610fc4878967111e145438c853d08d23df4229844f089a25640488d370d8e13727bec0130be614f42348fb70ace25d25dcc2d325ad24ee2f986ef005219ec487887911a355147aa474980e612b4a7e467b80261454aaa8f5c8bd3091c1258f630cf63d3a137c0290c1254d413782471ea909be30486690dde10fc137889100521824a9a80490be61bbc009843f120e145429e84690bd220e42298f571f6a1d062578609177225622f4c0731f4d09be01486092a6a224c4ac8f54809300ec014867900923ccc7b186092a6a3d52024c26f05e2004c00b802900761114aa986850cf219a4377843f048e1834024826101f203fc44988991b3a3d2479b88a31122254492092fd263a1c6c38c86bb0f3a20643a08283927623441f2426f80760a0c024810101f23ce2024c60d0026005c014803b088a554c37786790d0a098444c89510e321c6c40c82470cd210fc4498891120e17cc28b85150a7a1e6c23485e900923df429f8f7e80931d24123807125fa20e420f86bb02ba0334137845300921fda2f4cf831f7601c422988388507004c00b802900761114aa986850cf217cc33486ef087e3ccc7b18f4f1ea203e4304824b00e2556c15382c11eba555428a890f121622fc00885e9060209bc1af82831e99555629e853f2aa9556e2f98669087e22a4452890d108e24cc28a853d08a65552aa9d5532aaf555c19783311e65555e79c83451ea1554e18e86850cf217e42f986ef087e0c6418b83d30846554c7998f631e9e03e419e824b00e253147a988a906e624344238f4d0a2a011c29e955588d23d5aaa9c6850d0219f433c85f30cd2091c1a2860d067636847a48f371e7653141b988a51e6a24cc31195531e8d54ae01d80291e963d9407c952b1fb2182caaa552baa563f147b2803b1e9603e42218029002a19e424f85712aae241c28b85dd2aa9555e7b2803b1e9603e4014955b2aad54ae01d8f4b01f23d9401480132aba55847e78fd72a56555e437812903923ecaaa9d2f70cc554ae039824701f210fc48388392aa6555c2ee952aaac303e43039554aabf1bcc37a83e4aabb00ec7a5955b1ec954ae28a853d0a7e54aaaadc33f1f6555662578bb8aaaf03e4aaad5431f65554e317862d1eee011c7de4bb980e619ac5dc55518c5a119aaa7c12910ea218aaa6c8050b21552e2348f3e917b243445e554990661e24aa3c80b0dd52776306834113ba0982aa2c343039249f2aa1c33f039249d413055418d0a127aa9fc60329f254f69e5825caa7712d407380a0aa7301cc257809a9c0719ac36c8e02aa5301cc3359528aa6f188423b804108b139fe31084771cfd54d61a192870392259443b927caa67145c4798968aa630dcc140552f8f521f92a18c623286154b631084770ca5540623e9500aa5711a47de5529895e1222a93c373062d54969859376aa4705f44ba47378e6e1f92a2ec75f28b9548615881b707e1547608083270606547413042fdaa42177412d8893114622dc17e552185fe48ec45d889904b1547e01a83d501ee0aa445388a31176224c18185dd04c10bf617f82fd0bce003c154551d916e224a9f5c22727d5546e08086f50a2d09ae03682490846109c136826b111e20e4334806f056954660be806aaa2f003c181497391d225caa8ac95112953356412877312e623a42194075904a10ca021c24900ea010c0084bd5884610942108bd519b20ff466a55138ae6145aa88c2bd0fc9543e38c93670251543644e8958aa1717d42f78662aa13005c01080c2aa0f108c21286fd06a20c52943c6ef250d54162a7844909c5540e176866089871da438c440f8986103aa80c6d90ca153fe3368cdca9fb15cc24554f788fa1884020865100d213d422c54ef913a096aa68c25b25674acc3484e7f80825342036c06d29de132440988011cfe1bac2138421254d53bea7b94eea9f3188436c94f8a9f7109c21082eea9f311bc32854f780da4b8c21384210d5a0bbaa7ac069265e1942953c0b905dd49c603892a6a4a721949514ee38cda19ac74592711dc549361ea923aa48b133c9229253249953ce3108650a9e3494c24454ef9cfe204c400842708424b8c37582ee9ce700d47398d9ea9db03e409354eb8f92334aa74c5f9056922ae33988ab261d5386463884ea9a717cc35a54d1899e1162a66c1070635531e0ab9453297f499c0c254a5a94a309aa5ec04100d552d62fc873ca96705d4a5e54a9884a1084a5953fd8846)))) (q (q (ReplayFast.packedGroup 6 0x1e4e6c4855d1aad173e2e385cb08de133c6a2457b8e9249a42a1857b0a5e01243ff880d0f12173c2e8c52f0ba215cc2a2847f1b7d17462e485c71b1215742a245cf8b8e172c77685731b0213ac6ab457ba4d21d242a1852f009215ec3b38eed0ae6023410f820d0b8e1e4c6e280ef01ce2bca2bdcf091df215cc2e485c70abe15a46a645798af21da43b38eb48af33c243b78eba8a8b17242e38d571aa251542d0813d17f5150e2e68ede8a1f17242e586230c4239a49b28ecc88a3143c228883889af10f47728101108513562e485c70b9635246ab8d5109ae13542e885cf0af615e42a2854325e94dce2e485cb1ce24d9476853678b92172c74093651db104262e485c702114bf60838318a4d31d2493480491e2618143ff880d0a5e3bbc3c48efd0ece4bf423f8dc8a5fb3c5c2e485cb24fa14fc76993651cea372401f828f0ca6250442c856100d549f62e48d50a4d300ac6e44f178b92172c31186211e1b39d49b28ed29817240443380988e9314e470c8e110e9238842968e19011a083410a81ed095a171c2e58e130ae638340e78c0b18061ab42788c169e03181c94a4ee58ae6546a3a4c7490a5a384a3a4c66b00921d2447689450c06497c3e48e0c9c3b1bf40838353063137d62b08512926f25b449b4dcd8b9213c46a7404980923c0429992fc981b011c31384588a1b1bbc606927c80930124251850d1bea12a425a8ee50afa3c5a286c0490946171c2e592eb1dca12947868e1d1b99012678080490a1a1ffc406878924d2131c97ec5cd1e1949a60ba85c928a13c6e2e385cb099e15cc60540498ffe203478087891b9a37d42868175043e172410680ef01ce0122421c90b1085387628685351c3a05f47804ef3907e23eca944ea5845e208c2eb93530eed2e460ab822f0ac220749b985d690c70ec493447d3904649da3dfc879024514367528ef310c63c6c3df868917223b943e988070ffe20342e38f010f12143429a8f0d0fc615cc3e1855f1b2114362868f37843608340c94ec78cd612ac2b984869d4b143410d820d0a5e064a3dfc7bf1e6e37d2746cbc90b4232f23dfc7bf10c7143410d820d0a72064a3dfc7bf1e1a14d47528e1d1e363a344314ea5972212a47724e8d83923b1a431c03117223b94039809f10c621d409583431d8d2e465c88ef31d4a3a342978e1c9d4b17242e385cb0936126401085f90a493a362518fbb1bea00c47a48e8d00e217242e38b911de64bbc75280f709723c340e5809f10c621d40914fbb8b8e172c25e92ea9f6b023415f4f498b8e172c79fc0890d0a128276ac6fd063139be25d857c9ad71bac0e34b918fa63c0429f8d9d1da914367808b911e7e1f4c2e485cb0a6a14cc29384c7098a12e470e8f1b1ad63bcc6fa8f171dca143421f850f0a7e00c4039866b0c123b549b2846308ca39e430d803d04924c02286c5c90b8e14343788ef325de3a925c8cf3f0fa62e442998e6e97233c0479f8f490afa3b9429987d30ffe20342e58b909f0714cc3f24f4990221ffc3758f491efb139c2788b889e93172c5c1cb8309f62e3a5c8c7891ad6120c2af8b909ad7171c3e987ff101a3c043c48d6a9cdf1ffc4068f010f1239ba79fc7bf1e193cde15e8f16969b171c5a64dc18b92171c9774d9d8b92171c2e5846308ca17cc00d84a09ae31cac1e84d6b8abe2e626b0c8070ffe1ce43f34c0da6ce1c6a5cdc20d042a171c5cc85a1164e2ca20e2c1c50b4216ac5cd4b27829207ba589c5c90b8e35ac2cf8d7093bb17242e3859f0b5630423e9c7d313ba20443ff8b078d5a1baa4eec7d305da25fe2e485cb12fe2bf42738b0692ff17242e584f309fa358249dc86110a924e629a81928fa71f4c2e585c91afa13ac6a748d18d664fb2455c09b111f218441f47d38b92172c27885011a851efe2e68f00827304e43e747938ad21d06780867b88fa3712084c1090a4919c61b983c68cdf0ba41e84667868a097a2f4cde326ca377a2bec5c70b9614f633c8498890b20743e944538e86055c41283af0866238c43e891312da06242a784770eed113e3d981bb07ed1136205840516bd105e40f879b277909be0299396838f3034a328bf2838b516c59341c190661e420aec82f0f25011610293948053011401d8f332a5600a41a18f54809315b458940298092259401d8f3301f21bbc0148f5d1eaa551443789070a2a19ec29f8f570c5a3d84048c605082d012601d8f33005221dc4684045809254ac2268091008a0d1430686ef088600a400a93771126226c44c890712a2145c38c8571018e127c12387411f810116014844d2a5618340489543068a091c377843f12b225d4449889b1132241c43b89510a2e145493e871b0e32055c0e281c1039620643cd80c70e861f444bf8981122623742a7858500e6211c0228dc10405031e43b890d024e159c28a4091889a54ac30686ef007600a400980912aae09844498899120e254428a87190a7a3d0c29f87671e7e52747a34091aa561834377803b0052024479d833b04c222644a885e90e31024600a803b00921134a95860d0dde110c22280290032005c009809104ba224c44c8895120e254492485150a7a3d0c29f8f3f08d2186c316826f1e8e3d243b3864f0e261b4ca6a40919b42367c06385ff0e0a54c40488f34818f367430682470dde10fc30d844f093e3d040398453063a) (q (ReplayFast.packedGroup 6 0xd493a825e9ad70cb46d74911922225aa6a8c33904bd135626a8e708bd320443ff85cb097635aa26ac2bb0c7a11cc26a85c90b9614444988ddf0a5e3eec7368e690a7e133c6a144d5857611cc08987ff0b92083410a880d0b8e18f42f48e7509aa39a47dd8ddf03da072c5fa8bf70abe167c6c08bfd0e561e222f4c2bb08e61ffc2e4880d0c7a14cc3c485e91aa2149c29f8e6c89ab0aec2398d930226172410682151cea13547408e210a5a377c0f68e6d039614fc5fa44d588e61ffc406863d0e161d9c3c484d49c433eec73485c90b8e14cc73a852d1cda14fc2b98d4c8bd33a043b38e7085770aec2a245e387fa04a22a2c5c90b963b9215dc63d0bc624c415d852f0bd10aee31e85e30a2215142f2802f0c0e091c207843f1c424d9c3778e9328aa19a4aad82bb1d993a4e2f1863d0a2215142e485cb26ca0af471093670dde10fc31e85e30a2215142f2802f0c0e091c2078e7d28aa19a4335955b1cd138862f1863d1bad178e2f193729c2300bc9554dfd86e60f222f1c5e5005e0a5430385c90b9605f471385e31b8217a407c94b7067e38825cdd2731cad1d960178943113a4aaa15dc6730cd63a0c15d8ed68c3b03e49f2450f89d631c2207c6230c42179420782951c21103e3118621081e178c287863d1c220cb4197861d1261103ea7e847f0c42188c10d87ff041a203431e840f0bbe06643c881810ede2dfa207d4fd0c42188c10d87ff041a203431e840f022605f40c9876526ce1e243b38b3e8ecb103c28786fd0eca0cfc70847658c461884287831d0c3617242e58dfd1cca17861b98317003a54c2207d4fd08fe1884311863d1262103c2f0861d8a724d9a2f0c63d1c2200bc922893129fa17642f0876704ba22644a894d50ec9178e2e485cb0c39143e31086230a1e4dca2e8c29504bd143e28786210c463a4c9b387670bc6203431e87ff0f12174449881430a6a2e6a2e8c50f0c42188c74993670ece178c406863d0ffe1e2408985d11e6e149c5cdcb9b1e2d174628786210c463a4c9b387670bb2178438c896510ee17a470880f91cad143e75e86230c42203431e87ff1d261e249b387670a2224c42a285351f763c5c2e8850e9d7b18843118ebc9d271884311863d1d26375c75ec17d0bc93a4e70886230c42179423f85d90c7a00bc14a825f113621dc42c806b001a375c72bc035024d388675e8dfda6ca398a6d4d28b0d191d9629a8f168c3b3a5c9b28e5a8bd317242e58e6d26ca3b3a2f2c5c90b9636dc9b28da88bc71c2c31086230ffe203431e878929824dca2efc5c90b963abc9b28e5e881f03fc6eb89310a2201242e3861b0bca178c31186211c224d9c2a2840f0a1e177c7328e5b25f200f47038da9005e48f444982bb1cae01e441c81010a5e39b22efc0490b92172c9b282bb0c423a5c19785c7081e143c2f085df1d0601e475e83d5055248ec4518893125915162e485cb0bd103fe28880490b92172c2a286230c4217a402485450c46375c31093670c3e18742f085e30c36177c71089310b8e103c28782bb0c0e091c1a78dc1100e08541fb941b06e6364c7368e651cae398c97c8079068200f47038da904b600bc449889b1132211c451885912a203f407f930f054e01ac03483db019208ac44489850eca1c622a2c0491c42181c498834f020e37046eb85110b8e15146fe8ef9006e103c77492691d020a24a6b814d03d23c4c2b982bb1b823be421f8247100e085474983f70ce60c643768891111a224c486825d000a145aa6bc2890c0e05d46e9802f24fb00fc72c5269869e201c10a837305760fdca0d4ebb913e2142703c289052a36a22a2c2bd1bae24c428880490ffe203470387891bda1d9c2a24e218a220af46ed4e118b92172c93e4e079262144429a8df08b9f173c7684dd78a7224c26c4c6170072535a498c5111bae24c415e8e20926314446eb89311f763842498c0491d76380412395550092181c70392691c4a552c21e893124921b646c4864caab7171c2e580810941381e335866d1c223d247034ebb9d76385aaaac5331c32554e2e68e16aa9717242e386ef0de2384c9778e089db7172c77b8edb1d9e1b642678d469d73092c3018eb8aa873c7c78987c91d9554ae1d0951b830a21fc217550d9dce15cc77b4d8f9b1e307aa7ec6230c424dcaa6ac7c30e2551ae3778718a48b17242e586230c424912a32c0210299516e1b9827a929300fc4a45455a8d64aaa6c7c5a11b1d14462888f491f6a39bc2885451820e05329f6c4cf18194ef645b82fea72f133c4a288ed2a514aae30392aaa72b181c12e52459dae4d9473e457b88de4912288c57b0a6a144293ec6230c423b9671493651c71381611a882b08661d2696393608a2315ec28880490ffe20343a485331c4a385c3c487670a4e49f429f8e128e9311cc70b45119c2215ec0468049043e086c1068e0f0e9236842888e21098a385c0c980ef01ce12a4545856112fd14462e585c926ca38146d0803f051e00ac2938e13049201cc21e92690c0619ac288893d2a01144641c8511112136263b38e168e93012410d87ff0b92083440685c71c2e064c2998e250f121d9c6c48561173115ee046820d042a1d242bd8e1903da3b92934c5c90b96188c3108e0526ca383a772ce2500921ffc4068e170f121d9c4218d811d7711fc6d04d818b422fea421c5c90b8e) (ReplayFast.packedGroup 6 0x1ddab07c4f116ed583639c87e4ac17094c1c3547184ca51c2b04c6290cc1581e1328f72ac0b04bc09f9476885f089c203842eabb30ed4aec55a58bea17e436853a5823a101c111842f11c6239c43e88852b494c8e0ea93a52645580e1d08acaa4cf1ce4933560187060e040b692d6abf720143fe95faabff207408e95a38b56579a427d5a3109d57f649485d6abf71aa42de87e2abe7201440583112be60e1a28dc51b0aad57e635487e28fe320643f855f7841e498a3f8c2290fe157d62968552abe7083c1fc55f18a3e12342c855ef806e0532af6c30507e957ae2df81f2abd3093c12983808fe310343f855e78446175c494892710fa220cad2d5a503091fc62d5870f0fe2175aa02d475080a068ca0255e58c521972af1c02f10a6384293ac6cb24e9578618683f4aa370e84116811d080e546aaefc5570aa605bc23355dd84a61c1c2ff55db86120e0aaecc3092751575e1a190f4abab01441c355d38c160972ae8c17d20691fbe91b85588ef3146c98947758ef21fbc3ba55cf81c20882ae6c22915351fc6494892712da258c3b987f1264554060aa9500a55f4abca2c55cb81f2364a447c88f013d57261829282ab8f05c41c34c6989fa31a22a6c15f0a9957163fe880b0f114b8697085d6ab17158463b41f783ee562aae1c963090957069578188ab7f16ac20592c6a4cf17043f340a182aa0e7493380a0ab7b0c1499a55bb841e0e1aadcc15506dd56de00984668a9f1d0c2a7487b82aa06121b8c37110f555f6020957d29e556d62b5856d1a39499e9338188ab671f243e291b4ab633f547e184af1e6156be0178e1108ee010442955ad82e20e12a6fd4df112d0dc64628370ab57089c4bbc40b12ed246648c88e0ab4f00ccad3927aab5300cc04e95a7a9860972aabc1a5280e50aa0fbd5571e960cb47c841d983b207dc0ed4737806a09720c5c8050ffa1cda0c3c18b03f2061aad2c1fd03a9568e463836eab4333142798ac8ab3f2dd468983af1a7d567668d8ce7072a2df2acdcab709e22acaaccc3b116dd565e0278280ab2b2cf462a8395187d564e9528386ab2330ac599811d1751563e02992d69a5713ac695450f8a1e318aac6cf5d08fa43c2ac5d5571ec92c2e58584e7160156264b98776ab0f15ac2b68d5aab0b20643878772ab07055497a5581830a07f40e8557f820e0c5a9b0c10502994b1e9b092c726f555f69978068aaf7050c1ae40a18e8a1dda04ec0a10006027249bc9370eed25564b68954aaf31c3c1d19192aaef0b7c368557582160c5a75dcebb00d155ce11c81ea860703dc181555581ee17a23f6c24f0fd9135e12684d6a9a3182ca68551d8dea5472a92c0332a49547e194951ea98f159ca6344c38c0a130aa80c56b2aa9158e301950088a7158c229528786864a1aa9ac6092a6954ee015953a9c4f00d4713546f845251baa2ac50328a9272e11489ca9e2f168478b45d18c0e1742ab8c03304b9354601a8d5082bb108c0ae554580625512a7cc60329f1380e3018e02a89b08fca2652cd883e4b324c8c823132150c61479430a8eb1014a3a5399844e4e629c6c5b7271925be125896e92b3091c4ac537b905610b273cc83126f5135626a8e78aadf55bcab88a3d07fa27b2ab8c3ff08162762ab7ca2f149a10144ed4c6989e631a2ab6c0712ad719b415345898b12127aab4c49101b2137aa0cc75f2831559e314862b102d2ee63178bb8aacb184c93655618b6a55821b7c74506dd558e155844eaac31464aae4b0996122bcca7ec4f31a895236a7e948caabb06c42ca4b098a0613ac584555b86720cf47b2555580c60e64a2c554b80a21192a89c20f040e07b2a7ec5030a0213ac58554d78c62119aa6ac04d04412bee27b850309d62beaa5bc5030a0213dc580545589fa141c69e5061a8aa4184193903ca8ab0cfc19490bca7cb08e40698220a7870edc13e50e588e24392138c62304e13ade0368289050a3ada9b3c70106314be611681849823093c31c92d8939716842eb4921939617fa484c55f182116be2d78921121129d62b08a74a5570bcc1a552758d8e17fa934c80524ad49163fe88050fc548f64168788a47708e405b871e9e6f08ec96a4f1b8e661e3a78bc1a51dc93bf611481d49dcb08a40eb4ec5844e4f0a608c82328a5300601a83450a1917a637883008b9f171c5fb85ab1ab112b61a283311c5d114615d843b041a08542e385cb0c7a14b42e78c111bda3bb42888031022614cc0f68efd039617a460084ad1dbe3d2424d857d1d0e01bc782824b096e027c6018bff08a22172256c573095a300a2f4c63d0a223bf40e5863d1e3617a476f4c118a5a304476285331ddd3b1629c82bb0a7e14cc31e89310576173c2398c110b92083410a8df103da2fd40e48ec49b9b15f425a8f1098230aec23985cf1dca3732600c5c90b8e30042ce8c109dcb14fc2cd85c9041a08547728bf50a7207b2772c53f0b92171c6f4c5a11a9937362cd82bb08e6173c296820d042a18f46f485110396044c0f68113043608340c98dbf02fa2c8a2e7c52d0576173c6e694829db7167c5c64dcd9f76132440887ff0c7a1bac23984490b92172c76d853f1b9a350a2e7c2bb089214cc77e8fbb1dbe14b477685731f76173c76f4ebd81f2544a749c351062d3a0607c80f71d3539a62e485c70df61492710c4f300cd377e37e873c9b27))) (q (ReplayFast.packedGroup 6 0x9fca88880b2d020b947a6824f0c662d8caed965884ff20143fe87390fce166c93382e910165b04b5483cf0d661abc33a85892a220b9413f86d10c6250645ca880b2d522ca4b46427fadde093c402880b0d9609fcb774b638c6609f2594ce05268a0e244be83ab075a587c5b18b2892bb2574b4a56fd99b60e645b756fba24e3eac14390daadf32924b7bc4fb14815bd688c8f93050e4312b79cc4f18ca0e5c61c56f1989e31941d78b32ab17562c59f855f1671562e2b6958a8b131ce43fe88050b120d7429a87e68b1320143fe960d2d82202cb5482e52a221624978850e8b131acc357867505d20f3c39c82e92a2220143fe880b0fce143c36596ef049e09fe13f96d106e649d4651801b0b121c22287d6b50a02143ab77d68110161b2c97883cf070e0c2412985fead7b5af462a55778c6655da8a9c66b0cda454ab76c351070d44860a18196987731b4628839718753dd67ba90d12dda3d8a7bad1212dda0a147ba51219f420a1c89056ed85220a2c85756eb82fa2132b74cfcb1ede0a247ae5027896a129c81356d3a5fe4c64ab6454b82ae152a8a4d6d3229243ec1438fd4ada75b4c7b182891ee95b4e14a96d2adcf3e6c23e91aa92bb2574b4556e5846a08a45d356e380c60622b70d60f16f9114e1168452ad275a4c69e4e7780f239da7b8cf711ebe0a247e850039fe60a1c801512385220a1c8914ebb807e3aeab6fc28b21613c9679282891e615b767f9828f1fd15b6e87b828f21555b6613a83cea417482c1e74d7d8ac235f2b6bcb3518da0ebc62856d5a1d20a3c85356d3a15e0a3c87d56cf898e1f8aa88c739100a1ff4a88520b86e60d6a426c02f00ce2134130511f8fca14cc3f44f738c0e482a7a6d11f1ee63d847a6828d1ea53dceb678293050a3dcab67d6cf1f3d447e88f829705160a44856511fa23e428c14790cea23f0a54143911eada318cc96b56cf85123daab66c2891cc15a9e14396a6ad971bc438d56c99f020a247b356c78dde1c6ab62d6c51f5e3d541448f6cad8b5b1486f828f21495b16143829522555b0e1aa8192ad8318a4b5fc60f0cc15af662583fd175d5aee7cd90cb050e446ab4ec3fd2d395ae6b5c8a5109f62962b5cc4f70a022992b5bcc650abe317a63bc56918ed4b2e36392cb19455ad663196b389e23172b58c4e71a8d59feb3f8d3ead5f31942b68b32ad5b15a42b58b3ead57316c27d8c62ad531cb491e51078c9619246bb50b7a16e0a3c14a909ea16f42dc1439106ad4f00fc4295201a40211f47e656a58c16180c87856a3a07a05ec8654853805e214c12f56a1a4660662a6ec07129b95a7e305825ea7b319b403893d901355a36b4684fb0a02344ab4ec1a327d55a6e80c84a9234125ce412897308655a6640586312bbe58ba695c1a50b423bf268acd2b1a2a346a695c5011a555a5e30395a694ab168452a5695905210cab49c4f11a6d5a462ac8b94ad1f1d141b64ce399ce13c46715267900a1ff49334d1589e23452b46cd2509ee346a4aac9550db55a2e41486daad1305f483356878e5a1e2ab42c72d0f194e0641486db12ba4e02b41c47d1e595a06103821701dd59fe2b68b748a931d0c2a4567d8ada2c8ab3dc79b034a16942c15679a86a1712b3bd67707fe102c5ef567798420ff46884aeb95ae2baab24c813102219fc15a96490106088246bc41b0e8a0e441798985119a235c0fec36f03fa0f92b3ac5b30fc559ce56384eb158959c62798d1492e725cc3ba566f92e65612b36caeb081a2b0aa2ed2a528b959ae0238272acd305240f95667829257aa956c8190ada4ab256bd6631536101456b4bef8802100c5f74a99880e0fec54c566590f2250a464c8b111914c8e206932283b704740ed566387fe102c54c56618cea1ad25f4c59f17d1597e8339163065a4312b2ec72906b1596e0d783f4acb319d4393c6af0bfd062e40287270d56062c9ab5657a87a2bec576561d860a58741fa4a95acae10242058a94acaf2a9c2038accacab117c02a558184460474ac0565389d62c3ab28c0190046030a611c0131845593e2018bd8a74720143fe93a2a80b0bcca0255d38066574ab07c5012c1d59362008cf2ac970c14a905649810e58cab23c5f70bf61b42b22c3ff17b5590e1ff8bd8ac8318c42354cf98dfa0c5a651c0d509bd2fae6518cab19f210045f5563f81a6015249fc02f127d58f628e8556a3c735e42d58c049f6f478c23e846f1f6d478e7e5847123c558ee11a8229045e2c82b1cccbb0b3e32d2b1bc5c50a4e1662b1ad2ef0a7534ce699840d17d558ce33f82b4ac6350645ca562f8c62118ab16cd3317d6101467c4d2f97de168469751e1a3c247ec23b8fc899cb055c0aa8ce48e4f1c9c9a44be187f6101c2048be083b7101c21793e703b5304e2ae8c12ac5733442058bccac531cd49225579881255e29f4c227080e4fa42174bb5976a102c6414ca3ac522f341fe8ca2ac53101c1fd8bdcac4f101c2048c1e893b19f424e4c6980fa01ec1104ab398d22acc2738ab0ac4b13ac5594c778aba31da6c5d6231b1615746ad56238ad2157c6a756218abe057cb0947f18ad21fc2b0fc305266a58761078382ac3705c4aee8386ac331da48ff5617abd2288ab0ac20526694c8e3cd85a5034a4c8a65ec5a70b3e32f2b09c5a1034a49da970c5ab25c251bab08c91511cd52fe3a18157297e) (q (ReplayFast.packedGroup 6 0x234c77080770066097444d88651e923a24312857d25fe3c42312cf491d12126e251828381ce569a03bcf491d1201c446b860d1d4200cc1238d970b92172c4b582871cea4d94769843b01ce126c25184bb10c2026c788885d0cda4f64938931b2da601dc44887c50f7a1ee49bb82f50d761894141449b8c5e3d2474485c70b9615f424d8f1100364b5c16096d291a73734789860d1be2234c4b582871cea18bc2408df10c26039c10f820d0b96198437280ef0996595a469c073087a3a84019824704ba224c44d883910ca234c70c85110c26039c04d84a3256937366e68ea18b92172c01f80411e1937366f88ea11b9a12a47704dcd89463732750cdf125423b847a48e8900e214b4777843f1d414a866f8843d00e63a8643088d31d4121860198247107e21849504ea18a723862469c0f901ee234a4b5c049052a372246bc6f10dde234e7508dc11ddd230637785168dab185ca7143e3897a0dbe01c80c28693181c14a8e11279654b20fecb3d175e047461941a787220bcc3a2879d10321c3c0fe88c112d625e495583492b0a1dc43e787cd006a180c1b788d328ea0f941f181a70cda235c36a856d024621cc94585a70d21231611d81ee86df1c3c3ce881905e60e440fe89790f9a1f3c3a2896b0ee2180c46092ab2b0a0d2401a88c706da56e41b782890c46056446b86d50b5615a409196650ca107f646288cf03f95e5e9ea80df2e915e563a98552af271cbc39085feaf2308e405a81f0af1f1aa4375578d8c5a118abbbc1b92eed5e2e11b8192af1314642c95407a80e1f3abb7d76f09c55e1e30a86b4af0b0eec79b57838f5e17fc24a8596a617521c01a80f726155e060dd87b307e94cae1e2932a9307260c474843083b70e840ed577f8c2a1844375577d8d961174271577b897e5cb2bbcc3c505dd5dde0da8026aeeb0f0c0cb57738d865822934c20f042e49a42cc577184721c7ab96d72d0bfd5dbe10b855aa7ff137426f880527fd5db6aac93768f5f1eac3d785feaed71b0c92b57698c1a1f1c1a096c6aecf035427157658c561d5c2ff576385a64f52bb0c2e527a95d7e06e8026aebb4ad429d575b8dbe205abacc33d0985240e48188f8aeaf20cc375575590665cf292fc94524bd5d4e91b8554a97701ec0409256a77b20eca5d484f8ea64c4a03bc8a300ee0aa40d3883886031bd418045c38b865c5a245c66b09151a3e015806885fb1f14304868e84b30a141b0825905fa224c2f393bc81e703d407980f7109d34deb2b943d09e634daba8c4250eaa205a9d7c69d275d218e115805d10c555060449540ae93014cba4574f8cb619642ff574d9552017c596574b9692017456257498c72119aba3c06300c22a0aba2c75b0ab157c62f985ed0cc554ce3808314a95f1834a574d83975201745914c0f9ab2112c6c147038896303a37fc7030dfe205a032c065022e521a99cc62f05011be65ba8aed00ba316a37bc6f90dee205a92ac7ab2be13ad609a814701ad033e06793389d67102c695487f9d6a3acc11046d7905608d421988e312da1d0c3bb815710fe19141d78743105608d420c84f10dae381421988e311be21f4489893525f2153ca3686f30aea03e4020953290ff0ebc43f496991c6244c2a784f329e649544b457438ea21d3c2ff573787565cda393c69f0e4d5d063a185670eed5cfe1de939eae7b1d4c3c4573baa7223dca94573991c64de2b9bc05d10ff516443f93788a9f055c2b3854eae6b21fcb4a5733892e1392b98c3af26f15cbe34993d701395cb6011849eae571d4c2ac572988164faab93c635102d5c96ab3865ca4e7524c93957238c8a30cab90c24f05c149ce68f83fb1a0d04869398120ae3f5c6426e571d827a07bab8dc4632e3311a40269256ab13562421957178d661faab8ac3bf1e6d5c4e3fc88030f195c46395970f8b821faaac9c171283249e49ea9592ae1b1d841e6570b847e10e2b84c7390fd55c1e1e89282a47b1cac91e57058cb6196496c570382ca0f42b80c3d1070504ae2288048824b04ac0028124adff18b433056f38c1e17cc33b92f70cbd57661ff8ba49a5b185c26286b499ef311c5d483fd189d2f9e5f38cf7080a34b2622cba718b210146224c1f87fe307a600c60d18014a1e3049286aa6b00c4a9a55778cfe55da28dc7570a3556e61ce95b88ba300bc2e855ad8eb257623bcc7570ef1563e3af95aca7ab18e4ac740c781f2031a0a8c15502a133be2e193d4987730ec67796f31a4d33be1c983ad19dd5bce1cd8cd8addf5bccb5bd6ef07360eb466b4c7798ee5adab77cce907263472b60c6dd2d815b6e323864b2daf35542d08bf8a02312d42539010939f5b5cb6d89cf1a4d5b6e1d683b116d15abe41185d6ad5b14d41ae56a9851a0a4c8554a75a23a46c414490cc939f0eac5c54921924229d44e749218ada157c49056598c52184c3304c498536228645088e2975731245d54d099a4a34241fe8c04989331241fe8c50ac37586c93c56478a0213dc2758d64ac1b13c452c5605ad2e457aaedc6290da1449e8e691270512436aa88cbc10e394bc610785948133072c094800f0131499eb5696ae84ff0bb413f4f719e8a3dc40e782952db93dc6b62933d2006072481f8b29850e413a13fd51104fe0b9411e968125e203bc0c996472c0916267b896db052a0a1c8a1427f900a1ff4b0685892d82) (ReplayFast.packedGroup 6 0x218abd8c30506b15ebe0b38554af5b1014a4457ab841e081c0f757a98d861372908c0df24215e9e1828d96a17b0d0485e52639daa4a940869262a8a7068c11488230abe272c4948925124e25b44678883257a0754191833128a54fbe1de93eea997102c4224be1908a2f84a6555c9876e57228eed08521c20d148ee57a5af4a0d0470a57a5af4a410c1959036af4b0ca41a190c2af471f7c3ec8816af4315a42b68b48af3f1cc43c7579dab7e2ea2bcdc30507a15db61dc9354ae7f0ffca444c3787420e3c61b49778b5625dc20595c3ab862382b20c6750cee205aa2cc56d02aa0e74a2c55cf98d2573ab1ec44f0b8958b61d48c28ac371d7cb0d55c786760ccc8e846b18d621a842ff4d0f905a1e4260fc5a1258d2f76b168c1f17ba102c6874c1f87fa307aa5ac5ed2969336e2798c7096df336c5b78395071e32aaae0c16b265556be3a9963caaaf202c3fe879096bf2dcc2018b5e96df2d3c1c58b6eaa8b08cca484cfd881a33f2a97c8312a5d336e64c8b590742336aa8bd2491211541e039809aa9df40fc19490c0a9d71de42ff4aab955a0e5c55554e185824f52a5ec3d52a2e0aa225fc4bf29c5521e2b381572b82153a957c55f0762055c957854ea8bb1b0cb20532b8ea6155a943c2ab05c13c1e1cd8c928f971f2c4a9c9530db53c0e3af95c69dff08fc9f74efb830252f2527c03f0516293a775c6810b16127a76ec65b2e853b061fa92649d3b17d42f7865c9d0b21dc0924e43865e0d041a2905e9c2b3854196833f22e53856843832720c937ae3aa973e994b0554a7095b897d7068c20281d6978b1694aab4bc38d86117c2714a1f906a4caa135d45d2505096614a95ae82533b04105821304b238541358a1f025207342998efa943f14cc0f741299786287c0948809084620042108bc50fd21acc3558bc917af13ec5f54bc58a6609aa5e1c2591c2a0cfc7214a1f84d614cc12c8e150252108c105821308423bec0f781cd108b2f0c5f08bef17ad09ae12c8e150252108c21284271e0e0d0c72180350c1a21141308893113222744a88bc51e061f149438ca5143e326c6418eeb29ce3a7407b86f107aa09aa5e2c2591c2a3c1c1a18845057a2f12422ce4304b238547838343101220043db87e7108a149c7754bc584b2385409484230416084c2108bc51bd5096612c8e429b8703040f8496b8c463bfa12cc53904b25db2135c26b1d090966783842302521094a0d8e9d064e01b44048801084e096429a8efa84b318342cd87c72ed21f9c64d8c8312ce0994a77412980da086410e820b04260c7412c8e9d29ce3bac4b58efb1d8204a470a834f06a6390c43f8f07050a5da43068bb7a9de259a094ce4304b23a74a738eeb12d63bec76081cd01f20c740368219043a082c1098035025221d443b889912ca5da4783950710fe0a14a43496b9d8214cc78382591d3a539c775831d12d63c0c3e285351c2a390c422c6ef108925ae6c485331e0e096474e94e71dd637ac29a8e150062551443a8899125a390a422c60d006a52b438d42599c860bc4bcc82591df6082c7608edd1d0a0f542118213084e38540f781cd12d62eda12cc259005e370a12ccefb04163b0476e8e8507aa0c740368219043a084c12c887f06aa3c1c378892d0c1a211276ecedd00660adc6f54edd884e108c9328edd05723c0c76082f1063a53ac77d97998a665e1629a835aaedb14bc77557378d12132a9e9c5c927a55c86380831aa99f17bc35a45218dde03e4a6741b5836a14842c9566585b24b5ab2bc66b094e1a527bec41d02aa22225c1cf7d1705588610582190325578610783f4ab33207c0d285a527d556163ac8385070e0c241e8552d90465882a61c28b051e1dda9ecc7ad2bc147be3d4930285971adc13291ef05950b46132836b06da08043fa82d0834f100c0d352ab906a5e12950c1b10b764b44938c2bd03e147be464836ca05f0eb49bc50278e5a1e3a750c60b1d413c4e2f985f906325802788ca41004d3c364e48026860304041804eef8cf2127a66ccb6919b20e3c6544ee184a20afa04bc03304c2530c04b4ed3875a5662698cb9d075634c2750c0332ed93a26813902f095247ba73ac5f30bda197a724c5f70be2197a70cc5fb0be21ad26f8c5eb08d1373612897209b9350649ea958e9b2f1d541c14d47860e0dfa5e8c6130c5a198a5d2c2891c4d25ae0368423084a2e941328bd0813f00c40e4809e92d3182c95995d29287101467a49098c46194246bc423084a0d3c18947bd8ada140c471896d122621f41d785071046153c0ab974112125cdca2c8605008225a2393c7270fc91ee6336869480ef01dc724457b849601c441c40778f72012403b8dc90576181c4b5847d0f7a141c4a440778f7225ac02480771f763b846c48f110af654fa3dcc8611da61ee46e448618b92172cbc647b980ee3eec77084cf08e21ee42e58d4708e2218430987b90a0e252473a88d38c5e1982430c0770c16362478847b98f72182c3038f110dca01223dec40f0ca2250c44e8e111b911ee603b88110ffe362437580771f763b846c48f110cd61ee4369956509461a444a7889d1b9200bc12e47b992d61b9403b86d31f763b8478884a70cd61a444a288ed1b9201dc7dd8ee10b92172c1438e7526ca3b4c2678e77056e3a2203bc0771b911896369948c80ef37c46e68f130c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x28e40fb8e49302a57f43e484050b3645244f482bd27c107de1298a1f1dc2273450d805d074a100c7c2981b05e628a20c1c233134a032412985f1049e17dc2cf95fd0cbe287c77089cd143601741d281831ed65f041328a288307286c4e685f70be2197c4d2841f04a6009400c92d3077607dc5148113029a05540c1980f035228e2afec81d04a6093c12898151e9a57f450d8403081a28e4bdf89e8abfb0e2477097cb076629f44e68a290ada1dccafe4953b05226941278507305626d44a998151e9a60741d98ee12f9626a44dc899f28570994323899092a7167c3cd89a50d6e20741758253004a17c42fb8251003218f432f8a1f1dc2267cc0e89a7045e13ec4d789530d120afc04680c1134205340d2811d300a501a4a9c953285560aec1482eb0a0e60acc1684fb0b6226bac16c5f1049e17dc2c4865f1dc260749fb582b8b3616ac2d389a1135e03049f0c23b27c160a617598279346141c4fe4dc38b36167c2d389fb13ee06c46e14fb58d123ed2c12c9a70a0e286ac11c3bb2f815db6129824f2ed96086127825122020a1c85a581f8d6a0afac0ec25304a2269c201840d13565efc4d05607934a093c4f489eb2c0e275a7c6c25304a23e32b03c6472c0d606e2f885f7302a3e4c1dd865eb0330a2c8545815849e5b12be5c2532f9560462de97089dc3094c1e08ee0b0171cccbaa49218bfa094c2f885fb049e17dc78189b1076a0edc49049b184a6093c78185fd0be217ec2fb93552f8224821b3c3c314950d961ef836506ce4bd24d2c9a505ce26c2503d73f082e281abc7c73f070d3c96417978e9dc31ccc1ac4a05935a26ac1fe89a093633b844d28a051362269450289b709e629ba4d8c50709e226c2770c2e5134937361278a11a0063c947914a0d9ff23fac1438f26940f26d4bf989aa940b037c3678dcc94070a2481049d3865a07424d2c9a513a6281cc058a0504a220ac7708a11302220bc3558a03057e0234b4e859b0b421fa43d38a0c9dc3602c502882b134a274c113825304a2102c2d5981514065fcc1f98a0d0f2a56649df808d0d123b82c0ad80b140a26944e98227302a0234b4e4a0b823a01740c349a5934a166c50398171416169c2ce8a11141a20bc35587a70fd1605e06086ad1dc12696c078a03140e602c50282ed134a08c4c0a80c109fa282ac0aca073016281477086890d5628441ff879d277d604e1298a0fa3ae4374197916c940f281c507581184a609449ad580982260cc4c04580f84a60944bdf580d8d6603047704f8d9f020f547c6580b85d20bac4d28507141d60261298e1521c5601e89790e3050e3ecac02ce4320755fce0dd97f2940f140450357b787663cdaadcc8030ff65edc1fa546991d6036c1ad43f9861e0fe23b9c74502aa21f4463896d030a56e43b9811328d1600e147829521512446ba089110a9d5f5e2b097d6b00307a404093a6afff188c30382890ca51aa6354821725b504e640f813908591aa610486a9109e14bca404a77881230223d5c7ad0f625d3a354c7ab0d8620cc06e80d9043a172c53b8b070efe1e1432c898d08d2137424f86a92ff316f43f54a3193e226ac0308a30a92326844e8806113bd2c1e35586ea94ef1b0c4199491160e5244361821d0422172c97b86590cb629dc24797f90f5a5d3c9a1825307e15ff614397baaff711ec2368fb8aff31b9406f9265097a0afaa48c7ab0d86037406c821d0b96524497b865908d21374340849ea9231eac361883301b21bac353869d093e5fe4a489742aff31b0c41986eb0d3a0ae41de821d042e082410885cb102e5fe43d683f12456064abfcc8170f6a1bdc3c44cad880a32b2bfbd12509523feabfac52d0b251eae3d580dd01b2551610b8209286e064a3d5c7ab2a8a5242bf9c25304a21ecc1fc55458a32213aa48c5f714ed3c461138225135929de36180dd08d213723d5c6c31066037c1de80dd078a0f0c1c480d501b2087410b85cb091a125426d972b0f564bdc40b86eb0ea21d3c34486a70d560ae42ff844f2ade551411497f114ee3c4427e89bb0f3a26aa788c025003228647888a61146629aca488a24afe327dcbf3c4fd134529debf7882b26f2238c47088c712c625dc5088a1d145a51c453b49778b561f423d5c21709b65cac24a848d0d8620cc06f83bd01ba09ec1e283c30712035440187ab0f4e1eccbf386eb0c761a2435387af2a8a25dc3858788aa8b26844ed89d913aa27b44eb954513c925de4bb97ef94825fb627e89ac92ef08a44bb97eb94d65fa627e89baafcf1b94ba796511dc15cd630786b4a5f308b4b9a92f8ad0f20b4b4357e5906a3cdabf1c7a90b7a23aabf0c75507095f7e40e85d6ac2720740649612afbb1ea49a457db90061f9a2adc80b0ab534ae08e8d2aa8a710042d09452afb3208c4e557d782ae4be2beac3a507622b2abe9c5ab26895f4606081f2a8e30e34a3857cf88165662be6c0d509c95f2e0a183bf06ad5f2611381a503a95f1e3cd881f0f9d5f1603986730551510ea219474af87085440b57c18eaa0e02bdfc1af07e1532e1a0833f212d2f86a658be0a4ff49fc2c857bd903a584abddc02f0c164acc12e52e1903a4b82af0c30507020dfc40195e0ad0b20b4b42566b8c4e59aabdcc8030fc95b767218e14a0075b7414a9002af6f081496a57b5a29216243e496c4af6708ec21c48638c8e) (ReplayFast.packedGroup 6 0x1c3c1978a2314e2292a521c9a504a6093c1ad89211446099429a912892ef1c2c129811306620d6c50b4485830602540df956f019e221424288cf11be25e49cc891b84a228bc3ce881d28de3ed44bb448591ba22140c18095037e55bc06789a5058217c42fd8245049e0944242899b13e628bca3a93c10b5651bc14f8efd2582023448d803101ee291c15f82ef0d6a292407184a309e249ec521885d091a20e41339124890b22141298251273223844b18b9b0b5651bc77e808d02260afc34484850e16390e1ad8a151c86602485d4b9b8b561f2a538d03b1bd6053252ec4bb2249254e4d282c104a24a9c15f491b8306094404682bf0d5a45123e5d39911c2258c40f81a304a25cfc7da93ea819f060c04a81bf2ade28f406781a303062934128882b27d6023415f85850b0f29fc2808a5c8b0b0bb435697ea819f16842d48a7b14d6033c538848389e613c44dd82ed14fd033e24685cd238502560c1825304a25fcc1f983f112a61e540ce81af019e29345008a2d14f627b41c98095090616842c24483923e23a49bc4095934a033c5008953145a09940c18a4d0726094c12883f1035e27b4bf98a7b033a0f4c1278095057e02342c38407143a168424197992155120e7be825304a20f4c12787cb220a120c88547cb8c164c3c45189452cad161e113824f04a210ac88090a5225a239c987860b110a228c92f81d6812b0f4c0678a0112a628b4129825107e206bc4f68481134a09940c1824f057a161c88090a51ff64c3c98c80948b0f033c5008953145a094c12883f1035e27b415e89a504ca5fcc12785871fea073c48d4587819e060c526825304a20fc40d789ed080e28741e98a0112a628b415e8481134a09941c9824f261e19cc03c88a910ca161c3e580951fee3fe4802951f06aa3f7204ac5f10bf600cc89a86b514d60bb404a89ba8f97093c7f490a3216207241aa90348b0f0f4c98788a31126229c45d88a910ca033c0c18a4d04a609441f881af13da101c50e8a0112a628b415e8481134a0994bf9824f0e160d6c2c390a11fd2491c0e791350b8a42ba2c3c253049e24b492380331fed033e129825107e206bc0ce89530306269406795fd2e5209943e589db0726161c5cd82bd04a609441f881af0306276c20489d52fe641447fe84c70b893ff6129824f04a2444488290ab223a3df433680790f8a547c8a3835520992e6ebf98b9b13cd161e0c1825304a20fc40d780cf2bfa254cb9487cb13b60e4c4d297f313ce09940ce83f30f2a0f4c15f858709022e6e2cf891d12324e422c3c9db08122754129824f04a2161c7f48ff71fea3ff489c8ff90ce601e445388a32a3e22ec4498fdd06aa4014923892c8b0f276c20489a513ce094c127825117364004019909f2206443c038931d0bb61ae4a8e80970b0e262445a891ea13f093c128930f20a2246e48d9104a0a3167c4f35001849e094484f930f214d2e6e4f3824f1152228c432889312362e6c2cf90aa973717c42fd824f00663c0489a86b513c21b942d19142923713142e247cb934a060c129825107e206bc06795fd12a65ca413283f30f2a5fcc127840b148e16945cd9051057e246c80087cb1fd213148a247cb84a6093c12887cb1fee3fd47fe867300f2547c29a8fdc8f97102c20689a50066451435691351492219435b881b11363c0449687caa28b17c42fd8a410d6a025417689aca273093c1288ff5261e3ff289ac9a50582093c12884a30d5a0bbc071927b013601cc88150018bfa17c42fd85f72ef5246e128840b2fe6291c2d289a504a60fc40d795fd12a65ca413283d30bfa17c42fd824f0bee44148559001268201c401990af1126226c45188652f8a4c7496091350d72246cb9688b10946262404d50af849e42ac8008033125a14e48a35051857a3df6bf98253049e09448579115221245147be91390ce601e4a8f853520a12e6ebf981830816291c2d2840d12a6094c12883f1035e5ca434487c5057e442c5cd8f1105da02e4524868b1481442e1278251220a14cc8854b9b849e2e6c855853321613df62fe85f10bf617dc7be4b9b8cda094434482bf011a094c127860b1736444429991169efb1304b964b9bafe6060c523825304a20fc40ce83f30f2a0f4c4d2924d0b06247c44381d32a3e00d407b80cb04c23df45cd524d8dea4934a8e57299446102c4eb55fd93e6102c4e840cf83062694afe80cf04ca5ca2afec25304a20fc40d783f30f2a254cbf98a23144e57f44eb40cf849e4294129910d12a6060cb9480cf063a0e341979119225e0f243c296c4ae53094c12883f1035e0fcc3ca97f313e627ec4e895fd844e1694acc8fb5277d033e0c197f304a609441f9879507e206bc12780cf13b627544f383930b3e44a409c84838e165e12067c24f04a2094c1f8821107e620143ca97f3030617f42f885fb0bee033c89685ab225256ec52384c514825cb4892848324ae290aaddc227277d033e2d581832fe6094c12883f10d120afc046819d019e291c40f9728819f060c129825107e60fc434482bf011a084440289a52b3256ec44088ad122e033c9608a430902495aaddc08d033a075c0ec822302264c444e3418385d2060a7b5c253049e608a4a9c253049e09441f983f1100656ea0fbc20725a9060e17581831376141c53f4183b0520bac1278953136e08cc0c18a792fe6)) (q (ReplayFast.packedGroup 6 0x187c3e686050905168e500818313e61c4411a93be8b0f16943e5458591f639da241c43d0f3a51d49e087cd0de219cc424876c8553099c15482ed0b0d0aa608f8267017202540c182a92ade120c51784032cce285a241c40907fe24ca154c2670be217dca81981484d308d411789c684cf047c04a8183134a0b0412882ef302e1ab4ab782bf011a099c4ed89ed1342207c06482310862239c436949101d1099e04a89a50582060c177811f302e099c12886ad057e0234ab786d30946033c7888269147a26ec0d180c90552120c0749821140e1db447f86928907060c526825310d221ac44188e503a210ac0898389073e0d5c50e42a9934a09a44dd80c9012a060c78882c105de047cc0b82510d5a0afc046956f055203a443488831e2d0aa604a8269134a0b040c182ef023e605c133956f0d5a1b4c25180cf3042281c349894511da120c73b4269830602544d282c105de047cc0b82672ade09a44d682a9134a26b40648a2f03463c44160825105de1ab415f808d01d221a4441896312350aa60308a3e84d3060c7888095134a0b04177811f302e099c12886ad057e0234ab784a3019e4e64acc88e710da2e6c4d580c901d2608433980790eda48fc1544267830655bc4f98a0113e22e6c4e8411f819e02540c18269023e27cc50089f113f6211c4fb85a30f96274413389a30462129ca2442678be217ec12882ed016a607a08fc0cf012a047c17687970fa1047ebf581830b0a099c08f83ff2fd9099e1338a408b0b269416082ef069a26bc2818a50869b120425484a7069a0af42c2434d84a20afc372834c84d309a40c18a412fda1f460c18a410d6b0bb427d8a4884d3033c04a8183134a0b042f885fb04a209a417786b5057e02d4ab78797140227c44fb89d1094a1f2a3cbc183134a0b0417782510be217ec35a82bf016a55bc2c284a7030655bc5358a33173627822c2ca071f6109a61348a6b05da5fa2134c09505da5fc42b8818304a209a415f808d2ca206fc24283ff26fa239c470886d12c61e741ff881f13be52243cb87ce84d3025406782ed2fe21a2415e86e504d212a46e6434d849e5fdc5018fec84d3093c5198267135e1e7411888a9277d067e46e8cb8819f02540678269030655bc4d282c10be217ec128819f0b360d3417780b52f220afc0d886b50b0a0ffc1fd96671439161651e859f146d0d360c1956f05da605c13385a72fd1099e53583ff1465067e13481832ade09441a682ed302e099c15f858507fe067a133d7eb07fe099a1a6c269108e060c4d282c105de060cab785f10bf6094405a82bf0d6a0d343e88a3d081224ceb338a148fa30ffc1fd8a7b0fa22872423ca0107fe27c23e8c82b046a0ffc3d08cb9123e245c4748925123a175c4908a2c84d3060cab785f10bf609445268a2f0806285c3e882bf04d20bb4b3386b4869b06c42dc979084d3269416089ad05de1ab427e8a40819f033c04a818304d229344ed8a2f108e2694160859b0b3e169c5238a410362605c1a648478306293440e879d13e62694160824f04a21f4415f86892912260446e8cb9148e06c42da912921ba5e4414482ef0dca474a3e8c0c1016a5fba134c0cf012a09a451e89ed1266211c9be88e512ae08d450089a504a20afc3e8858514fe1adc34485f1049e29fc25f9381224a0a2486b47d184a20afc3448a01134a093c89490dd22b21f44162828905da5a2c53f4933a6fa237c11a8a01134a093c128859b1332023415f87d10d120bb44998a7e933320ac4d2841f04a6093c1288847244a3fec803900904ca0b141ef8a2d2f1e24d2423c0c1016a5faa134c183019e4df447388e110da258c1348711108e02344cc80c1016a277a503c24f27e5277e2cd89a5004a007c01180190b3e08d42d38a63135e06c406480e900ba3c344d8c2372e3926662d389e1017226844bbc50313bd211e0c180cf26fa23844b182690e2226941278251057e1a2442382350b4e278435689e912671adc9c0863d11531734893484784a20afc0c180cf26fa23844b182690e22166c12985f10bf6093c91287d105da5e4435a8847070e1d5472496c4908f06c44d2824f108e099452e48478b3e289a3e8c251057e060c4d282c1049e0bbc37296c48e23269416089d10b4e370c4fb8239302e0bba134c81f019e02540c182690fa21f3c1288689057e08d49be88e710da23742428cb90f2e1c4417680b90fe727a43ccc4fb13c11c464e8808d134a093c4d09651019203a438884c1224a0a1c86b479784a21a2415f870b134a0b0406080b505de1b4c3cb90dd22b2604c38882a12fce53423cbc79709fa16d453147978b6a26d2388c24f27ed121613389d884d3060c4d282c104a21e6c3ce8a3713b206c413382bf04d2605c2dc834da8fe0bba134c689046a207c5198e1909fa0bb45034267818202d40cfca33023f13f44d540cf812a060c4d28245037e55bc067848503fe068c0d0819f145e27c44cc93990b564d1447188e711be23844618885115a258c4bb87f30f321e5c16782cd04ca09a413382a9144222a445289b11242211c4998389142a0954388811f069925de40f825304a256ec3e786890e160afc04681d90226390a242c183012a06fcab780cf004a093c00c848511aa239c4c0939913e628bc48d879d28ea207411485ab11061f3c493870b0bae25dc5218a17280a) (q (ReplayFast.packedGroup 6 0x26a42838a288197211c154825304a202549ad826913b20b0c0658a2f05d20bac3e840cb84a6094404a935b134a032c13289f08197094c128809526b626941628a3926fa13ec13688e7146607fc06480cd019622140e842c584a6094404a935b134a0bb44d580c904d90b0e1298251012a4d6c4ec82a9134a093c35b86bd058a28e451a82eb0d560bb451782bf26fa0234b2888e7094622144c58f17224a123451b4269908e0aa404a87b7134a107c1298245049e09441508269221a42941ee82fb05e60b0c35b86bb058e0be49be88e7040605541b1911906ca1aac17682bf225a594430584a30d2a4a644a7800929550d961278a1b139a0f0c4fe8e4914fa44ac3258a5885f30be45248a1b1dc227f4724981485f3093c85280950f6e091417586ab133644b417c879e8587094c1278269221a0bcc15483df07ba26941508847083e0b0c1b282cf11660da410188230c3e05541b182eb138e44641b38a1686d322cc458820306d21fda1b2c095134a03241b286b30d560f8435a84fb136d1ad617496f887c3290417489ae86cb093c85280950f6e44b430582f90d2a253c44e8261005e3db217cc251057e128cb2882e90d690b0e129824f04d2443417982f905f60aa41ef83dd134a0a7c150841f04a220ac9be826d11ce237c06480cd110a24d439f874b05860afc896808d06ca128cb2882ed096213ec9f589e886cb093c852860b108e0aa404a87b7048a4a644ca81d113390b0e12790a5012a091435986ab057a1fcc7fd80330586267445542c3849e398c03680950b5213ec89489b7143609fcbd1426da6fa4b941674269855226941508847012a1edc20f8253048a0b1413682c3217621241b2882b26fa237c3cb826903460f8425186b3132a24d48b887470f3f182c94c4797a6fa237c46789a504da099404a83e50f3e21a435986ab0f2d21a64158253217602543db824504a20afc8b8808d0c1627444cb969d0b524a62424c9a504ca0ba4c144365934a09944f942c3934a099416182c5083e0f7417983651056187c17589f2908f08d4119822913b60ba44d0461f9056208c4138a4914fa3b8450d41fb84a6094404a935b03f6067413486b3057e02e430f89d9134206a427989e7271a278a30fc19d04a6094404a935b034606944d58a3709e64e3451a426984a6094404a935b04d228cc0d189e084d313f413442c9945e068c4ed426984d2068c4d082ed10d109a61298251012a4d6c42341fb8592269413480c903f626b417687cc8b0f187cb7b41fb934a09a406482c903f62684176858683f72694154826926fa239c44288df1056093c16190a504a6443406580cd019207ec04a825103a221242d484fb27d64d140ea808d12420cb415f86ab1435212612782a9134a0b0c7318253221a0b1c0628f03084a094404a935b083e0b0401285f7003228cc53083df126a1cfc3a183872c0229a41078165076e49844e48a19023a41220e8c24f214a094c88680950f6e091412884a30d660afc896808d017219b430581d113261a5407b8035107f4a2c41f42698592094c128809526b609a44ec8a2f1056212451986b3057e023443593ea9093094c128809526b613f4423c9ab05da13ec51c42698592094c1278095134a107c1608251108e09a417786ab057e0234b28886b109222a4114884b029e0e1c2de93da9153094c1278f0313b627949a285610abe26f46f589ea9093220446f8ee5109121ae04a89a50582094c12785f70b364f6c3f583872c02059439c8d7084d3025417682690d665ae2434c4fb13d109a617682c9012a269420f82530be2093c2fb8251057e0234b62865f1bd65f043aa826925a60e1c3f5814f0b36212c44088df03ae21269be89da908f025442382ed04ce1e5a423c9f310565b944e88095134a107c1608253049e0944177937d0d56239c15f8203011a053cb4e83870b364f6a164cf6b05d20bac7249815304d060e04a825303050aa615482eb05520b244fe82e90a0e268a164c2a904a6094404a935b05d20b243e8ca390a0e26aa164c9a50be2093c2fb82510592211c7b38f4f1ef6099414482851f1a3de432f83bb1dc21f42423c9a504a617c412785f704a2608485b865f1dc23dac3e8826521fe0bcc4d3805d13811f464eb840114250b2604a824f04a2287c73c976d1c92609485b98150802581a154c2a905921f3630f96f885930bb44d68503147d0aa6154825304a202549ad82c907fa1f34176897714091f3615482c907fa161e30f87f285930aa4128823526fa239c44285870c3e0b243cb47cb865e52c23cbc9fd0e2313ec4fb461f84ce02522c3c251216a094c8a680950f6e1b4c17686ab057e457404696510c16128c349894f113a161c4e8825b0346274a2c3c251059360847bd42a984a6094404a935b055228bc4d282c105de094c128809526b627c44d289ab0192276411486ab057e02342c382c904ca28842d188e710da03a4c10805d050e0a2c20389c521660ed450a45a384a6093c9bc902f07125f0451d4587934a26ac06488b3090721b451880e88553094c128809526b60bb451c84fb1466099e359895283071ce41ac411f8b4a50b2067c74302ae4bd204ac0cf012a060c4d28245023e128c13382a913e628044f88847103e0bb44a9879d13fa1a2435b85a32732089c2c388df11c24e04467949512c6) (ReplayFast.packedGroup 6 0x9340a84183806653720acd2cb2ecd03ee11681da819f0e849d240cd881a57fa065c2952bc5025620e943880b7088c956405787f62fba011c0cf012a056441780cb0d564b4417582ed019a008c0c187a100ae167427e89ad13464df4473834d033d015e0668023019e02540ac882f01961aac96882ed05d6094415f808d03061e840d486d30f6e269420f8245135e29044ce89f7019208cc9be88e711be21b410188cf01d24af41f3805b00ae281c07d829f107e1a4a0c1c9b509fa298a0acd6b9019f032cc068094819b05641288253012a4d6c06580cd018207ea066c25304a202549ad80cf13560afc35586b3019a28e2067c0cb04a2025406780b704d9033e1298251012a4d6c17681fa8047008c067809504a2032c05a82bf0d660bb4174825326b65be40fd83fb030609fc0fc825514de139c532425589f613c452f41f981aa495a0c1ca1b09f62862067c09504a2032c05a82bf0d6617f42f885fb0bee4884b9685bb2f21008e06784fd0a06294401198170195033e0678183012a008c41780cb134a17f42f885fb0bee26b41fd89a70d56605c968972d135e26d44d181f904ca26a412a859d1242381212ac253049e0e241d59355133d07e64d78253049e07e41ea9115094e443a0fcc9af049e094488184a72211060e0118159819606fc1298251012a4d6c3558485057d033e175802384ce008c4d2825304a202549ad89ab1472032c11d8831058233bc066c4ff1465008e04a80cb04ce5ecc1c4883104764a844d282c100465c54bdb8ee11c9233bc06680cf1352270c4f781831455033e4d286b7083e033c4d189ff13f626fc06488210e8a06a43d0822b2b05033e4d286b7083e099406789b5133e26e43d09414819f269413286b7131222c412b89a50d6e107c410874505520f5c3fb40cd934a107c4db89fd14f227345148a7d019206a41158ca507aa0332011c0950196099cbd98389106208ec95089a5083e094c1279825004626dc4fe8a79019206a40678a291e064aacbb68a7314fa27342b3815704560174a0140cf934a094c12785f702b1008e133809501965ecc418823b254260944d28253049e17dc01189a3136a1e8406789a902b30bcc13290a10682445c9699113052a3da2067c0cb012a269435b97b30712107c129824f1e064aacbb689b31372267c2b387431042191c49b4023934a032c160809504ce08ec41892a1304a33bc0ac82550ec239240fc8821134a032435b841f04a6093c78180230456060c4fd89f903521e840674023aeda009400f8023003213fc786425584aa095e27f8a6884ab032c04a883104764a840ac92ab03f313ec5124159934a03242fe85f70be217ecb96809501965ecc1c482f3055207e438882f3134a107c1298245049e094413292cd21fe428488788af11660a8414f83d904ae095421e88c704060db40ad81590e961d1c98041f9934a032404a80cb2f660e240fc822b0586099496688c906d50b0e4ff8a1f137d0aa63a282a9134a1e841ed82cb13f50aa63a28821134a1adc20f8985119a22d494484ff13ed09b635982be84d30e743b9892884cf269416082ee830701740c141d1864e41120c1c6471f1903364d2824f04a2099402e8f668197074417480cd01960aa41298251012a4d6c4d2824f030613ec28389ab134226bc4d183d508021acc13289a7222a3b8473c86d9137226444cf4183908e07441748183019a032c154825304a202549ad89a5083e28e44f489b707b20f5420080c914363b8473c8a7d194a27320e8c1830f9a060c065825304a202549ad81d1057e1acc3f983fd03f707ec51c41d184a6094404a935b0196060c0e883fd1472099c2838a0484cf094c128809526b602e40fd41d184a6094404a935b0196060c13489e88307033406582a904a6094404a935b134a0bac35582ed057e2814046818303a227644e883d504ca0e4c48e88e311be231c456836d0fea26220e8c231134a03241fe89f1123a120c473418385da094404a86ab057e594425182eb0da6033406582a904a64d6c3db89a50046093c4ed8a2f13e60f5413291150d26251447683e3098e443c88885a10ed90336065825304a202549ad89a5083e093c066818305d61aac1768a2313b628bc16489ad1e0610040648a45142e21ac49081d1076a0edc4e38a4b02ae1f4a0e8c09504a6585c1ab83590a6e4f6a0c1c0cd0196094c128809526b607441338a39145229242008a1b0766060a133c0cd0b0e03340e880cb04a6094404a935b05d2099c28389a884cf093c7b58e490a0e26ac4d184011e9a0ecc4d341d184a6093c4ed89d713d25db47b582e91e06209c4e889bd13d6268443189e4819b032c1298251012a4d6c21480cd03a227a413382bf04d313ec28389e101722812133c6b30f3107461298251012a4d6c06580cd07fa288451c81d10d6607ee27d8a3283a3094c128809526b6032c1fe8407142a24840e8859b2e110746129824f1c0a0e24be089f11c923d32066c251012a1aac21480cb04a64d6c12780cd13b2275c4e883fb10d627544908e0507120eb4be089ea819b094404a86ab0196094c9ad842907fa101c51089f1142a21ac2d189210e91032e1298251012a4d6c0fd80cb1442275c0668a231056074441786ab057e0234b4e859b0b421fa43d38a2683a3025451484fb04ce2892066c2e905d6)))) (q (q (ReplayFast.packedGroup 6 0x393c3e181090c12061425184ad01e6092426a40958122061425180951ca638a4727860904921f0c079884306ce38f46ce8e3909ab10ec4c443679ca6210c1248e4f09aa0d9a421c6ef0de2265c72044d58c4e12b64308e3886cf10f40798e530c122234448890d12be3af49258e411b8212b2079c66b0cda38f47a48e2c812b0254305860d1e3d0256089809501e637044548dc11d5a03dc01a8261113621dc784812702fa374a079c11301310256089859b012a142c29d4095868a00d404a8e6d1cfa370472d86f1295a492a04ac345006a02440c284a3012a1f0c079924b0e3a179c3b086650da61a34138d4ab129d03ce1a28035295902561a2803502263bdc4c88dc101ee1bc41b38f05030a166c2e485c70b961d842b6950b2be2049c292886f004220ec25084cb10c23b5c25e8ee708da4fb2048c04909aa218c1388289108602540798185006a0a24251834504be226444b89512516266404885e70dde26443e186d90d1926462e485c71d524bbc77b4091812226424ccc03505120d1412f889912a21bc46ee8991a4963c1204ac4d5057a0252421c04909aa09c4144809510c6210c765804910c6135404a82710512210c40887ff101a172c4c886eb0f123b0c3b38d84932313240c2484392620614264859b1322201c3ff859b0fce01240c284a31022171c25e852f0dd62664421950d28c5210e1a088429333171c78f8ee91df23c2436c857308f23552421c25b1132225c4a8928b04e71c6c2f3929c84e3135407a809482131bb437781091c8103d67298049030a166c40888070ffe171c2e58d890fc61bac727948d0f861b6405b8d8e812b0124431859b041a085404a8ddb0a22072c08981ed119a2ea46d2847f1c8902560248289012a03ce3ff85c9101a1e2463b8f08812b01241c4821b0ffe172440680950f1237b45ca876725b6210c6c0847f1b3502662cd853a812b0124144840f030a128c2cd820d042a14440e5803302260d140f68d9304be003407b80f51126226c44c889f10ee21944a8827104e6049404c841f019208ac04a80f313ba1c724cbcdc11c5d2656553859f1545264e322864917611d363a68bfc93231f1caa149898c4e4a624c0c5610ad6354a4bbc12510f2253a4a9c87f1b8a05ec70b491b82fa05fc6d948cd84c6381c1478da4919300d4b6648b189923c12435cf091c8a3a7c306803501ee1bc4a8746d5845a1b521b6c2350abe1d0c1b648499d3614fc74b457d8f861f1c76441858b8e15f44588185100e1ffc2cd87e90d5621ac42448b1830a201c3ff859b0fd2083410a9270830b23242be859b041a08542e385cb116a2c4c458979103de044c09e88cd0ac208bc0ab8953030a21f447192e7262a0bac48d944b1ad213cc58249538b8e15f445a859b041a08540f7813d119a232445887ff07120e8479b891a9193166c10682151ac22c9c46448d791ae3c224a6cec31c8a0d0478449359dbe15cc77648c582922312499cb050b3e2bfa490c7250bfd246e691859f1a51235e1978e9e919b3b6c5c348c98afa171c45ac8b31812167c60148b38b4216ac6ba48b18afa171c65e8cc0915f3a7c1968e4491573be41a28e40915312b47128e01065e3822256c4ad1d5a0cb4729486b89e230142d08d72909315f42e385cb1ac616845ff4847839a3afa2bec57d094a21222bec57d108d212642484b3057a3792434c03f00820aea431c6050c0e394a424c4b1094a3b9a423c5c70b964bac25884b31bf120fe1c28387076a0c623fbc80b0ffa1b2c36387d10f190b1675b82c48e9b590c5f1444d889a2c7c1ff8b208a9b1d342a641f7876656e4b0e83830ff207da3fac83503ee365a352c6e72eb51a6e34d86a50bfd1fce0a197748fa708bc08e85ab285e50b23e8c7310e4617fa3e6d3d528311e7e6a4856d16ed1e666a1856116ed1e5e28d962e8ee71bc430487c50cda1c6c4af88a3116e52f23b6c0d901ba50da3abc44f0635120e241816b0aa91d2e30887851bbd1d26b8183868e8f0d1482e47118ea61e3235ace11005e224c44d8895113e2164924943106be1ad236ac1572a551af63cd85a50271047e0d2811e8b0f16942c346bb8eda23b492146b58ca652cc0354695a466064a32bc05129a906ee0dd87b32bd919569f181ec8c631fe440287ab0dd5187e9b592da8bfb098c99d862f025517ee8718331217517662da81b1136116ee28c94350b6657da2d1c1a508164cc42c3891f02fe4d722c3c1a526622464ad544d9a7aa1384ba44485897619e430b862d088e004c00a846708d2127c26c97650f5e4a0440b865d105a076a241c55328321d5c18b43f98c1a0cec1498bb709850006000800d024d0f8e173926487c317dc317862d00aa009a1efc90d12990f7640587fd0f150f6e32b85d90ca90f66016951887af18c4b93436d874659bca4b436b8816570cad543698eaa564a1b3d4af0f960d1470443658f861a4a1b1c71b0bce33721a6c0350f950bee4178b0685f300c4b9d42cba1ca3d82129c253049e0edcbe042c9ac1a294a163d0b72d923d3a162c06d1c960a3471842c384265f0a154c22925c10a862148be0853f1e9cb3a426d95f634da133c1b307f1095e1db97a684ab03745e1424d87723bfa122c08107c507ee0b48d4683b712ec36a41a98b6249520cfc10711ad035e16089a501ad0266018809882a3) (q (ReplayFast.packedGroup 6 0x11b407f836106ce151c048880d04360e142e4857d28f22e542bb970b2d6d15f62e380f3027a2dec2cf8b8085770d9c1b080ff10c2399471c8285057615de2e48c768a8f024440687ff0b9205d4a538b9486cf0d841b3817f030236821b3c36110c221ac2cd8215041a203404885c9043606545ca94790b8e07140f681850ffe1e343998b4d06720c847078e0925de12f4236854286c303fc4308ed11ce20d9c70b8e45050a0ce41b08f050dca02443ff880d0b9619943c68733185e13c461943619c2e0ce401a82850b92171c305969f1126227cb3583611d3e4bbc77680f91b2607347614367822603fc4308ed1012220343ff8e450a721e341b386e50cc912b62cd88070ffe14e43f1444b88960e941cf8b6688972ccc1d08c4e869b087c10d820d042a254a07fc263069a135c07f434d8c264d6440680910ffe1e343999479043e086c10682150b8e58e41a685cd10fe391419c8e16869b184c9ac82bb81221ffc40694a681ff17349b940918122098c07f82bb009218bc30986610dca21ac07f85c90b9602449b2844b1db2183413182bb009215f43b085c71dae1f0c1a6894b12a21c4c26a86ef1d2e4bbc767434d81fe17242e5809126ca112c76c8ed70f86098c15d80490c5e184c33086d310d618340c284a30d1a189c3358ecc81ff151c43580910b36201c10d87ff0b9220341a68113089612b402487890e0615dc34d8b9525b603cc3f180ff0bfa0a5463b469b8122112c4a645778b36201c3ff85c70fce58e2256c0910896151c2e3862f0c2619842bb869b2c7211c4256469b8122112c435869b1b8a17f423687be8d371a6c23887bf8b96171c0488373069a48ac2fc862f2a62006c250852f0a851a6e048844b10d6173446b45fd9ba60cbc6d7457d812211463099358869b151c10d820d0326114402480910c5e06142cd85c708824d6433087610f0a14ec28588ab069a15dcb1c856b169915de0c2859b100e1ffcafc434d90d6166c29d8dc11e12385c1a68e9e88a3086c106819310d60244131859b0ffe1724406863d08a21e2429d8b950bfa142c6e08f091b8a3a7c26a88ab178217422a3c091030a15dc2a3857d08824d6402487bf0bfb1edc0c2859b04361724106821503261c0c5ca80f31e1207b43e188b08afb098c40a88070ffe17f4095873b0cc5151e04887ff0e6620343c4862f0aee093c0c28807088219842be834f0a5e151c384869a8afb1ccc2be46f593022e022bbc59b041a08546b086f51092044c0e681ef0aee2ff2424d5530f7f05242cd8d6109ae03ca381c47308ee371237ac5cd1d8515f62cd85c90b8e58d41ad45778b92172c3818c148a8f166c2be95428897098c40a88070ffe17f409586130f0a198a124c3d52499024643585cd08960924024886101221e143858389043608347388d951da2371414385390a5a064c77685c90b8e172c62f8c5d18ca318459985470eea08bc2bb897109a6080a225c091049201241238185094614e429688610dea39c470b8eed1da2011c01a843f01f2112c76f8f491f763a1c6f680710396223a225c8611da215cc3df85c90b8e172c637844b18e51efe1438dc48deb092402480910a721e1410d85c9041a064c5ca4249849211e433d42498122243408981850b36083410a85c70b961bd41a88849049232d408e8bf703da02dc584424982ea14b401a811308a20a2431e81850b3620443ff85c9041a08542e582490f7e2e5439580f303da132405b86eb291909266ce893502fa0922424c091121a044c2288289043608340c98b328f7f3b4449a8e6f2a7e3c1237ac52d006a044c22885c90b8e3a0437a8ba51d3e3a6c45788491d2e353495485a10f7e23d2457c21b041a171c6ce81931d3215cc5bd46f58a5a0614220844308a2103c37a8d9d115e15b40be8d6b119122be30385c70b9622bc6e2893529fa5a9a37ace81006a181c2288289081e18f41238811101a18ec4c488af1dda3a7c4b089231b2610fc37a801f112606fc44880f30cd224824c4c40f0ada5ffc464893d065a20ec74d85cf1d2d2586740821b042a044c08880350c0e0a2412385c7115e3bb476889231b2610fc023889314aa20e40378026921b18f46eb8090918336046ab48a98b3e2eb2446c2e105dd173e29f92a881e7173c2d0859f17f9025601994ae812303cc04a81850b3617242e384bb01222234b1a88a89157171c2e488a925de22ac709488d8a5e150c26bc47108da3712048c185012a12ec6c480f3012214bc2e385cb10d6150c2368e711bda3b7c7768935008e00cc03984cf09ae330c1a78e9e8a8722342678542911b171c2e58d450b9a24d2435c5cd1c8912b62e68dc4849336fc2b98dba812302546c480910dca19943b085cd0b3614ec6e08e171bda072c43540f3812221842e68ed0812b0244256809510c23b6204ac4ad01e602543ff88070b361f8c0488185094618344308e0f1dae14bc3e18ecf1da21bbc124871312be258447689072516189c76685730916003c46046279e923eec74194ff1bc51356306832f2d9512b6079809506cf0d9c2e68f0486cf091c30587ff100e166c3f183670b9a3c221b3c43b0b8e172c3e185cd1ce2385c313852f1dda1bbc1b38c0f030a128c49a8f491d0e19b494c43678b92172c6bf84eb1aa509262e481098ad2157c6a940f3812a02447148e011ca6) (ReplayFast.packedGroup 6 0x8823bac64707621dd2403c97b2e690b7e16f96328caf195c403818102fa40e2403cf5302fe3cca32bd6a31eb90e5e9148c2715960e5c61440018002195a1ebc00107ad121600084848d4b000435247ff800254ca3f6c00126c11efe00095ce8e830004b20471980025e8a389c0012e411c0e00093668e030004b9246ff800231a237bc0010dfd1b5e00086f68d370004b79467b80025d42328c00127c9189e00095668c4b0004984415d800205722fec0010e01179600093708bbf00049e845d1800226322e7c0012675172e00087ec8b93000497b457d80024bea2bbc00124dd151e00092ba820b000408245458002205a110c0010441135eba1878c881f00040ee936086cf000432b8466869b003c002809a8437306c45a420d8db24a32095c3af0dad049e5868d6709e62c0a079d4db1e01025e0e4809681e30bb41364099a6ee00cca6d409185da2b1203bc5f50bde1982024c55f1965000604880770a6600046e28049024e374a024c00100920e2410d87ff0b92083440681991b8a2e542be879080030004406804907121ffc078878d043608340cc8544800303c402480f3052200bc1c48099012201dc78484d70c1a097c44d853510ee0d3470b800128f903ce1b38da5005a391423d8049030202642a38e410c3a21bc438883b1082293c07940498256012210fc895249253ca024ce451b8a135c2078049012201dc10f820d0aee15e407745778132024403b85cb291a09b43728f050af212e46f68ea11dbd103e04c85cb081e21a414a85d10c0e214c44a80e32492189432844d78e82218426b8ed0825704ac2bb870b0b9e049e6d2860d0132024403b85350a4e36846df80350dde03e409385150a7e36dc2f288610092103c3b388cd1cc1049e07c86ef0132243c483887912be049c2b687188b9f024403b821b0ffe1724106880d0a6a064c5ca87890afb21842368db68aef024403b85331ba5130e16982be832300bc730412b88f60264048807704361ffc106880d0256130c3c485370e66064c2bb8b48825704ac23d84c30afa06422e3cd170ac22d9a2bec08d0132087c2e4820d01ce03bc5788ac50ac20f0c5444191825611ec261857d0322024403b821f041a172c26785c71bca03bc25c826c8b8f02442bc80768afb02642e485cb19620f0c3cc4579898e55922bbc0990b92158465944c38132086c2e4820d172a064c0a18cb30abe2b2a0c8c861012201dc3098191042b131c936419188f6024403b821f043617241068de301de039c578856112722a22095c21f04361ffc2e4820d042a20346d9812b02260644261887f172a11d43c888611d5d130e0958db31c66130c48d8215043e086c106887e898700bc04c84c310ae21d42a394ed1d61130e017809100ee087c10d820d042a130c2ef804100ce038c43f80e71bc2131c4bf85270a7e3ac22a3c0910a4e01da2a2c5c917290d360c0834c8a871bbc75c453195c2598c57c451185d61992256c28704b9115e017828724f9026607884571ca63b2c19f80991c49115e2568456898700bc01f828700d5115e71b834501323832079c54501e601047108456895b0d041a18367813238021b0c1752e190aee309934c8257024403b85351c1503fe23a84ac81eb004ca0640f39c8214fc2a240f1812214cc03b4099812214d403b409181ea14e415d809902ea172404880f1172a3c2419d8e44812303d415d809101e601242bc8acb02920aec079809902ea01242e485c7172a19ec46040f581e624c404c80f102fe02441a640f1813205d40798091043e086c3ff85c9041a0854406879101e902660798091043e086c3ff85c9041a085440680f10132044c3c8819501eb2e5443f409981e6375c04c40f181e602646eb80f3013204ac02480f50512181c6a883392972226c07888771cd203fa04cc0f3101a02443ff878b01ea02640248db31ba60cec3b48acb06c2050c99f436181e602443ff85c9101a1e445ca8dc481eb03cc02480911c660d8472980f51086376c28881cb2eb20cf4742896486c303cc048821b0ffe1724106880d0a721e440ca8b951c8902660798099009224c429c88630576024410f821b0b92083410a85c7033215e45ca8b9910fe3914784859f067654442e842bb81e602443ff880d0f21026607980910ffe20343c8811301320aec6e0820d043602440c8802d01e6012410f85c9042a2e5474f887f01ee0c8c093887712ca14b478486f109850aee106821b0122064407987ff0b9220343c88b951dd90266106821b0122044c0c880f300921ffc406850b013204ac14782bb06c21e44106821b01220644079804910221ffc2e48d9d172a3b4473784771e0a1bac36c8b7c86c303cc04887ff0b9220343c88b9512690aee048821b041a044c0c885c7167506162d5859f179503fe72b812501f2211a079c091043e086c106821510c20aec43f8eaf08da203404887ff0b92085410f821b041a0aec43f80ff032a2e543c6873328f2382c4308eaf030a166c2e380f32c7207b4719832d1d2a4bbc25e854281ff024443082bb1d5e085410f821b041a21fc07f8e5f101a0e143ff836106ce1e3429892271d623a54256c53f0b9e23cca4c436786c2024415d8215043e086c106887f0b922e540ba857d0cca1b9425643618122218415d8eaf042a087c10d820d08da21fa15dc3610576))) (q (ReplayFast.packedGroup 6 0xa1c71a4b07960e11ec23891bc9a431bac68bc6bf0d825e4a678d5fb1e49337e0368cdf05160a146d14cdf80da36c41438e30998b432c8d582951f3503ce01980f29987537c1304cbd85220a147b74ca5ac52329265cc26304fa173e03685ce994b4e8c9ab40d381a2034ca1b4c73a7aa18b4aea846898df1c3c3cd813898d320cc370877f0f551f363e68f0298930a1c89b4c438ff220143754afb95f62d9c1d68b7e983718144d94c17861a0c441e3487990f22ff42d08d58982b319c2d58ba8981f4464144918e98071d745954befaeee164a4c8c21313212fa686e8fad052a474a5f0c20f011648d25e1cd131a8256fc5f84bc193d24cca5dbc3ed021a0c6a351c6a30d321b9c372974313ca1f543524bb1884a48d40138221021a0e1a4f7c9ef04412eb625491c6974b31641cc8cde973b3e748d88295219928be5178b66948302dc11c92e32d02011407786511481287605b80451439281e1828a06973734e42af8d3e96e35f545cd839f074e2dc25cdcb9b15951d6e3ad863a948f05ac5234b9b87620eb45a34b99ae861eaa5b5c423044121ae183886a872f48a41cb4b4d905e1bac402911e9677181c4d94b398ff6551a595c3852f360e1a58fc607005e2c7a593d23524660f3a4d9c28f13652c86b6a8f58963f0a54abe4b1388fa3d5a586c46f08e23d82521ca432d412c2e25e9564960f3e942368faa960715b47524afb87620eac68e40798ce601e426794f127d92b662b08d3895474ad429a84ca94ff008c0134a7d884a17fc3ae85fd2c01240e26795291206142253dd0112d3529e630c844694e709440c681050076088402a8087004d29c6599856118bd29beba484632a9651ca535cf032e925062534cb952c625d247814a65965a2cc41d18b3e94c743c414b8f5c94c309f413d85eb1cf50e5e1cb8acb075a3c1a52fc44d1655297641787e494b31b5c2fe835a94ab181cae5436d9a7235046578d1306da34fa529cb8116ce2c8cbe78b7a949f15a45b84a4d8eba0e0a49cc9391671292e3ae838694931a1c2ff4a478a3a1552522d35928e5290e01b81968eef20843bb4a4181a202f251fcd8f0b56167c60b4a3d90161ff43c64a3b8c5a5d124ffc4230a8a151c4ff4a39901e08642ac4a378d0e5d9251ac137004d22f645e94989457200c5154a33ae861e22518c5ab17d128be2758b6a945b028c9744a2b8d0e1d72514d587173a15a45be4a278dae50ca4f7c01b13dd28962489256834f339c0d38d5a944700042344a21908e09ea50ec23903d9286e0be8fa094331d742a247d1876e1f443c54331a1a642e41989038942f31dc627979d18cd2856ae295570fa20f1a509c82d0cf5281e1da93a8940b0e5462142818b9e0a02241c1f50905280e0888026940319dc4ffc7ad0bfd27f69e9875b0bfd27de2798d208ebb1d743ac85fe8d9b4b9c4fb46c98582269436686c913f75e4cae249f98d0215124fbc4fd161527ce1378fb68efb1df43c1854493e311fc2398f2a93df00840b949ed8bfa48aa4f5c7050f69277e01192d913ad27764ef818113b9278e4f189eb23b61dac8e649eb8ed21dbc8e849e993d627a47d749eb93d211c48e049e988de11f47d249e7a31e11f47c949e5ae861e2a4f1d193231e1d9c8c549e193ae200cb4349df9e7a05fc7d549dd82f641fa4edcf932d12462a4ecc5271f51275e39689d5905a1f924e9c28127c648d411049d1905603ea4e6c4eb15c92726108820903dd271e40187f90f1527160f381e10441270e2e690dc9383482c1e846e38c1e1e1c371934c937f00fc03449bd846e493a4ddd193068a419a4dcd7430af926de3ed86d6936b56141e749b3807e188ca7a49af867a438a4d6c1c10f1e1854ba149aba7c608824d4c0ed01d608824d3c1a50f36501a4d1d32124f5268676a831502d219724cfd7a1159526662808998933b0acc343499b8f5e1642018c03110ee2194994465dafc20e14315865c933313ac67849978f0a198c1e883cf0c565bb24c8c8090b2d199e30680350ccd26360e5860b2b512626305860d213925fe019950692f7029c01349618ea6577a4a9c66b12d101260248aca929b5e4c26b494ba592128249cc55d0ac22cca2bdd27b0af6217249ac0f9039200c4aa7809c92630d148e849238bfa0c5a490c4eb0a02361a441c88309d6220c2808cc492371b84b04490d8d02128247ac7c90d2523ce17583c891af2b642798d00919b312421948c1955e13cc62e429b8726099414d48bface22b8245ac8b10a06594a458caf909e6352a457c7af0b2d0fbe1f782b491571e9c0de47ab88461eac2a248a180e6026244fc53f1965223e267973a809315a402444938926164a441ccb709e232c243fc2ed0cc921e62d5859f17ed06de0db8a6c90e3140cb12486b82d20442434d47701dd17ee10493b487cf5b742fd903a85370a6c1f2c8a126f107de0fb8501155e5d9cb5941f798c62adc275976718e10546bb287ee822b0c140fb40438f4208a42b696af124a245c967843d034a160c4938883119e24a4463841b10463c5c77e83e707ca557ca168073023604540a8949924ee243c02188bf28ae0c02431c5190b6251ea430c6130cc5215eb61819890a7059c0ca484981ae0b82423c04f00960882383c10f0e0e549a421c6052471205e1989554902b1ea43f34811a46e051ca89480d810e) (q (ReplayFast.packedGroup 6 0x7e2782c1692fc13c06423939c9dff4e7400e8f129df748c4acb972a9d373a6cbea8b7f074e2d222aad2792462154c2aa86372b2d3be629692789def372413d93d504fa05bcba24e9b9d363192776cf9d0f863e82774d8191eb93b9eae390db066e43d24ddc9bb21893b96865918b068246ba76fc10b06313b4e18b81f52b813b0ea3d81f52f012d6ebea83a716b53446200840d1a2134d693a84dc99f731145ee8ed30c8e2fb65f68cfb080a34d2694cedf1a3e10345f149d78e5a39144eb47838f061b5c7614d0d9a82344c2058bf09813343469483fd18113b867028d129dbf10242038bfc9db713ec2d38d5c9db32e3c08e81c69daf524c9398cba8063072c0184ed3988a2f7432396769da3473c36c91cc95cb471c81088a121bd139e27e84e715c9127637592c50939361e355818b0dd52c3e6c384f10a0e2c3a767cff10b9a3fba5d6cbad20413b367f084a920f53b2e14491d29d9351743754a7794ee32a45e4840b19813b0e3da877c9d7f2a2c2b08afc9d7b13ec5ee43e7af4a0f9a53bca771a5210345f24a77880e29da75cce2921bd2fb6b3b8bec8b0306942c04e25841e389275bc3e3057d35f627d8d7c9d631accc084eaf8a5a5e52737c7af0b292cdeaca84f1166d28ae4058a2a984f17ac9b64b2d959639bc5658c27073a2cb26e6c3192b4a1c0a6c3cb1b09e6361a085c10b1b993ab6360863a9d5346e4197916683371f542e7819a9d4b1d543c44b31965e0e2c5984e9f901e20043c54e6f876239ba74dcc2b07522cca74bd073219e0cb48b34c37874a30da743ce871d2d3a669c192a49d2f2d2c1d58ca899f333e437e8b6b821a042c5b583149c672b2c7198c2b0c8e32da719c64b2e4531b6719910718d619146364e9593f2127a5adc38d16b53106bea838f18812d4e1d2839f071a2d4a33ec67d0d02172473a4e93905a1e2a743c3a5073e2da26b3c8311acd3a16395978693f319f44fc49fb8cfa1b2c4fd4e839552141c6194e81ad5614046354b8fadc2583c2758b8e9cfb49d4bb34d658cda268a580d2e7160213cc6b24e7989fa13ec55b4de3ac8e5a4a563d5a10a0e13c45634dddaf260f7262bc23926d12dc6bff86072a79112e6ee844b1bc6329a532cb7114ca315c1d7960298af58b462b495d8d6e2572738c4df09ba511c10482172c9139be1cd8b429cdb17aca694d7d89ce35f24f2c6af13c939a62d48bfc9ccb3924b9a4e63905a2792730c82d0fcd397e3ae87189433109450c4e5b87560e4c5ae4e5784fe5982729c69f0eba09fc38c4a05940a2e92727c3e929d20c6a717c7c9039e5cba698cd31167a38bc62a4d319da634c2724c5f30bda1982722c8030ff21e2261ecc3d24c9390eaa0978124c939064058709900a1c2493a4c53839200c261ed7811e7d147e28f899a966f2cdc61e839518a538f62058cf29aff20b46bf4c1d841607aa4c9c993183a192c5d74cdbab36336c283959a9c7349d42714e3798d6141c5584e3398b634fc3238d3c9c63200c402863a9c5f0ebc63e4d7b95f65bc26bcc30507ea349e4018b2a980f35ec693840b180d34966028d7908163492716c5f9299d38a6714833f064e418a714d16f065a420a712c20703d51eae41987aa841b180c1064097867e025a0c8c29503212c7e23a8efa907f059441f477386561dca403c477163d19de33b88069c43182c3dc48b38b5222ca70cc2292561124e37e8e92837306e42494815906220523fac3bb0fe91d2e1a8874a89831304c004bb78e0a2eda0b5c16b2b5d173e13185ce9c2f18dc2a24e13881656ea20ec41d2a5904ae2b3812a9c1f1d7cac9469b8cea1a6a706d5e928cd27de4fb8ae29193188c4644e0b87622ba2704d28304ee5772703c33f068241da700c709149137e622792ee9493008c5244ded876a4e7a6f2c341065642fa6f1c3ab16910e0e1c195e924692936526824f06fd291652286629bc337846f183a31ad631b26f1cc51074e349a6f0cc2d1ad632a26efcb67023a2f8a6eec44b1855376eaf493b28b33166429388ae9baf1bdc2ab4dd3992a0e2c1d08b549b9b04341104b85875611345c24dc5aa724f5c9494dc3804651da6e0d2b520dd36fe5d48c670816313a626c5ab1a8131166228dbe974b2e945b94b8587562e145b24a05940a2d02622cc4508160ff46264dbf976657645d34c17982e0fca67ed06120fe436c196916a995b1cd49ab4c9d995a327202bc05719f936866d08fac9b7749949ec93429b6f48dc2ab4db387fa341a524d3571491228625788a0949f56d45278b6694bb5c1452e4db1810e0ad26d7cbc7194e102c65d4da5895e55948154da1a3a643741a491be970b0ff452f4ad995b215742b58b8495b32b645ba4d9d8ebe505a021c5a1008527f64fe85449b375c142e44d718f5235c26cad7432479364e41787e89b1f1b145b14d7fae8628cc3ea85449297252c2ff4d75844e10ca6b8c73914b935ae1cf83ad159535a63d48a5c9acf1e9c2a24d63900a1fa26b0d6e9300644fc14390f09aaf51fc05b80449aa33eac23e91cc85173544148828b214935467aa82851ed9303e6078d5121be0a447d74d5185260a5c7aa4c0fa31e431414a8f92851b303c86290a5051a437a607cc0f05260a148954d499e7a4124143903a885b20942164a37900628da6a3c13f025e009a69bcfaf08e63e92691c06d1b6a) (ReplayFast.packedGroup 6 0x2f2a923d25709be1b2c2344ac5a48e2b12938c9c901852c965928bf50ac22c8a8a6d231242245326e9cdd31559459e27093d522cd49be73c927524ad4456a5b911485bb0b7413d52618eda138a648d74909c2324292fd5270bea54c292ace47039637fa927ce7909c549362808a3ea48f14042818ac89717108c1894a258ad215ac5c54715804e39e4512425b8e2a096a693c3051a4e0fca921c3eb19ad48febb29416965b078c5965239878a19923bbc7430eed39c69328e708fb716fc91247018faa1f6c380405580aa009a688c05d255d2f7e6888c2108062f7a88ad11509f6484a914c3cf164e0e1a913c1f1264a36c22d6ccbb195e16b45e342a387aa0a8a6f1cde309f65ac2910c44f0e99485605480bb004d04b605480bb025927de131806d13ed482e1b993cc825b08dc0968694a38732bc27d8cb6a37b327c65383fd178d324613792791921459e26f84dd01ba5b42366c6cd1601452e2e081f2a20b084410481ea9c7b0dd41bb83ed05860882699cd33220936cea458db32c9e2ff26d9c40d0802341a3a6c74d1b6638f41e984050e99444668d8d5d08162fe2882c34121833f5c143914aa143357c2068bfa9a670d0464ec29505123dda195d111220a0cac87290a1051e43025b2d0df16bf436c3b390e2908b2d7c1fd840916c90a861448f3480af327442282a100ad32ae6998caaa2bb35742788d4a964b15ac2ae8b24a29b4f5413d8b630096139264ec2a1193a21128a2cd61226d44e62818501156d44ce2df9132a26f2abc2838c62a26b1174a0c5133827a5f4273cc0d92ebd33d61e082ee995332a45f2840119e938de73c8e36a24f0fec5ec5115a96e4452892c4e301b23bba069d681047a03bc0698192a23f2e546b04df99bf24a9288ecd13080e2fc288dc7fb2fb5445690a8d3ca227072481f47498e920f223adc45d0eb54446b6291052161255686090a1051e3d420f2c60f2dfd077e0f281df04411dde41089550eed394e21286af1ca53efe7df82872265443e306871504c12866918936f1431442e0738da28fcf008c35792d90fcd0fb611083ed1dbd442691a8386a20f07248185105864e0d047c8829523013dc67b88588a207039c7f6454fac22153a880cb5500ba2b426d9cdb31a3d43fe2268c450a63018c02e8530909f213c93c83c8968f059c2ab87fb21fd2d165a28b5107fe2d1a5dbd3fd176d43fe401880b13f93796915831702c2064a507cde5141d2ede13e8a21176e173a858cf6521fa0a3c85850e59eca0cac7a850d791b21052866c69b2e692b1665b8507158937966f290f9064e45fa85ed0cd21ae0cac85e50d7a2fa0c9c87a50cda3a245ac19790daa17f200c405880f13f92dae5b58316a16f511c91886cea16b437481d81cb1fd942ce09e93369e473c8c14b8ff2a15f0c14503880307e522ae13e85cf0f52098c036827d04f628842e7801b003a22aa855c291052e43da851c66b1c15427e2d995409ffb13cc5f94a718b4251022efc5df1ffa29c2786d2d90fc9015691980549d3f1d749cf4c419882373a618cc29186a2e8cbe78c309ba7140c54a480d81062032538c5df14e136a66d4889699af041c3814c419b5e36aa543ca8718812b0e2818ac281c30074070810a8d471a8c3958e9e992b1d44786438f992a374c5b3838f19ad34860118d20a0c3495c69a80dd08d11f1ead991bb0f8e46ca828c3eb0f693e363a88f8ca09b20cc01187ab0e052a6e0b78a9a9b5f19b47054abb83d24e9a54dc0dd2ca92a5654a966d15352ab66948dae95272ab4549840b1575361e36194ba918321c44604be1804620bc6c34b5b842e2f82286c3430a192cb609a81dd0002009a1c8c39116b62cb25b6c05d1f3922a62d588a88b8f171c2b5855d16d941165cb855f174140be17393d4a02f5424af750118e4a1cd42ff5009817602a46ed50078dfe030a802d7c1166140066328b330ace317a6ebca3b0bfe5d946eb4e0b8c164acc1304a8f9f460d1479d4a87950e0eac7054a87950e0eb45474bed97da0ec42264ffd856617fa7fcc359299a0d721c8c391165927de09985ca89cf139c4fb4ff780a6376a7b5cf6b189e30ac1d18c649feb140c5584ff18e662cc27f5c21726550136234978d009a3fa624792569fbb19b4bdd4fbb8cd65eea5a1c52709952cc65a18b312949396eb8c978c8a1b1f142864c3786ba2d425b9d4df04b9297e226856d17d911362268a5f16e60ff45b24bedacee2fb25d2c01d186d28165d28e5b14091ed634187b49dcf319c9c78c609dcb3b9c7724fb5847e20dc96a4f8d90061d3c5244f7d84124c32555caab1571288e3168a229ed735ac68e83a7194d3da67939017052a3faa7b3d3d5223525ee27180dd273902ce059897a9eb31b641ed4f578c4e17fa7a4ccbd2d75324e3ae83848d9f1b3c6494f1f98b63c4627e8aae9e1b1d4c234439d873a2cca674c399076233a2662c0e7155d2cbe6628a6394c60a4c5974ee9ad0640b2649c0df05c131065408ab9075e2ab21cecc39073a3192538d3c70bfd24e6538856b12712dfe5aa839b16fd30de00d81bd108d2d4eb00932c8e3b042c18d47178e3a177438b4b3f8902160251ac14b14692cbe1488fca87232d4c59f8391165d2d4e1d48c40966330dc5984b4396a6324c5a383931685324e1d58399192532f665e8ee89e13448c8694f07a4ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e3c7c287c51f212daeba78e4494eb44bc852832f221908f653a96a9047926de05383d11d4a0f1a36ece3d16d517862f785eb0bc11a6641786110faa1a6436e89b71ead07d60fa947b2851154601186e90c2618b437b85ff13f21544234804d1cf5150e21f8542a6c355145ca535d875610ca66ac22d0ace1d0c1d78cd4a6b7055c2b296e2a6ab0eec6e447bd8f7a5cc2743ce051a351fde3fb84e298a31bf42ff4c2d9d0e314459a83a1185940168028a64a69b28f4af24ce3a8864e6212dc60d04b5266605382ed171e34541ca899919c5491e28d9246992f0e541d08c969ac71ff46b14e59805e396272ad6211ca94d0622e94eaa67f0dec13e533b851e574299bce0518a94cc6b3e8bfaa653323c1328cea97232d2465d9639172232ca0efc5190435051601d8c1e826708e40f88133028a077a990d3352f02171260fc613088d2f1e5e38ca7183e32d298ec0a705da13ec5be4c058a02301265fc4f70a0232fa76cc0a705da3b626f8cdf1088d4c6626484c70fd54c3e26496cea61b08e402281eaa6133d840be903ea0a3346c5fc8d552f9e35720b9c05102e5370e36c89b299cb0dcc5b54b79a3a6472c23f8fac96ab17f4828854482bf33945bc815f16a91c663328e490be2183cb608e652e861c620efcdc303bd4c163fe88050fc94c0687886d921e54bee556933522850f5e1eb8468a37b086c2c45143a37a449e8a18407224d3a0601f8f9293cb4bec74043ef8fc22792161c7a913a9021e04382c30d060fba88ed11d195d264e4c98ba917f6191c5fc45f18bee17c4330524d849e014c0134bb1ac7e2ec2500c02314012e769f397c8935f26bc5ce4de9ad5237a28fec02325b2398218ac6fd06292ec6b058bb0a3f3117ca0c51c397f213ec5f8515fad8a285a8a1d64d17c50c4e1f48312a1cb20049fd4edfa1ca0c9c1a08f909d731cacbfc4e8dae8651e26a8c73306b930c63088a3c8b5b0bb42d6471f9c5253bc75c46019b5a37443e58da285c309bc17086cf2c5d16b638f8de2863348cca1b8194847b37a453a40a7863208f4053819902c6058401193ac863308f40539681033109263b79618814f029c05a80a7027a08f48a140d38c1a24fa053d24d028614bc29a81310282029c11e82ed004651dc069808d1b121fac17482b70172213c93695650c0217bca5482491bca3b7c1de947b0632086c6188c771d19092642787eb260209240248e4507e6015c93991c28493092410d85ad2f02015c6a84249a2be472c8bc91fd21de47e43368248a60342f42e68a0e863337f408583190b1251ec10d52fb89ee5aaa926c23d27424bea8a1d3a101dd3b9e2538e7698bb31746318ba91dce316a6f4d0f7050a450a69bcd3708fe11d48e040a7804614e411e93a1014e03ba609d24d10f1029e11e94830072029c34a479398261e4a6c0cc610b422ea2609c5690abe37a23c9c7931b0216846094de99bd22fd297dc19302c2058c01192f7a75a03ba97ac089057d4bae95b83772f014ba617583d09a5f1ba44fc4a31946234ba894c589142212dc8a4499b9336086a5ccc0210a3a36da241d41909052e2e2108b9892472e2c4914c2f955213cc6174b058b5616a45824aa7953e169c5534e0d8d8a5b4213cc2791c19280e9f18a02a00f08c49bf80e894db0fc4a908a6c9c2f063c01b818d0276401a6d8c27d16c64c1c70b49ef856a36c404189ee926744a449952e7826a172a894c5a70b3a2c5a298cf3d21060a5481d444d8a621132765d1291d964372970d0df12ea4722825c5b52cd13d0682582871e814b464028596a4371a7c4dc50ab89fa2b5a4d7d0ab1fa20a4c7af49ad8dca26b219bd21b135e0cdc19990f8a59f4b2c9609219084617f2042c0851c714b36841903b20ae3cf47f0860705052e66b1083ca80d74374196916c801b2164006806a93cb1a7c3ef89e48fa3196c5cc425384a61f42207c213081d168e2d285a2a59751141a14de3ac8e378a72bc0c12bd5393e0438e4e9c130bb472b420d896a083216ec04b05b91d6e365875a9acf10846b34c57816a315a35ac28f0d69268637e89a093a7093c4e94da5895636924cbc611132d1f4e20687d2946f202c51b45998f5e166260bc7ad182d2e664198b988fa31d543e849a78b4a269a207c205081d168e11685a284930c9c124472780461c9a6c8ce092b1d30666c88c210b3e3062960c3432afe486295dc0e703054ace4dd81cf039a3f7a958c0c12ccd381e00a9464828f051c9824d918b5616846c849bba0ce46340e5900c862f15642924315862e0c5408693268eb317d43ac96008b97098c03685ca935f437419d91d686870d0c95489bb135e40ea4ddc337066a410a1a1c9bb1c0e434c1a19038a17f1fec85f52af85564bf2956c2332b99486e90d918c940328041fb52a986720ccc19d9086a54f07d429d51b5a36a46a43b391b081af035c1774acf875a0e6c5674aeba11a12a47f3431382160c4a498c9312996575c81e432b86565b1256fc64112912b5e5758ad715be0ff45535273a4e63542950d01f01ce3eb294cc6170d664ad48a55289843a204c92b5281a22a523425d927d89c20bba939c47908f63eba665c185199546fe13a8848835b420486e834523ad01e68df91c522b201e4894408b835a022a746d1cb23fe0d048774bcb97963a32498d07f1262436a5e5c59d0b52) (ReplayFast.packedGroup 6 0x1d942428fe68ecb414c1478623057a42742b1c7650ac52f5644a84ff2a2d2f261908046977b039c23d893e9757169c7344b45908a2d124e2c26300da308c025804f13892e9e0738c1a96e711a42714b718a0659ca51cc211041207b23e3c8330f1915f69ed8d630af903fe8c591631f2644648c480ff23091d263a4842708421f1c05382ee8f8f1d2429c88090846200421087c7016a02e415e87e51472348c58fcebd031528e60948801101e499cab287888f8f53ec3a4c7c7057a14e4404880f056e184c51c819f0e9219645d1852f1c011d2629c87c71472067c0368263084a203c21083cf02861d2251cc12904322004105880f0f1a337c0cc8bd11472562a3e3c80110260af437547019dc63c5234cc7c7232646343e191908c2b185434c8700825b008c0964adb814e5de2559c2b707ed2636418898c93ef3a0488c43fb97ae0fea4dbc6af0d3e0ba401187df014e26dc5198e53079d263612092d48dbb17f436e4943806649ea481c66d25364a32434c03305122dc242fc34315951d661ab853906b106de0db932686130c243ac48519e362cc201ec00b007a0a9c16092d6908311f4662477190061fec2e7933e8e7f1fec1bb89228a7b20941d695888317062c27783fd19fe140468482ed0a062b6a277c8412d19062e0c58a9f05da21420c5cbe504620fec29e8c0900462144355818b05ce2f845de8bab0192217c6858825075a10cc47188e712da21b439f87a50f4e2fc4277806117fe03a404692108e7f18f49a4870b0ee21cfc3a28bd50c49217e011872d14b92146684850117e10fee654885117b60fec5e4485187fa101c650484185da2b8c2818d128fcf0a7415f453d8a7a59145f2453d8816250a273d1250a79049e09384e7075a2aca35acaf70abe2bc215dc2ed1f1d01963118607007e1ad2023d0c30576445c02391811f2211f401f80652016121607380ca80cb430c02391810576445c14486231f220af47089183112a49242b14047808e45f429a85cd22fd011e83282bb222e430c023848522ee3e44143803f0c261f9c936900b01ce12a403247e78c260aec88b90c3050e45dc31687e7201600e40118bd10cc2246c1768e5b1182117c0b587148fcf128c15d9117007e430c14380e700c91b8e37281e4890b3e4424284a320ca0aec88b90c3050e184c5d184bb0972402c8c1917f01ce2632242c0470576445c8618eab1f220a1c01f86131746111c805801901ce12148c1860b185224fa032c43d006a091c039897f10ba217c43288391082226c03240478576445c8ba8047218641943718f91050e11c43f3889b10b20f648be47e7a1861b948c1860b0fcd1b8e37191751f2211c415d9117008e41948be83d910a220ec60684cd0a1d1f9e39b90648dc70aec88b90c3050e3e4215dc2bb0dc64604384c2e71f1d1b8e8618f91052a00bc15d82d3229e0b0417382e505c6384494088932306228c33682a522e61b6462a83ff16e51b46ab688a3128a083215dcf910dc60aec8c090c30da23844449883b04b213d4a9b46e3857646048618f91043e1b469ea9174843f181c14a8e1108ee087a34dc607052a11dc0208e588cef1d5474942bb8d360c74861867720160af48c1860b1f2200bc9ce862f056e09841ac835b112e4f0c4fb928b174e0bb415d469ba18619dc80582bd2306182c9ea9175273a012c027803d00263e44317827d049e1a6c15d8f9127aa45d423886e10dd2093c317827d273a004c01e804f009619dc80590c3057a460c305869b05d645cc3098f0d0da205d472c829122d24cfc4ff805725ce5e2a368c3d114ca45a234dceab26c6365c1dd917d08ea45cc34d82ef0dc2366c6348ed68d37430c75580e31352103c83283e72dd519de9ce804f1f2218bc13e824f1d56240c43484a3096a460c372935f0c1e19dc6cb87550b921b8c34d90cd0da21c2429387e692074e74027862f04fa240c8c1935f076e365a481c31d27aa45d47c8862f21864ddc48193c311362194861860b1f2200bc9ea939d003a004c12792ff2ab2453c8bb82bb26fe30f2481d0c3063a4ddc44d8859005e45a41488b1e90d3430c01793732306240c9ea886922ea45a414895d31136216458fcb1f22f9240e9b9918305820b4cb69914e90d34dcc04682bf27aa45d49ce801d002621a49b99183049e4e0417786d326fe30f40738471120645da9c0c62f04fa4cfc75583bb086a10dc78080870dc20aea9bfc6e1249d21a6046824f05ca0ba49ce93d522ea45f423a886900e601c48bb914f1c8645cc61e923b008a4bea434c01d007a004c05380e3011a430c017809b10be21044348067047205f407a9064a6e718bc37296bea6e3039c97f893b0d1d370e0738dc2985311ec8be4ba7a186460c8b9914f057e308c2518e210f92131c8bf4ba3897a49b2453c8a7081a102c61448a7974610245d343d793fa0f5a209c8a711b2104a135d58f27aa09aa9b6d36b2f664a64b87872b14c94dae2e092992e11066e416819b1cc5452e94c970f0c32452c060926ca297452c29c970ea6cf0b9c15a5365856e22327abc7fb2f7130761098c1c8b87170c3eec0c12ac9170e309914b0a7200ec2e184468faf1f743eb86d71ead4a666c49298a4230afcaa0922d24ad44be41786ea80bf017c5584b738c162dca170c2e124213e3e30988d28f7353249eb87b89c7b)) (q (ReplayFast.packedGroup 6 0x1aac3448989014e0b94acf8c6d12b92626355911492d3195c8a58921223925766898d3d12ba322a4a1cd3d0c7a1b6c35b82e51915248632b8d130d5634f441486af0d12111c95a914b0e72005c5f8835d044e4a040538b7518b64d74472895705ca322c35b968b0c7a31b44db83b728d1195e17586568f7b35042cf8d3a8caf0ba488a4655924245722fbced91105176e78d8b94894b08dc32a44558b36132c10d40bd8bb61b2c92b87bd0cae036426e845d0c6a1184316863903f213842fb84a508aa451467a8ac50412085c0c987c1222a48f44c080bd164a04742068531226d244636c97ba817b082410880c101791f06544850716f912962ed86cb24ae082410b819309ba117431681f9094a24448f68fc31286422a252c4cd0d96137494481f908c2117492b82110412036410b81930f7a176c2f5862d0bee17cc6bf86390f82129431a8d8903d625a488a883305d61e2429687330a66164c6e98879238925a66c486ad098a44dc6b08a112d8a16240e78b248f8318e431682090572085c0c982c7226e2abc49c84fd1efe1ab437c44a58ec218b431c84a5057a25a43e08f331e6a21a4790496989523cb447cca1112711f063b0861b1cee23e492487c11ac225a47ae47c18bee2b6405e8b25127228440e496c4894b1d8431a862d0c72129401689431ac20af430d87c11cee240447c885b249226247f790a901ce26fa3e0c4a91fde032c7ff44a58ec2186c3e084a30952129488a8833057a1e242998fe28f8339dc48088f910b649244c49035007e0a3c6c4920f0f823f6a4c4c29512d3181c32949118d96137431685db24ae082410b819308ba07e4266891112d240fc15c90591b123f9425480e7090925a631686390bd600b44a18d61227e00fc15c916112d2128c254926d205925a673b890110b6362403480e72059250e0be8a8909fa141c56c86ad16f9244636592570412085c0c980d90422137422e84610c5a17dc7e58f471b123cc42548ad9098a02f44a145db8d96495c10487bd042e064c10884dd08ba18b42ed847b08f23f0c7b08f471222362479884a915b213140f689439fa2072c5924911806a1b2c26e862d08f611e47e1846108ba07e42f584cd08aa3f54a5b860b08f211ec4888f31042a03047e88b25039a49ca488c66b094e54a4b9d88ed0a0a4a122edc6cb09ba18b4ac687bd099a244401a894312d2176c30696a50c0e480c9008fcb0a6636248fd8ee9094a072c03980e7181612224b4c6cb09ba18b44a1958d006a18e46b08761099a186c2f5825d1126226c44b889511da2194945924912d23ba49368d890946480473b8e03056e45824b4c4a912fe1414073864f1f95250e7e0847d23d924467a1847d212523be2838d1a8f7b1b2c92b8209042e064c26e845d0c5a18e488f86570d96495c10482170326137422e81f9062e0e2422488ef16662abc62f8c650f7a0bac62748ef91de250c4c4896908fa208c48849898a062a024b4c22f290d250e2818ab891df140c55a46578d96495c10482170326137422e86350c5a18e40fc84e10bee17cc2f584cd192623bc7a689430cae400447bc47b08f23e7a32bcf4d128623dc32b8f9b2356466c4208e112026224c6c482b711da46b47739154928725f4175831691ef2ccc54096e70a0a25f41758b3c91df07043c8883505dd1c2656b85030e9911564198ec8862f44e489b41e783ce3d2c3098317212e11ec82184550cc2596431691370d77038c0fb44859cee23dc4a14477a5925e0a22ac1e71e96184c18b828711a6414a151c57309561aea0f3c1e71e9508ae36c84cf1c0611544a341e7a136410c242824f03ce3f9c384909d04560e2430b83170546423433c81db1cc60d0c1ae8acb0ede425a151c709213a0a8c15c905a8547120484d90431c22226c43281e71fce039c57589428457410c83b84850c0e0ae4708908720b6224c03888a30546422423b822a85474f5497682c10546011a384d09b03ce1c247f34821852e1dbc0c092908e13410c10fc2951c222254924847d0ec9079e84d81e7057a1b6484e41e7a136087c84487090072388c15e82b7213a416c821866d090a0a54bdd863900a6129c258908d2132020412281e727aa0b644e9470985ca1c2210fd09b043e410a384d04327aa1212349c4af1b890c5e18b8709213a3d2c17686d310423f9c01590431312097444d889710ca4a2ca9d84b501ce06fc34987b705d62a4c843482192d21c2484e866d062e3d2c36988211fce12d4bdd904290430c5c4108709213a19b47a586d320861214bdd909b09465592410c709213a19b418b8f4b05da1b4c173902f2112010423893711fce410c10f97bb2136128c258939d138a426218bcf4b062e41dc1489042862f208484d8f4b062e414c1439042904320847a547099e961c24372909b10430a5482147098e120af47f347099e960bb4372884121350c5e38488211f1e18bc13e8373008e0d7c9ce801d27aa4cfc34b824f1e96388c37086e90c4a410c1f3802f0c16098444988b70602423c37b86130f5e0c5a410d373213919be053866e8cfb34bc33e44558c4223bc92484550abe19321a4c31d07a108ae14a8041005e396412e893f0692087c11588931042531c9de4969856e416a3b2c6070db212d492c8968819711f4303802f051e00fc0658bd52729121623e9053007e) (q (ReplayFast.packedGroup 6 0x1314a6481cb1b8d067e019806d0512067c6d68e5d065e22644a8857b2935097e0198423084e1a2436c84b51d4231049328db883230874017806d007e0a24311880903da10942108129294211fc3b381910ca60c744a083cb10b2299a063c06d0c4608740f684250e92031c12f812929422e2c3b3831d0321097e3a4806d1b3e0d142bd88c8818f08743a48e7300da0a2440481ed084a04a4a508b8b08fe1d9c18e8d9f04be031c6de94e70c0108760f68e4b1b46087440787491bfe07b4725806d051e39441ec8128843b376472881ed1c9601b41098da3043a127c726480f88fe04a224fc02b093d08766ec8da3005607b4725806d1026087430b844725c6442c25d847d174e495ca47480983da181c6d3480183da01b414482871b951bb60638ef0893f1b645d34477a8c24cc2109c1ed29420864105803b032634220f6c6ed25c607b2006c345001907b637681ed101e084c40084771b32373c24f84b91b7235d4750449f8dda11dc6cc82130c26111c2998527005236f223bc2130dda07b4407920f00da0a1c23b860b093e37542938de70a6604a412e80c71bf5127e0f684770c1601b4143803f177a04a223bc06d03da0a1c4008213101e387c299852702523c7477a860d018e199a109c80f03da008c376861300da108c409821d042610942138809088e44541368015002e1b4c37284e324ae18b49328477093e19a42fc831b13220a1c56b8f0f1d4e37dc7478e1f09660cb495d4ad795ae12d42588dee95af5ff403649919012184c2238015043a204c13692570046084c271862d08ee127c334880f222a1b9436986ed03da483c6cc8dcf1aea12d47054809a9f6109c21186ed0dca2024265480f8dda184c211842708424ad417786ad1546202693282be90031b94a7d41ed83da1bb4211820b042610846ec8e4d22161b9471a852515ae536460e443d887a01cc77941ed843a204c40092570dda109c21192650432082c4078dd92216368c71584b525fe219c4a781ed0a6a149c25c81290326155c75f41ed9bb208641058213101e391ca7f8e510a7214b40f692550252064c2ab8b2490032004a4686e51c99200613688010972523436986ed1bb2442c72384b71c692006136948d0dca1b4ca1e86ed0c260864211820b101e108455184cb0252064c2cd85270b6216fc2de8557161222d438485c7164a4e6440f879b2f9e23844b1910b1bfe483471d92971b891bb63098809102608744008d892aca0854585899124ae35e43768e4d1c8e38ec58485731c7e14b4728930f0f8622d2376cd79043a204c58592572aca362403684230842230406082871b6a1bb43844d79817255926bacd9f067e36d2376c80910023e0c872445b8a7e116a2bdc76702510bd64d182f50af50256376809497a72f4c780445b9cce116a5a9c62f16a534be4148d748907120c6fc4d279cf2137a421d0bf1b6d0f6601f83d90ece210a1ecc47f07b1210e99788429a471be4030806315152cf617680a7167932a62578ca890870a3c421455f8abe5aba685c4af252534262108425079d337e982912e99633eb425c8fa6995319ac039929d27ae027a650cca1039a072c8104ca1a20e474a645d5150e2d09ce3e2860904e508ae301822a98db360c54e4ba788fa2e9a42dc0e70056216c433806700164a8a62cc8a3116e1bc4a5e4c298972390a60dc3791441302e05181dd246a26a2167c6b7059d1c661db97e08a4b1994011869f0c1e3a3415e86b30d3e302c60d8c1f002e005430792b50dc619943bf882d1236198403b87190a8a14ec3d385251dde28ec10b84e51bc5306e21092e32501302e742866493ef4ad41ae47e99f26431488c89f723260a1c06947418bfe4b643a087e8981325449204bff896a3fcc258903117fe12c48188c0918363f946058958983712c429a9030981b00141304c0b8c16031c8164c098a6640ca5ffc5272051003601a86672972003444d4be58c162f924f6c4a713d92f96063895893db12c48f989ed0a6a422a4f6d1ed094e43a401a84a7096247cc29991f7068a182413080c70a4e47aa063c89912a2226c01a83450dde031ca3542e1833e27b20dbc023036d037e06f82e09733005c5cc451f8bea147a1f6c80907d912de25b8e2e881f08442074bdb8d66066a39fc80b0e7d2f5e025966497ab0e249b64b8581b25cca596c10d1c9d2c4e11a963b014e4ab2586d0af1a4d2bae7b896c4956b095c6bc4a73a4ea4182528ceff265928b60c78a72934318444d04a19806e2cb2127c24f14310136316804c8bbf008c2ef4a0b847228b24e9c4a31b4927162148b848e0b0e94505451f8bde147a1f6c70507d926fe3168e5a9377008c786457f8f36167c2bf49b7891a07e23e7c76b0f9d26260198e0a812332c444184f3012125a636180f0810b127c042849885970b2c5868b1288df11bc8cc84711f3d11be237847d1f29257614596f4914f229c62c8c35080e2eca490d2b3137640540e49070844f0944a3d926517dd066e11389690335089e35586af088e4ad44b489210026005c65782270c7a316c63696c50e56497c1f342278cae344c1c486ab22962fc4113868912ba0b94940419b8d5626240cd91149287047436a419b8cae344c3558d3d1052452c5f88227086223944ab8a510d5e1a7c3448c5b1286066c14649898cae344c8a58bf1044e) (ReplayFast.packedGroup 6 0x2d3c0ab841f2c2501b60368c0a932301b460d474180da1d0238ec06d0e3919f6036867c8c2b01b430a455180da1542406c06d10191f5e03687d6826701b409946dd80da1b724bdc06d1c2d0c4e036831292af01b45aa495380da486a4a0c06d1b61242603689ee91cb01b450c48c980da2d1a45fc06d2099223e0368dd68f0701b43c1487b80da288a423c06d1749204e0368e94821701b4085480f80da282a404c06d13f120060368d9a8fff01b451647ed80da27f23f3c06d14b11efe0368a26850301b4140477d80da1df23d6c06d14411da603689bc8e9301b44dc473f80da211a389c06d13510d9e0368366800301b400046a580da1a92381c06d0ffd1c0603687ec8dff01b43df46f780da1c4a376c06d0e051b8e03686fe8daf01b437b465380da1b5a328c06d0ca1189e03686268c4b01b431245fd80da17f22e8c06d0ba1172603685c88aef01b42bb410580da04122a2c06d0a890886036822086f70dec1698086849f3044127460180da20bc3d386268afb50d428c92f08af715ec4e688be8af7140c45f4563862e0ba46338c4f062e029c9338d7b2b7e264c4fa853194822792190c3210672418a070c06d1b9a008407044bf80da203415a449fa7aa5b44bb34425939e37b461d414b8296354213cc63704f10f5e15e8423220a1b9c36f86a70d3a1ab41eb84e301e10f5e036910503e6008c2238013002a03c41eb8eeb2ed5108e35386ad2569108606c814681e303c46f143e9844621ea128c107069e1cfc12884272cb201b43c3834f0b92335c3d4806d069e041c39f82e119ae4bac5aa425180da0d3c083873f04a2126c2108375093e109425f8e9d1cea4bf41f583e90a8a088421195da897f01b437092430c49127e1a7866f0dd210dc74e92af05dd10861a78421086e0f2224dc435031e0f42213c06d0dc24132212c06d05560b5c66b4423807639e2210d22b05c21b8474e438b96960e2c5ab43db992e336219ac06d046e26aa18fc75328690c0e0ab882b0ac2546a162ca252cfd0a26353869d10661b940118a3284bf0f4c1814219864e4a52109c6c3288e25ea0f6c06d004607b4842821320760864841861304be0a2431782c5042a420479e935922ce15f445a88c10f860a440f3878520cd0b1610c90831616097a144c2192106097c585907b0432420c309825f042a42040f69085094e19ac8248f3d007e40ec0178d490c160974bdd8893112e23b494596570f86079c296907f20fa11ec76384f5127d097e7f08f3d00da086484181ed210a40ec12f95d31a920a448338697051241e426c8bd1043a4dbc137855126550a26073903b03da421412f95d30522419c6a49377006608648418613058a415c144888f20f50a26317828926850b16020843b01ce07b484284b52076097cae9829120ce4ddc18e8d49006619b498d96d305ea0f4c160920b20bd0a26036862f05a64cb4932877106e61eb41f3862525a5097e44d886503da421497f905720764a8c005860b0066556483d825f177a41fa12fc2192106184c81d80230522352483393591f1e1dfc48d87ab07c5086681d8f3d1c2218f429881ed210a3cf481d8219210212c423e86d90c16225c44a928b24924a34a7c890920ae41e4bb19048843340ec79e802f0c7a14c410981ed210a008c36c847d0432097c83d8527051212d47f08039048a020429981e103ce4e54a9f80cb112a41e48249249246249341ed923502221da49769066851307b484286d90c7a14c479e903b04262ac40738fe1056e3f7482b425f83da421436c863d0a623cf481d866b094e5eea10cd03b03da421425184b9098e41ec4a98fe084270bb410990830432087630996fe843307b481d821321063cf4842860b05da038c83c8f8f2092252423a907e84273cf40f690850db2084c30180e308fa08647f082e5005626cc82493d520f2096481d421983da421436c863d05da02e42988c6a842707b4842863d04260b949ea903b0a623cf483c802f2a7d084e824903b01963cf2105c26d0d5a52320f6c61700da07b4841903b1e7a384444a924911362164449883b0a62181c15e8fe100660ae401192cd29ee12cc76680cb20f2420433c904924624dbc8178e5f097d07b679e86170dca234c6a48d891fc207b437196c10d7633120f6cf3d20fe11d43719078833f0ccc18f8335206d062621480a7033e06241d588a683130bb4b158429032210a4176962b014e067c414822d114e0b945da969511c621f446f88ad11ca255c55680b90d6e15ac324806303121b6c10086890fce0b320cfcb5108162c720c8c4fb14ed04a636189bf2f51031e4db848d2a9901b609480c700da07b410c8423041610940ca8539028632249658aca8253031c0f6806d058a499c09440c780da07b4a4f406d80da14e40f68e5480db084c10e80c71ba201b40c88f1c80db01b40f68f190512202430b82b91b12111c748849b1bf506460f68f1900da188c1448562818f0874404821303da031c4008dcb005e064478a870104ba225c945889912a220240f6819f1e161f0c66e84d51be63a8c3a494e70a75067e0f685350a4e386c3768128832307b430b82b91b1206442238e8b1be6128cad3419183da36240738df2818f01b410e82891012084c06381911b32067c6cf83450cce226c432842104be373a210c0330c2e0ae42238dab0946)))) (q (q (ReplayFast.packedGroup 6 0x15e47e981e7063a3d9401a834c800714bc58582831f8e36247ec8fc50af23f4c309926d09463d942b98fcf0c160e4c0018005091623f4476890b128a144c949853f0da608747de4393863a0d3666987c91f650a0e585861324da128c6c48579063a086401782830b9a0c7490291f119a61f248e84283805e184c8ff920923ea11ec305866b1c160984369889311a620ec8a393ed043a47a210cd0f90b9a43d20cdc8bd0601032e2f394ae813b1eb40d8894080cf0abc177403f95722ba41c98ad48017002c83885cd20dd002e01f800b0af23f7a01fc00b1fbe0af401f861920e630340f3403f80163f7c936903920e641d40058fdf097a41ac15b905512223cea005cf3b007e41d481c819b20d612d406590730c26039c015808d0046419c15f86850432224c44d890710b22194951809d069a002c4908527097241b4aa0857120de11ec6fa80668433182c01584ad251e086482381e720ba18bc628419b807e41d481c84b5019641cc073802b0c163714b9d86d3099e0874834403f819641cc30980e70dca40e40cd88d30a4a411c0ed803f050e41ac34784a9127625fa0cdc47b20dd032e065847d01ce00ac81c8295100e2cec834904727aa40bc1728ab6819711f407386d30db241d430b9039050641ac25d81db0cf2066c25980cb04b241c482390690fbe093a141d039052a181c254828318751a361609250890f19ac47d928b090e167c3464c3b85724152256c60b0959306e11d9410981b18f4837870b06860d7460645859cfe133c2c288f0922319cc14a84a71221303638590730f1e5302404c77b10122b5a547cc0d25522a3a606cf532ab63cca602c2e504892fc6073860b2ae224fc44d800b24a5151e3aa865b106618bc011894d05ce151c528478b980a184c3c586e917e20e2479b897d2bc22f54331862b0c4e40248259306980b1e2c2284bf18f160bac532478b8dc21ba401183890cb2196c5f887ab180a0b9c606878b18231b8401187ab0dd21c0c7828426981b0e2417582e72c022cc2602cbf107121ccc374878c97e3196c1c487550ef60bac59892b113ed1a8e0118a5d1d261a8c7ab4a5d80461b9452e488ba7e2222a1b8c3b10e8a51640aa826506e12a7e54f8c0523852a7e1768a9f0a062fc25e6c52724f129f601194eb0c5a48fa302d3971c050d8e3e18362801b181414a800c88b7188422d43d9851e0f624f8c3410c1a1bbcbb4857312be259c483889d181a145a4e3c01b1fed2616474898491f330ac6338409189d0bf63e28c8b05f922fe186835a8e9f196c15e80230e9e3b743aa877f1f1a0acc7fc478b84fa294453e46fb8f16271c236c7551971118e1d98e0e86cf1bdc1ad405190661bec15e80230c322e8c9ab852d0dd626fc995865906cd01365e6804d00a21ccc41988f908c61c4400f949c88c723e441986590cb60edc3cb80230efe1eac231816b0dee1b9415f835b07c62a8a231c6e508c63adc094404d809a11b40268bcd117e23e6baa826f11f122fe5e6804d05d640bc50889390ea6070477c83c68df7194c37d86c32d3111b64f8902508ea3cc2026c04d00a311ec2368f2a809b2f3432c8833117e0144026949d0ea6306c4048b9b0a5a304260dc65b0f2e20cc01187530cb22b5c608cc110f19013632d879724621964419802300262a6c60f804d129a304617583c680a3196c3cb86590dca20cc011955108c6004c02887532bbe307c44785271012132a3cbc02326ae1b0caa880510f2d22fe5e6865b0cb222fc35f86c326de586cb1748bf979a0b9c3aa80230f5619647078c7308d2007445f4bcd979a0bac1738b95183637244be8c1098370bac1e78bd12c612f3660d9267172a0b9c1758c1d079e58c493c93b10f9a40bc1a88a11057a452429385890fd62f3406084b10589306e9338b9518360b9c17583d1183b3bdc7a64c1b85d60f445328c1197a211ec2368f949817008c92b8129173239e25e6c1c50ade30625cdd5df0aae085cbb54b718c16199c3e18da8944349845104b17973615742b48d6e9027008c38a4367841e081c10b976b06cd15162a287af1025286e0bf8a1a8dc700dc3719016932b26542d585a1162d2c1628184fd0f792a9e5828aa681232dc4048401f803e004c309862d043a2f4460f8833147a1c44026894c859f22b4467941f059d2ef608e840703d92ed61a8872b0cdd0c3e010830f05692e9e7fe8a9c974b184431386608b9f173c96b4b8b827a2e52407c0eb101d2d5e0119356934b0b044d2931e96ab03e40904b4b938e39825a3c37319712c7636e83e695af184432985fe959318b44b0978c93f308fca4048e5804623923eac9f90faa15da256c02f0959185625d8679183e1b9400c81db1d0a1852533c6270cc51b8e061818d031e1b8a52cd0bf289d28b605a80ee944f2e041d58d1e944b029c17696fd014e0bb41d5839316b113563e184d494473e8425a8f2694434e84271453d846214f250cc23700464d2c34a4121806a0484130413b827604b6bc58163262208dc09681ea941701dc3a787c68b47142c2d1473f8e7e0a024fec2cf25ca34ba4fcc0230c2927be35987850c2626e401186e1139b57c433187d7099618ac0ae8eb6937b0cb498549b98f0a19924d9d3db0c761d023a3d28b1c050cc61988e15065e1d1a4d5cff32226437a4d4cccd19922f346408ac919a2) (q (ReplayFast.packedGroup 6 0x6640b1819702064b5496e8a1f1f6a19942eb87fd00463edc6f887152a95175e7da8a1f2e16175c30780510cca47342b1829321b5183e2eb823f1f6a287c33292dd181e31da2ebd121143e5c2c2eb823f1f6a5c2c0538ac5014e4b74307840d0c3b2a742838bf88c1f319c1d3810900a1175e8508aca8a43175c57b43d9836a49fa145c47f07b1032e92b8feb14e502561c4828b0522303c04a860f1f660cec306861d057a032c29a8521006a07b230ec60f1f66183419d80950c263ca40198521256a1872290cfb30a6a07b47d5876b02fe14844ec460f812a14e430785330c3b3ca47d684b30c29183e29982bd0195132629c81ec812b025429983639f5a17347d540959f660cec04a8f29000612f426484c726323e9c8b38fb11f5a1f0c66384cf2e923e9204ac62f00460d8c7d886e525e61d8404a86b086c718349bb8899112e254494583631f5a12e47508fa681973ec47d684b10c16183c7d987eb06761f0c66080031e523eac019938b0ed6032a307c53903da0ce401a94a30c1d18560f98f45153d183e29c81ed1f5614b430e8fa88a3f0594aba44238846029c01186170a5e00ec95a813d02624a043509239257e0f1446486172502076c01182e3291a349c937914d0a3e0c5c289945f1ac103ce079818322b5175e2838d5a8a9b209c2eb895b0db5151e4c680a70a8e008c3ef87d90fc2183c2a68e530fb21f7c3078547131a029c01183ef12f9183e17686272d7d151e2a387e10d5e1acc028853513ee0d0c0cb899e8a8f008c1f787df0fb2189c30780230fc228f44a944b799c213ec6734259814e4c745ba40978e562d2a028cf9b012e01448d54097812e46b441e90cb043e384480988972516380c5d1919a812f4a7c31e883d01ce0ae48658b2f22aa462c303969700e2025c2518dc081a700ac301847d1b8501467cd90cb005e12dc10e8051056e0af48c59155235a19b430580d3235e000c772892d0f8a224c44c8c5912a2459424196c72349034e8658051057a46b430582b722aa462c7cd802f0a6646a425887c91c42253c44e8261067e23c2028c4b7107a404c12c80d30a8e01448d64547843a18541a6820a80a33e6c8658051107a151c5f840d39f36404c07390cb096e08748cb804100a220f48d780d30a8f234c7a444b7896e404c37291ad05da1b4c7cd883d17460854002919b13a6230433590cb1e9200bc70582e726b24cb418e8546896f1b948d684b7233612bc7cd802b0da6039c6e2860b219512de37291ad05da1b4c0288f9b01ce12d457684b9235212dc8c540519f3620f412c802300a2404c01596e708e2039c8cb821d17a21b4c3cb86e5235a0b9c25a93d521963d2430595a72f7637148aa866923361f4493240519f365b9c2388005232e52345e8955100a2007a12cc2e51f3620f407190cb11f646acb7382590c0e465c4a48f6691f70bb407188d3043a58247a481f691e314e400548bd8bce443a43fc71902da07ec438d3ad2d0121664e28be69077138c56346f99c72523235ecb69171a1af45c3405f8df2348c02f8b34900f08dc09e94808ecb059c9e24757a60e189a3a7c82d053d15762ae8b968d1f5d1cba6467785da08720bdc17b02fa46a2333d2230ccd0a5e7d691d3052e46322cac0450b29186e2c8955d048915365328677166101ee075807b24e1147618e8b1d0685144e9ea8588895b0cfc1a081e689172bf42818d38890f13dc7884459aba64f2c3b2439386762f2201fcaab159e00fa15dcebd23aa129c8e24283946e1fba09bd4471ce1000e0018005961600e43099773069a495c4df8bd1004604da001c00500060a0c17688c08507087435d948c8433137492b89bf026f05ac73c410f8c561892001c61324da02e42bc8d89021e08643f5834f028604dc0a480030c260a0c3178f8f26b20b9c9e14283856e184c48d926d015a008c6c48b0b0af200e442482830efe0f042e48cf50c62302c384815111690a0e332866305d618ac914410f9b12184c9368b0b0af200e43f587dd015a02e4141866505d6086415b835b0c262f440874151a7ee1f0c9fa410f80462c9caf8950b0cc64d6429d8151021e4bbc1f093830eae4e8438496312df50a0e309926d0172008c2bc8b0b04320edc3bf853b0506246c3d594e506b50a0e3098661017a523210cc35d0c2649b458580390a5e050c05680b9004628d400f834d2ea6523410c9359172a3d2210cc74f0f8d0016309891a8007000c1ae800303ce0014309926d161615e401c838904320a0c15d8787076e0f0c1e089f5187214ec5998c4f0a1605f48ff93791236238c36b89130a9a317c28e851924de360452088c0857721fc3328bd12f522302141c21905060014309926d161611c415d84a30cca2f4436990e71f76477a15dc00508e211ec10c8613161600e43bf91e5043a0bb43cb8c0b10e108660028b0b043211ec23890f523ca0a1c26c9140843315e410c82830006079c002802d0c2649b42518b0b0af20c7414382bb09b2087489d86d321450aee143802d0946184c18e834d0576477c898866b1f1e1b4c70542bb850e182c251861300820e4c15d84cf23e217348fa4393a6b244ec26793590cca198c8a386d30c36121c478845885770f0c5bb817d00ba450415d8aee850736242bc828324110d36bb984dc8507173490240059b12000c7ec8b0b1f8a) (ReplayFast.packedGroup 6 0x1ef63d681af01391ec617580a722664452096c13d02591d3e2938fac81a744648c78f9301a646422c2cf93230e45448c7858523091c7601188fc8dab1ec44ce411f881a047a32bc6c310251766107899080ff005403f45d58e561d3a2e9c013138d0c4e1088312804b00945cc440f806e103a125c24b1205170e08a8b0c8b53045455a45a7852a4cea115c4790455152e30887d68a0b0e248024133826655ca25bc02314d9125e18e92c086ff029c4bd4313840a0c4a19eca6512fa0c141bf4325864a0cf481b4323891a459a0f3c1e7008e0c8c1984495932a21e42828a3e89172fb462244539e3e121c7fa43e98e3a0d6a0d4c023291a11040d441b5891a48bcb8f82112f1106a624681b50352110c937439586da061c2cd8395091a26dc4028597017201121cac2ed030e166c32a85ab038e052450e436d9d62061e0c3836d05da029c24584950f4e114c12c91c30b520ba4b4683e907420e54acf8caf092e12da1f4c36d05da166c0c3849508a6122c8e185a905d25a3469e82590f4e03c42e985cd1a5e238c48985a704fe1ce4bb3844907d2044c29d850b0a32152c69c43e9830e0db42e6848b08a6096417691c30b520ba4b468d3d1a5e238c43e97d707d234e49d884b68b4f0bb469e8d2f11ce2214471887d195e447408e86d52b0234e404685958a321652229c36d05da27ec24584f7153e0db405382ed0a022e2424a818708a633b41ca973906da0bb427b8501030e12542458a9f08a633b40538b8910fa54044f2445389ee14043d382ed08a64ec46b6445389ee029c176850117120c0c2298cbf1aee125e13f8a12892b122c1b682ed092a140427b91e2892b122c1b682ed23863b6c626448b93c60db60c380f10b3644541b687a70d86502424584950046404430086ab0b9d122e41786ab0fc50db607891150046061c2e985d50b9a166c2d3850309fa35042d58a9f092e122c2e185d908920bac1c48d130866238c43e89132756338432b83b5077a0db232bc3890d02017c9cd45d981e2008c88a86c309c62e1406e81471391170e13691148b4f170c2d384f715f1170e0c38aa7222a008c078859b092e170c136449783621b0c12a85192ac2164c40187f9092e5dbc0a3845d0f5e5dfc29d45c3891617542e99115154e061c1758ae3071210cc471887d15da2ac49ad85d90cad061e0c387bd160a0bb449941878b860ba42e180a705da27d427b85011ae6168454f8bd50ba617542e6859b2d1a10cc471887d014e0bb45ea868113ca018c0c38113269d170e4fa84f70a0603c488a8aff0b42170c54f49f593ea34ec2d08a9f13c6445407885c3905e170c35592c493f70ba4b4649e381e203544f149f589fa13ec2ce8af305da35523dec7bd09f6169c27b8d5c8f7b1ef4280931493c708e451647918f2231f42808c6491fb4c143928cac9023167cbef479185da2ae42818c648d1f1a3cba58c2a8d7b02547aa45bb8ea616ea340c657171214045ba467b8a6a0f9a32bc2ed1516140c5ba442582fa002a136c42505da09b43618656884b052c5e8902f1e9a052c5e8902f05d6166459c842500a223dc62d4425884a378232bc4e302963df417582c5139e01422e7cca5225d05ee2e780f0829705ec309814b0ffa20cc07891152ece18b4a81414b82f6307c00c81450c26052c296872101e223f493a80cb0d022024ba7862d0b9f5d9c88a40cba4ea02f4065438b9a6a03c20a5c65702f605140cb8c1f0f1a1c443aa8ad900a2052c1c5417b8f1e186429c852d0e66520c2238533002a006432b878f0e56065c38593170b9e1fec616819700a2002c56c932b0afa204410d8a9f14ee3e740bd86bc8b9f555c98b87910cf61d4c1c58ad900a116662e78617088e005495a859900461b9c36f82ed032e0bac15c86ab0d3a0f5c13689ad13c6273c162918a8b9f16641eb8a9f0d3a1aac17582e705720e2430b8447002a004c95a80230dce1b7c37282ed0d1209b44f1927318b6344c6a08bc32d8a17342e787951c25278e0c58a77089e1f9c77780bd0bfd16662cc89e303b6195c17784e11601278e2cc94b717b5166615e80230572185c17482e5256a0114ab98599264e14945ed818b24e5166630b844700263994b308e6d03b607e4500859925ae119c0c589e92d8a317203fc02100fe21223a3c747112d274e005833f232126362808ad28b23140c68d43db8b2616441079426871733641ed838a9307141c0fb46838cfe1a0c2e4497f8b921b0ca6b495b85560afa4a9c6e115ad24ee377853f0a2906360c6818f044124b69078535125a00bc0198f2d0b9a3cba496d20f0a6a24b47ae85cd1ebd24b6907853500563b3a490d5c50d8e1b2cbc949118c321bf45ab490b9c0a347a483c755060a5784b0e82e516a64c5a428c97d07122142396d685105a1cb4401862b0e4d23f639092750aed23ee5ca805091e34454bd4826c90bf207c4c197c68ab748dc0138e7908be156c272483da7aa2d8c27147e185d652323efc3e701211f6626f89fb09c51e5e26e8d27020e390236dc34306ba2b12357d2471e0d19a61ae89e30f1e217a313c1ed2cbe0ce419190ba8baf029c7da823f25aa1ff42eb80230c4e5a84a5d948c8c4f005452145d78c1e08fc96a8a1f00464afc0cb92df2d4214e42eb921f02864b2c02445d7a7be175a307c03b032d175e0cb8141047e))) (q (ReplayFast.packedGroup 6 0x128c30b82b901c61a240c181e52cb23e3c65181f70446071c32a85ab27ed060e17480a72c760b9402282ed0aca14bc0c185970f2a20140fc82231a2a071c32a81ed19423d1485a93bf08fa0a5460a41838046011417680e3090a01a41c58183114e088c62293d91e0d121605382ed01c612122b2c2e9014e0b94b40804505da038c2c981ad090b14940e28879147e192403184ed1f863cc47b084851f011496176851317d2328c11141ad80d20e2c0d689392656499a0d6d1fb21de58148154183835a456486e8183203d0e2e2808c14844734540e3840b0ca9006617680190a4a399200cc5650c2e111c00c822305da185c22380190b1638b4a71838a8b17159430b82ed088e0064009821d192a48f44bd45658c2e0bb4223801900260ba4053866507a20f3c70482e50aca149c72992791cda538c5ca92d708d25f346b0850e8acb029c17682e90c2e0f44704817b05d2029c1e88d892cd2185c17292b527aa0bb433280a708a62bac23b8d6088a71cfc2294399943e15942838ac107322a0a2b2cb4f073232621f7c6e912a5025e04b971313a9025e41680972d7e5b043a887d50f19025e01183ef012d153e94c97108a630aac367410d84220814082810d06b5108e1d089d10b9a560213dc6e504f61ab4078427b8d5a1b0c37382b905ce1aac1eb827b05d6029c22984231ba65b148b38771205e012c35284e7077a162c2c787bf0a75108e0538453076a012cb628709089e17148de427b8dca00ec29c85350c2e111c6788422809709ec025883c8a1307941a644eb9d3a246469a44dda7aa48c41378d9124f1134e6b6850715f911c621a86dc87ff12f426e43718476306c036932483fb20c411d81fc84d320941d193e884471a7c6ca41fd85c633ba034c069156e140c631406980d2088a08dc11b252e1a4a034c1fd175e01a41348c7f08165f4a134c06903fa2ebc21480a707fe4d142d08c7906e234c413443718f4e0dc4475426980d210a405382690ff10ffe5d78407186609a6758826886e307f45d78b3d0852029c2cd882b00d24cdc9a280cf071234c4aca96bd081630ccaf08755060a0b9463f8b531a1d09a63f08c6a80d32cf42b680690f2107f6011853080d32cf4134806900a2158463a875328f207f2134c429167a029c1c483a12b2a30cc3aa968503fb07f463f422385d231520fec42902ea318c2b5805107425654619890718960ffc9a2859f072a31e20e1c8190446016c2b6826880d3318c59e856b18c601a463a838910564de447389e509d624ac638923b175e38644e58c7f0b7631e2034c06907124de4471887d014e2cf41b885612fae381408981fd0b361f8450e8c6a80d30e249bc88e310fa237c59e8157045a106407184710ac25f5c702939b022600b42cd87e1008201a46358855143a24145d785090386134c425447187124de4471887d167a08b42b2847127350dc61c48b3d06e21e441db8c3f26f215849dd4371845a153c03a40c786e22be4174837115f20bb46ae84fb1a82347c1d7856d121604ac2cd8d53138e21e428c80c686e31c142838d5d09fa35041b889c717f91c1617585071ab90dc61768af90ada208c1b88d59139624a4497887d11d25cc468f8c6707620174382805128b232ec1d98cea86e30bb457c84f31a961b0c9c3848d191e13742248c6700ba34441b88d53276233aa063c2ed018e19524e3cd1f0ada0ebc70281870b36271c0a497d0938f05d43b0856d1a3e0ebc3fc46798bda17e433c8d3484274f5410947ab80461dfc3d5499d8a0614045464999a49e5232499c60b1ee521664ee89da893f185c15e82e905da038cb40849f11a63924b0485250cba34b4bb397351aae16160e3899903ee345432a840b2de9127e30b82bd05ca0ba44998585088e004c24f80f08b0b0ba415e9681008a185c15c80a705da128c35086b3098a12ec6ab8ca3133a29342c289c710b2303c4f496b490b3029c1768c450e9a21642768bdc938f0c141fb931714c9161623785850e9a0c14556499d99460bb40e389991a2a1954205858492675a0402280230c2e0ae405389331e9a264425186a10d66131425d8c931aae31145e0858493230bb47a689e492f70bb47168e6d0c2e076c2238f072b6d24ce1fb8e3114012466316935e9207446c2a38f5691fb029c1768a28866306f400042919e460a4c1488f30864b1d4c399883507821e320f3c33103ce0cec1924803a18242c23fcc3d100a107be11d81b127c201b40f747e1890e1e26251873f85da27920f1d39912324e4a0eec59b05da0ba40ee8baf167a31542de8c7f08164d142b58c6283bb140427885bd104e029c174963b01c6166c2d88c67175231846df8c4f034a4fac20b937d11ce221446e97c905f24e4a0b9c97d079e01420a8c151300d01b601181e903ba078c09e803702924f740b9806d016a0f441e3842701ae200c110442790660af4690954880db05cc0a4813d07a21dfc1e3803703c607a49ee802303ba01b405492e7246a442411084271d6a0bba0b9c02302e600dc0f181e927ba51dc73c87e082e7078c0ee813d0292008c01b822111fa078c0ee82210a7204f40f493dd00464aac41a87dd1c8a1e24b9e88eb0e7e05cc3ec82e91b122ce43fc48fd879a200e05492348ff32c3cbda8cda87975c1c1e547e3abe24d64b778e9f1af51f5e87582951f89) (q (ReplayFast.packedGroup 6 0x23ec1828d7b0f1632f40428c45160d03de4be95f511f5032e399805501ee02fc173877b0cb204945a980230c221e0437089ff0a720bac31287951012194c24a870b0a5a1414065896100a203fc517838b168a173409c412580aa03dc17380230c221e043bd86e10cb227fc56b873314a23042088c501071d03fe02a812481ef184407f82e90352246c330862d04be03dc08887330371097e4c1806883730e941cc41a981ee03fc1748111017e06a40dc8b59071a1ccc5a741b9817e03fc17481a9022203dc2838a85071a1ccc54141a980d2141c54040f78e660154028878101fe4b5410380f72fca0ba4088932d0ef602fc308866107d228ec3478b2528f2015402880bf12720e2c20696f482bb16c40d4412587d2109402840ff822202fc7f88781174a044407b81250c2219840dc932d0e6618b402a83e902ba1e9c4d08ed70a5a03fa0dcc77b0f020154a3c8756824b03dc1778111265a1dec3c080bf00aa184448d8661174a4adc31687950f521ccc59883e9024a05ea0aec05508f60142092c05101c6128c05c812508ea14e42969195201e431c8c2800b067e24d2092c0511d5e1c2c1c589390b8e049462b8879155a04e2092c11317221024b7a41118ef6015430888d3070a05a40b682070f0257a407b92d510e20bba07bc61105ca234c07b8531291903de02a861111a603dc39989a081ef015405f82e30c22234c3bd80f728f2015402880bf07d20b8c172853906ae002c347817d108a189a07bc0550a0a14e41ab40bf80aa01e629c819680ab1e14332815d0f0a184433186290c5a4d6405f85330a96156c251807906aa0d4418e82eb0da605d402a80f7022243bc8bc9091227a26f41438fc881ef00640f6916b239e436c01a80f71b5e54948ab82b7203904460ba8019022240f487981cd12ee23d2088c0a7004605d400c8111212a1f2451088b48223073401a812510de21cc43a88b72516226447a826122f6177412f870880ab02fc308815d0f0a198c31693590a96156c03c835506a20bac0dc8055017e14cc308815d0f0a57c453e8c770cc618b49ac854b0ab601e41aa83510a5a110c98893a102224fda02ac74d2a424c449d0852d088601520dcc7850c22198c31680bf02ba57c453e93590a66152c2ad807906aa0d44296844326224e84bfd811180aa06e4a2f40558046015491981108ab71e1405f86110cc618b43148023144203c22a5c079027602fa0aec73900f302fc17580230f0a18441e481650ab61bf41b9874b22960ddc5ab8085105e1744447815d0c4a2b5c2a5883f24c618b48a1801700422884223890d094627bc15b80791b021e4cb7d455b817e18441758785079205945224553840e085c0b492f68a2342ac0c544398c16330a05fc7850cca14442a9843906a21e1430886630c5a4d640118019132e0b9c05f82bf187a03c429984ca817f0bb405f8b27010202b447840bf817e03c2288c7850a21154e4dc87850c22198c31685f526b2008c1758e39042e265a21cc7850cca1e1497443ef8a6607ca1f4c53306cf3e742e68050805314cc7938029098a12e47d18f271f423e5c3098aa3001632a47c940298c26111c01485271f3102ae1b383c8810b02ac04286e50af21faa1a6c3b307d102ae042882f069a57c4011861107de299c315862d0f522c1cab280050e7214b42a980ab05d60f4414f40ab85da008c05582eb012215ec2818a98869b0d3432d891a869b008cb828659105e10e424a8726853f299447d408580461b8421c829f0c221254af89351069a1804316808526a218b417688f0892b008cb828576869b184437086e50046273214fc6e52ff22974372834d00461b8421c95f1105e0a7c011826d028a184c4fb8bd10686065c042899f1d110d3601186e10dca2004af88495069a35a460f801526ce0afa1a6c4950dc2008c40095f1087220bc3088ad70c0218b404286e12be2008c56b862d0c220d34078449593de1b94bfc44398bea17e42f787492a1507568f780190871046e3cd881f045a069420585a503c65f3c242811b03a9121e1de90b715b512160f1967b0ae6105a210c0dd084228e21c5c6f513021572144cb6719c62d8213dc373176d082e80e8fab108247320fccc03079d06b63ae89571495060e21a8242811711ec6b040198306185c00c80230d661ab43508d8909761314a46831709c2459c28482b905de10dc21a81ad0a2607940f881f3243a022c0d5803b0a5e14e42ad8a33171635820f2c1a9092906b6a469167062e137c9ff921d092a16220c1c019222a1b9400c91150d560bac1eb801903060c5c3568452830700640c186ad2501060e30b8019222a03c495a89690306459cbb580bd2d8a084437385df0e11060e30b8447002a4ad400c91150b32060c7778289057209ec22789c121565b120c1c617003214cc0c184bb0b32114c223801505723bbc22790ab24e62eac5f441838a7214cc30b80190046060c2518487287a23c429684e10a2602f44cd418380321664356927d041500661c4868905da0ae417480191b12128c25d84c50d660114172947f03061c2c4dc81ad03ca31149398c4f18ce2ea460a836a83cb011417497f5090906b607182ed014e0ae41748d890032128c25d84c50d660114172947f030626e4b40844f090a14b40d6418385d2006417684c51b120114a3f86b30976) (ReplayFast.packedGroup 6 0x103c2b844999f663ec47c28f291f4e0cbc750446580922ce222ec1c918410f5e02492c48523012496280f0851b499c128805084f3008c341974e847b012401185ce844b18f41c4876f03821e42110c049057d082e94785771132179c60441fb88822d5a043c5d9010e08820efcd7b014e04fc00b88ef15c103663a6828d01b104fe0118389027e184c3f14173a05e563a09fc2ed002e2b8468e8d7b2dde3dacad6802300920e2459c939f027e09dc2bd84fd09c2344c24784410bfd04fe0248b39140e33cc1768ae102ca0e246438be10192347c3ce881921661d345f1817303465004492897903bd03665d48c4718ce338c6274017adde0e246bd80a700463dac06c820b044a50fc27e86c31a7e005c009801d04aa0374927976b04de123c2208e9e802f029ca1f86c3027e005c010812f03f60c1c13c85fb25062dca09fc0a7287e1b0c32b813f047a0a442fd84e2852309bc2348635273d08966bd80a704165bbc7b58389075a23042298225047b563c8178d9c844b0124112826f273e2f4459c42258d86008cab484e301ba351c2fd420b8a420eb418b41df8b561f3c70c40d9955e0eb457b404985d6006435686e501e2114c02480d9181e1aac15c83d7244105ce112823117c5012602486c309ce5ea206cc0492f521b0c27384e301ba036401186790032185c4d68a5926c23eda024c69d0d4e006426e82ed004626b417586e5057a01247a6926700a205cc1058a652bc20a42024c6a700321ab402481df047a3df4bb5423d9cf611920efc6e507ae1b9c36f869d0d4e006426e82ed00461ab43558167119242fc36b81df2cf24ebc11e845d1181012637386df0d3a1ab43538023009223243f6858f26821262024c69d0d4e006426e80231d3e1b9c36f89ad05d61aac00c804922421efa024d57b072e4b3c0248050826b04d4359911488cf26743e044218a06263209ac61703b604d488a84c503ca110ca468023003210842338d351a4e1c8429187970db5119e30b81db026a445426281e5291a138418b85090a251086a468023003213ac4d78316826b04d42629114826b36240ed80230c2e006488a948d0d42108423384df0ffa201436585cd0a5e04d22e6cd8903e5119e2109256826b110c0118135129a119c5338f4d062d147e28f8019033d147e29c851e833f189c0cf800b067e0ca485c451f80324862243c0b901e111e61748d1a86575d5caa480231a2d0c4e06b818f0a721e3c0538023147a523400f926082c72a745708af903c62bca06bc3130076029c01185390632035c10e81311331035e0b18adb062614e41e180d7014e52345628317090e0b4c1954319acb25712189c12d01ae058c56d83c5014e4c444c7948107860c4c243944705a621ec56283170e3e33f4b628479224d0c4e053948c82c7183c1898c1f063259640b181968633008c010801d06310c4e03c878e81af035c28f81070b4a14e4297878f147a184cbae81638076029c011948d0332058c38a40d78a3e041c1de83c300760f1405380d7031a0c4c2e6451fa7de174437e851f0786379228fc5d10dfa0654399851e8ba3065c9f785a507864a9a2e6c487291916962d280190ba2177c2e697568c03183449945df8a6a029c2e8948d222a12e49d092568bbb511c02545d18b9a14ccae245cd8c26246c2d2853527421e1c1de83c50786006405380230b9217344918703003a0fac3189339111917362d280230b9a200401185a50b92184c2e686590f5e14d49d093110ba217742e28527088612e410c8ac88bbb08dc3b4887a8ba3029c2d28535274201541e184e30fbd173630985352742029c0118077043a1be205fc021002a02fa2d2c535032d165e22094ea8b172b8455783ab151115f62be8b948aef1f1421c4285850a3dda2b8c0ed0e2648d43d64565830e4d120c4c2ed2c4e06222aecddf194d156e18e8fd51e623f0c4508f6084a71ff433a8b630c66094a14bc069147e2f7414b454b8ae222a42d08bb28a63363482243a18742002a282c6450c921e42233c0531922119c248924c803f007c5e844958a6a1faa1f4c60b04c10e661b98435086e2eda1c7c52d06b50e366ed897c87031acc0c5429185d60f5c3558c448513006441987ab2589097e69882518a0235ea113c779268249d47f441b981aa1aba0d4c1a9096a12cc8d941a9a03212c480a401f843a007c64a87c6830b0a447b44151a4b6526c71e8716829b5b7c784413980da57ba081c251057d03fe175810301fe04e43c283bb0782053495383e6829b04e41e082e9158904e610e80ff106a0ba496a8209010a0d0c1ae8a3d1075040e17582e30a4e04e410e979507820eec3c2801901fe0ba43098a1f042a3924b0482bf0b9210d448483eb07ce2b1207fc53500760ba450f8139078203fc207806d01ea0534081800505c610d437f4139906a0ba430992d505d60824042821d269a138ca4640ff80760ba450f876100321e141dd83c10fd60afc297868304a20bac1718435244e087499680f52f2a089c4968151217a26a4347813901fe3dbc6418265193505463f58b2512720e2c09c840d02a104e634781851ebe3e2c3e58fd2824b008c01d852f1b6e155c3ed8e0681ff141c55440f785122e02065c05d00d102fe1568848810b032c33280cb017e0154308866326b218ac31682eb01ee563c1c09631053e))))) (q (q (q (ReplayFast.packedGroup 6 0xba4b4080450266499403985ed245a0ad400d92d70c2606a47a6958f070a202c92b846b037101ce17282bf24ca02641749681008a04cc05382ed004617fc32f867f035201ccbb09631165e06e617686ba80e70d7c176865f2d02011409980a701c63d341c280690ff606e40ee848b007a141436c8fb121c244b4017807283bb1ce44dd41b985da01a453d9217188a062c0ee93da8353029c176827d12fa3d3453d8069242e03660c581dd0995026617282e92d02011409980a705da17d42f793d903720264184827d01b225f432f8f4d00d21e4414b82bf0352485c93284cb03150a5e1768f4d00d20a5c67b8c4509f20e0214bc0e3007a3e4c862911913ce2b7a06cc5f505ca0264184827d037201149ec85ef0bf20ba4b40813305da008c391835923fa0bc4aee8e6f05465afc06c8501052d0a8e17282e905da0afc93284cb08aa0aec0a54099837201149ec85ef0bf217d417282e92d0204cc05382ed01c60c740118019057e499415a88af099601bc00d92d7136a277c22a82bb0316407c86e809923a906e602293d90bf217d417282e92d02029c1518019057e0ad400d92d7136a17d417285f9008a4f641518019057e0ad400d92d72d0249942f782e902660bb4071802313be1c8c330851b063206e4b8d82232d8a07da151d65d0dfa5ab2145d6d71d0d097e05382ed171e097c1d088828397029c0e540d381a6403212fc2ed0bed07a63aa85d32bd25d842a997e083970bb412f413581ee2c8a079c6670bce2dc204ac39d19d22dfa039cebb2861013e36c803c805b3d5486d802d21c2006402490c5030211ec09a8259098a270a016d0db1eaa11ec016853300e500b686d8f55005a00f403985790a6a013c88181ed17a205f42d28677151101ce4e190da805b438c01690d90d1218f45af86d900e614d486e87eb0f86357c1958d5c80e718f487186ef21b63d540f6807301f2116c86a402d805a14bc0f6402d805a436c7aa81130a5a438c29390dd012a3fb423d80f2812b0254039402d8a5a43540e5803d21b6180c7aa852f03da00b441090c502fa149c86e84750d12438c5b287eb1cd61f0c1458d5f21762e0485297750e0d072e86d8f5521aa11d4042852f21c607b404a8fed01e6013c86e40f38d12166c3e181cb0fd607cc5fe40958c26436c10a89c280e7438c01e90db1eaa07b4334828b1cd6429497690ba809f435486d8f551fda149c29a90d903da03e4042817d21c6216c487893a8083254426a403d80e6013c01e813523b100f601e96c5009e010403981e921be182c01e96c51f5e00bc12e889311da013c03480412256471c4f6809509ea39dc0794095a1be00bc12e889311da252415b84ed1cee456a020c68909b900f693990df0c16013c7d7802f00e601040348095056e456c336825d1126228c476803d127e13fc27a8e77238e07a625e8e36812b437c5f8902080831a2402790df1f5e00bc0398c0f097607b4020902101ce02548e982bf00e60b4c17783990e3e30a457240958c161a2493582bf10ca0b4c44d82ef04c20e6438f4041897607b486f8c0f0c16013c7d7802f00e60adc8ad809504c2224c45188ed008207a44f684b1048a474c8e681bf0a4e05f45aa91c883d33ebc0398e77238e12f4122812d09cd02560f6804f21be01cc18e871f068a4bb41b985e123b6124c936801d148e12f4a4680df28b5010603984cd0082471c4b784cf05824f548e04041897a1b3201ec041007a18e48e0404fa1be01248ec860b18863ebc0178073009e0bac0f482bf012a128c4f684b1010209148e9812d093a2aec299883306b60f4433441e985ce01248ec86d300e60adc81080e70d26471c1f18c292cb65e048e98d9313290256027804923b21b4c86f8faf005e456c3368daf2f760a8c38f404f809247646218faf21be01cc17382eb009e408415b915b012a27b4258824523a647340f485270a6607b48e4952323b5025633686d3005e36bcbdd831d181e5b146fe8833168d013e173804918863ebc03980e7012a463c20796c527aa2d1c1b9945b13d220cc13e804f2e8a1ad48e640958092437c046809509b90bd6024813480e7137c0f684b305ea36248ec80730962474c29991db0a4e4b8226fc07305ea36248ec84b109bd12ce03982f5239a36248ec84b123a63ebc0be853503d90bd603982ed20422ffc5d684b323b2076c8e980190a8d01ce03990211b120bd425d81ed01723ebc05384e789d61a0217ad1d921be182c7d780e324e624fc4a4804122565d848e04073811a01cc26e82f522b6437c03991d90c163ebc05380e3181e5b14bb182d3238227a402084bb03da139c42684eb82fa4732273c31d0e3e0e6433844bb8546437a17ad0df00e647643058faf0056038c03895a70cda3594b698099181e5b141e982c1063a4f5490591c122de10ec02082f481e70adc8ad40738032303c86f8faf0056463c2cc84bb238e01cc07382b922b603cc33989a306720cec28f83d303da38748ed44df8a6a474a26ed021081f437c8ec8faf24e62fc2151cc0f003247643058faf005e5b1429c852f0a6a47348ed91c90aaa2fa43f587c3081e0a8c81084dd27aa5d8c16096d322b5137669b91c10a7e354a207d1db003247643e191c90dde182c18e871b12ce22741f442a380da00ec00c91d900460adc8ad82a3238e02046028245014e) (q (ReplayFast.packedGroup 6 0x214c20e8d4e812708cc48f8917110e222449281d703a6053c70c840d022605dc65b944d16f9004604c8d5d15ea16fc5fc80e50126023c279948d002e35540d282330046323420f80111c32036442588891102247c9c9967b0902142c08f8b7d0266059c989880b24ae1db4067411f802e3554ac38561023e353c1928cb681b316fc5fc80991aba2bd411984f3011e024c0728c8d002238640a780d902ae0554ac3817902ee353c673932b077614ac00540d98b7e2fe404c8d5d15ea08cc279808f0126039464680111c322df406c81338b4a362a06ccb7d029e523401185272f5e155c22f880b019e04c40a08714819f08fc0c94011883e005c6aa85bf17f2069425180991aba20742cd8a5714b6249449388ad122e212c4b193932cf603f4008815302b62df495f8ce6802310f400897ad1202262c24486b9059902662de80cf15ea03c40538b7d0b822fe42cd802305d2346c06c8cb70e7209fc04c817b11fa15846a7816b08be4eb401340d98a6a2ef2067c5bd28a9026623c80a716fa10a441593451c0a033c1fe83892b3a32dc68289032c3d005e04c8af505d2346c06c80171ab9046e24692d1136d036657a80a716fa016c0d885b52f21005e01185b30f4e046c1748d1b01b223ac00b8e87030e0e545208cb7080e2fe206cc2e91a36046c01193450aca0e545208cb701b22fe208dc0a716fa23f42b085bb1a9d03660538b7d045e20ac21888e7110a238c43e87a70b66108c181808d0b2a353a04cc0e302ba5152045ca1f2221016e116881f0f6e10a4888843111ce22144958bf90046022c828805b1c3216aca378d5b0ac207640ff8d4f02fe05f40b5831f200e05bc4388af481170234116881f0f6e10a4888843111c2258c473892b17f2016c70c8d5b0ac2353c0458d55063e036404c968122290366b40948c81330264116881f0f6e10a4888843111ce22145fc90510b562fac2d893851a090266116881f0f6e10a4888843111c2258c473892b17f2016c70c8d5b0ac2353c3a9808b1aaa1234a1a851924d1022e4958e1911ba22141168419034a3acc08d817701ca080a039c3b30f59009e01382e500e61dc4bb08019057e0e2404c82e92d02011409980a705da038c011808b01b23ac47c78e7d2aee088c32a8d15171e071c0fb803d13d200b49bd829511ce16acadf8fa51f623eb446e8561045616c49c985591a990366176844700265b440bd408b80e6009c00c82bf05ca0ba4b4080450266029c2f585ed0c26186413e92d7278627041b9801b056a110429a95bd0376390c39f821b0a4901ce0138019057e026417282e92d02011409982ed00e603640ed81b922922844b6284b503ba1cc4220818b153e0b0c0e78d250b121b6429a933d011634320eed6c500320bb40118dbb13be3c1c11141b981b2006415f80230371076e06c8019057e008c0ed81b98d0606e20edc2ed00d203643b0801903b600f436c8fb121c244b4811847d10d1076e1749681008a04cc01181db27f217fc220873e83b700644eb8c4481b3006415f82e505d25a040228133014e0bb41e785a924ca07740ed80690f2207e427d80d883f30064071803d0db219042828fb121c2252489641dd85da184c32f41db808a029cb4083cf0b52006409982ed22922844b6284b50316132c0ed85bd19f5076e50880192292038c18e855b03b63a8462441db8032452425a8b210cd61d8c433894f253a14cc4014073804e026403985f30bd600641749681008a04cc05382ed0046076c8a48a112d8a358425a81dd03162a7c34081f9039e07244eb85891a4a4c8436c834f26122ca499e41dd9ac25b1405382ed1d62088c06a977d164a171c205838a83b7006415f82e505d25a04022813305da01a40ed85012d69076e17680690be617ac00c80a700460354783977d24ca24e40fc8ed113ae0772039c5f3004e006415f809905ca0bb4316862900e6499415a817b0042015400c82ed099614d41ad831b076e1992039c6290c5a5a04b1f80550be617ac17480a7004607e415885c907d628d41ad402781320ba4b4080450266008c01385eb0be601cc042862f0c5a18a46498ff903b60ae4993976705da038c2c241db813201cc04280270bd617cc01196810c5e324c7fc862d2c7e0d7415f82b1146901ce013807303b60bb47a680690bd617cc011968119260ba4022813303521cfc90b8eb103bb14046df41db804e0bb407197610c6607dcb408045004e01cc31997612ece18dc0998c0f05d20bb4111818505d25a044f081cb014e0bb468a81c72d22073c702407380e6009c2f985eb01320ba4b40804502660bb40118c931e9a1cfc35981a903b63c1c11189e72d6906a61768069014e1404999402781320bb401181a9004e1ac4b5f8990804f009c01181a910fe026417282e92d02011409982bf03ba3d34bcf82ed00d2278405380230bfe36ec78393f9188a2cdc90b41dd804e008c0d4887f013201140428ff927f206e630985fe8353009c04c82e52d020bb4011976104fa4b5c12b801b03520afc15a85ed11a63c6a0d4c2ed0d625afc129817a804f026401180270d624d7c39f8f4d00e75d8424f402781320b94022802300e64fe42ff802704fa1cecbd84027857e0ac41749681014e0cf401386131e99009e05382ed004618641ae8359020e00ec013850f153623ea039c2bf05ca) (ReplayFast.packedGroup 6 0x1c1c7c286f124961d3a080c95911322544a35836112e903f61af8373102e3e12074c2b701ca3dec7d980191f6214bc7d48fab01d23e1408080fd06be17a40cd88b9117614fc45288991f4a0fa434693d481fb3eac29785551f5248c4583889f1f4903a60368fab0a5e15547d4801906e64bb4a0d8fa50a6a113c29f8fad0fd6332a072cfb300320c7419783451f0a07b41b992ed00da506c5838535089e3eb43f5887880e710d403940dd80320afc043c2d30ee20bbc1d98435086e0b745b1808681b312d436c821f0066181c336820d1b5e092c4a2831d11460a9ca6282c107a60bdc9058f84819f4f54bb182c10da23dea018c0311e51032e7aa86bd1f5614d47d680cb0a7214bc7d98fa90ed61f0c377825a81970cec0428fb2819314e47d940c79066070498b82e708d9022e04c8579011502660248b4c81270e7c1d187908117022c02487ea811701246b18085225d010e57c82ed008620cc049808b11620f5c042809926ea12343548711025102666ac804310660bb404988b107ae18f4633842901322ff41738c8f042637ac675891d0536239c07388850fe62ab478b409985da44cc0454093808620cc63382310852008c1768b81144e017404988b10d860f5c31e865b119a098c2218219091e1244ba187d12e9e0f8c2fe86cf22124ca2029c5b10369010e1188429027e10cc473892b0126014c6af82310086354c02482ed1162157c9ba848d0b36037409497a928163b22021c04305da22c49ba82110b621d92029c093046210a409f843311ce22146af802305da3564021805312160424458816725b62ff40d280990226050c5568efc81331b0c51093a10882089a029cd59008621e44038043046e008c04985a10b3608c4214813f0866239c43688e312da244c6af8c6705da354c08487430a7a22c431e864308861b0c029809901d2530c14a80c72846493a063c44904de15242b9844120062e8c8534099818a0804a8240538d8601242218237027a128c04693890996508425281af249e014c1f1920f058e1ee48a4409385da022e57c84fd1a8101ae216842b04622bda02dc6190e79010e6af80c71701005e00c90230c063fb415f84570d363fecbb1901a802302645fc805b008632dc00b8d05002201ac6ae84050bae024a035c043196e016c1748eb12229004604c8bf900b6004400c83c1077e0eccb848d5b16fa339c0e18d5c802f010c65b809917f2016c008811519ce01ac6ae801707820efc6ad81c316f9005e02d82e3191a0ba457a80c9008632dc08a8ce7002201ac6ae80cb002e0264b6b92d5106a01a46ad839b231a022c5b68b7c8197107c00b8d5501322fe40d2822900b6090411f8af516fa03240aa884b1102047cbde406b8e722052021c09917f2016c008804300d6081411f8093081a35748f782b9264d01ae035805b00860b8c00b80992dae2fe400881d51aba10340498a1f00d2356c33283a7231a10dc13d8eca80d7010c04c8bf90452005cb6b805b002235540658d5d081a024c50f8d5b00d64c8a065d61503a9024e5be801701325b5c02d801101260ba457a4043802e0264b6b8bf900b600446aa8d05080201a406582f105e6339c3fa8d5b074e514c8c6804307722df2065c05b0022005c04c96d717f2341420082e915ea0b8c64680c908360c746aa81a504524af48b688d5254a24ac4428203290a3bf4695814f1a7a044c5be823f143e033c6ad8d5d2fb2588c41888d124f22014381409980b61ec402d801116fa026468293cf035e306c03688c52fca32dc6ad95870752014204cc0cb0022026469e934f2425032e5be80cb029232dc201914b1ab9032e0a48cb7002e355404c8d3d0b3a004406595872395033e02d8195078a0ee40d340cb87a60c7402d823b00224f74955941319cd026602d823b0022005c6aa87b11cae50941748b7d0292341457a8cb703fa35742cf84030127032c7d6405b80b6445400b80930132023406090508133005c6aa80931aba167c02d8af51a36004404c92a10812599c65b4099802e35546ae859f1a3608d40088bf92222078c20b84812e6d024e02d8af51a36004400b809322962fe4b6b8eb1196e101c95040939a3620ac00b808d01822fe4b6b80932d3a356cbf18d048127346c00b8d5517f25b5c0d282691d6232da047d681043a5caa02dc0931a7a346c0538b7d002e3554047805b1aba5b5c5fc882b1d6232dc225811d080e2e742174093802e346c04796d717f2029c5be8d5501260234254968100d20eac145937911fa15844738d4f11ba4cac28585808127024c0538b7d002e023c02d8d5d17f25b5c41580112d3a27446828cb7264e0ae4b844093814e2df400b808f00b63574b6b8bf90022011404682bd13a25c2465b408f804629044f140118132357400880a716fa023c68d805b0b7e278a047c2e90023445457a8233013235742cd80171aaa128c2df8bf90022346c828911103c6023c20b885f0cd618242798d0b11fe1222008c0991aba2bd425185bf17f2005c6aa81a5046620742cd82e3191a004420f80c901264e4cb3d80cf134e222c1548bc50c121bbc07e854125260f7c28a40cf802e35545fc81a50132357440e859b081a101465b8d05022a339c0458b7d02aa212c93b8881023d022e5fc8d5d080a34142068cb7022a339c00b8d55047e022c1df81431ab6))) (q (ReplayFast.packedGroup 6 0x2d242b08cb3063e4cac2d18cb4819700241748019155a4bec0679142819300241c4937911ce221433782e5008a006406480e5019632ec06c8c9e81cb002400c80a717022d8406cd335019f2ed416140cb860634ac06585d51d7234ea065cd071a82354c4318d588193011405380cb197603245c040cb834600241c4937911be233c47388dd014e0ba41e3835f2ee201140658caf16924e3465a8bc70b421e842c192bd0ac2066a065c00907124de447388dd008a006405380c904b216f49c684cb16f6120453840c980120e249bc88e7110a068c1e980a705d20f1ca1683031a56166c0c3811b06d2353205bc0a3004d02be3e68b948147008c00482e90712029c27d80cb016e02bc05181871dc20b140648ad881970ba417680cb01725a32065c4fb104e023406a800905d20e2405380b90d02061c54f8ee12d3a03ec1628ad919fe32bc0b5977d2b923bec54d93ac8193203c3a9845f0fdd03162a588a918f500a686982952371002606282e900120bb4014821d009723dc0284029818a012c05c82e90012029c17680e308de127c30985f100ee0214b2c8e7d03ee2e3c0318fa300523bb4b8b8654818b012c05c968105d2002417681cb018a5f840f48f8f2aae029c17680c92ece2e3a062c1a90a022892025c2e9001213dc0a582e900120bb4b4680a70096031434082c5075e0142062c2e909ee0022025c2ed09ee50ea004c0a705da0044004808d017202d412c91c32d1a58ec414804b018a10cc473888501962f6c0c380fb1d8a3b846578cff0e720b0c16240cb85da13ec00840c585da5a3412c83ab13c9012e1768011001202e405a968d014e5ae48e18259014a02c40468453075613ec5e18d41058a2b64be79237063e34ea004c023001208e452085ac8013032c17282ed0022029c00488fb05da19940538c1d0519002606580e300125d8402580c5155a1fa44ae8007218a40343858c4f1752319c60a8bf106d50316176821d1e35012e4168009018a032c1768011014e1cac388815f00962ccc627873f12724be4758959080975d84176821d1e990026062802305ca0bb4004872b105a012c0678e4901b205ecbb38eb11a2a097c3099743294d03661769658819f0bb407183dd1e9a07da025d32d0df5002606580c500460b94b4082ed019e4cb413e804b0bea195478d8008819f009c55680a70196033c028895d1271033eb40972a818b032c01182e52d020bb43aa97e103d203147c78d0e818b365c17897e105da004405380c504ae0c44556972b00122e0465d8bfd1a3e0e2c6a9882712850026053972b155a58ec17680111036033c21988e712560bb400492c71c32159443c8323038d0026176801109e2029c3cc97671cfa30c400440cf97c62d9c2ae85c72b45031613180a72c760bb400881350e9a0314b468be31a3e33cc68a8323104e033ca0c8d19124a171c4e540c584c60bb400888290866237c46780d9019e03145ec8c9f04d60c0c68140d985da0044683865509f64af46a0832328c503161768011019e2f6464284f113fa340406287f6819f233c3ce9475059e2eea065c0a7004e112a064c2ed01c607dcbb383ab1a2901c67a6808500e23e8c1428f6480e3448c0a64041942212d48a44031820a04e2004c6c70d963772003cf55000e184c00480311f62006402482f51f26029c013968111a61974174811116dd00c600380851f6600c40038009008214d41b140419e5202147d984b503da18547d58be513b100c60048f29096a182c019804103da25641a2889b2ab200c465840418d12002400380cb1f26040c38586891e523e1424c832f09724ddc7d68041113100260039565098e0d8a003c009007a001c15c8fb10db249cc008400980e200f400382b91f620b9c15b8f2901920024b6297631f4a18147d384b906c5002615c8fb11e52002401e40c9807a0ae47d880c92d8a0022064c2b91f625d8c5308fa506e618147218fa680e3303c01e800705723ec415b8f29001349cc22c40079ef600f40038fb100320bd460780e31b123ca43c49696800f3dec01e86070db219b406c8691001225144a788a3113a001c0648c0f0c3200f47d580cf1f4a01c41158f2917463e9a067c03d0c0e4f5497682c11f0a494429c8261065a07b2064c03d0c0e1b64348894f113a1cdc2644007807a181c7bd866d0db20364348894724923ecc07e800724e63d62003c03d0c0e3dec36c80d9001219b43488945128e49247d980fd019218847d288b7181e033c91892ed1e520d7c7c280e5000e36ba064c03d0db249cc3264009807a181c3368691128e49244a7889d2d8a3db4a688737272a188c0f680090496193c38680c881b33dec3368689007a181c12384b1096a3eb479485270a663ea47d98fab24e610fc377876707f23e4c06c96c512d63db206ccfb3007a181c06c835f06e63e1419781510601036601e92311f4a188421d8fb300323ec47bd866d0c0e091c074810903da0d3c7c286f1112224f4080407180e210ec31080d882133ecc7aa834500323ec44ac88972516042479482bf096a3a841698fa7265a012c92e803d09721b641b28fac82133ecc7aa8959112a492491880191f62040400180e882033e94304803d13d21b64310864d01fb1d9c7d540e980323ec415b8f5501ca3ecc30580e903da25644498899116e254407e81011f52) (q (ReplayFast.packedGroup 6 0x2c2071c8ef01c50a0e91885dc84ff050c126427d818a3a641ec42718626065a09ac6bf026902e62c880b884d7012459c86c3297600e453f8101060e40bc1c34269939e13f40ab425f94ee13f40ae41ef9ac607ba12dc6d913d9037601a808e8013002406e40878012021a021c009008501ae004806a84b3002430e425780120bd20b1c00902c5008e011859684a700245d3424f8012235a125c00908cd091e00488b4848b00242c542438046280a120c0090a41079600481e4847f0024288423980120dba119c0090d1d08c600484d2835b008c0d641838012060a116c009133908ae00488f0844f0024a1f42238012108210fc02309ad0866004861a80cf0024033420d80460a0a101c00913290806011880883ff002437141fd804615120fcc02324290246004809083ef008c51041ef804626ca0f4c02314b10776011833481c3002407041db801215ea093c009024d0766011874083af008c52541d38046210a0e7c00918d9072e0048708838f002467a41c3801221020dcc00926c906d600486b48363008c88441af80462daa0d4c0090899069e0048c2e834b008c5f741a380122b120d0c0092229066e011924e832b00246e94191804639e20c4c009220105fe004831682f7002487f41798046223a0bbc009158500fe004803e82df008c808416b801223020afc009152505760048a9482b7008c69a405f8012017a0acc009268d055e0048a8682ab008cba9415380123a0a0a8c0231001053e011894a829b008c515414b80462c9a0a3c02316b505060118c68826b008c50a413380462532095c0230d29047e00484c08237008cbc941198012091208ac0230f5d044e0048c2282230024584410d80125422084c0092919041601194368207008c96c4101804648d207ec0232465030e00480c281f7002417740f78012090a077c009159903b60048aa881d7002456e40e9804617fa072c0091521038e0048ae081b3002457c40d580122b42068c00915d9033e0048abc8197002457840c980122c4205cc00915cd02d60048af68163002455240a780122a5a052c0091631028e0048ad28137002458d407780122afa022c009154100ae0048b14804f16d40f74009804e002411c80ef01a2008cb4080450ca2051c9864027816a0026004802b00aa029c174807707a2000c013402b804e008c053800905d201dc1e783d10056006405c80b1014a0adc593871301464524b6285c30316026c25885890b6606f439c810c81470b9401380b90012029c1748077079e4f5407880c927620562047c2711c4101de0138077011e0164004409b85da2c7a047c00900ee00644eb802b004e026c05b82b705ca02e4174808f03162a7c22788b30b8a144a047c02b001201dc1db8027013648c405b82b705ca00648a480b905d20bb42588ebd2c7a144a03bc02701720ba4015800900320bb4172807701364f54b6283fb01460b0c0c8808e8147002405382e9078e009c05280b1004648d407680eb0eaa0b9403b809b27aa0e1c1f6802b2d8a02e4176872b0efa35842968a77124249e46be8b828137009c05c82ed01e25d9ca41831880ef0bb47c78009004e03ac05880a701da0ba41e380a5004648d43aa8677176100ae176802701722792013c02700560bb403b82e90046026c33b86131cfa088c5834027804e028a064c02b014e2e544f940a381360ba401592730a02023a04dc09b105a028c17482e5001200640538027078e03245da930513aa1bb43d2830f057d032604d8009014e0ba401383c70eaa5a0400c82ed070e1cac4ea8f8f1c8902de003803d01670a5401640a3808a002400c9335019e026e00480270cdd00ae176802b0021023e17681891955016602a80028057002417480190712029c176802b171e345411688292d2a239c49584f100b219548a58bf3011e1e646a189cb025635142ea8d84811f0bb402c865500120ba468a8389014e023c3cf8e0506da19ba047c2ed00b21954243882d05da1cac047973c80b30bb400482e91a2a029c16480f1071229045f995bf0f3e1e640b580592d0205bc0594059a6560c7c28585871a8900ae0519771008a002417480a7104e02dc33780cb0056329c2ae80a700120ba45b3977117c60bb4b4680452d0200641c480591a32168469595e71102171c48b932b0a162cfc5a1402b81460114bb880b7001219bc06580a705d20f1c27d80232d0200641c4937911be233c0158a9f01362ff4416938d17ee1cac2de82c3248a132c2208bd92ece123c12792bd05e2292a04dd771014e00241c4937911ce2374022968100320bb43db805918262fdc7028b252656142c5a184810afd01662d8811a805700241c4937911ce221405180452ee202dc33780cb05ca13ec01180a705d258ecb4080c90f6e16ac06c811901360bc402c802b01ed026e00480a705d20f1c3aa80d505da0e1c9ea8f8f0fb10166004838926f2239c44280a705d2028cbb8963b09f602dc022866f019603242d5968101b2046417284cd05e200ac12c809b270a14cc02c409b8f6e00241c4937911ce237444282e9014e038c5bd8a5303c63acc17c848480b30bb418c89b6805716ac004838926f2239c44288e3118621f441384fb01c603eca1687d3023a07fc0d0802b068e0d2c04d82470c1a252442e89fd1412309402c883881b300241c495bf014e) (ReplayFast.packedGroup 6 0x84c9ea8b0700060bac12381db08120242029c2e705d6001402e800d265a014c1de845080a7003402e8389000a084c029808d01e2076c060881f2586060c12988e717a6102c442819d28dd014e0458246800b0bac002403187a20f1c32d87ab2be62d5a002c00d011600c406b80530396016400280f28087347c415804281e7022c0e5805d001a0154046804902d6091c0ed8253049e601c9fa881f0f865a7202cc00708f60014b7d816a80a70174006803101ae022c02c81950dc2050437483c925d6014c5e88b0680a7022c0ca805d001a0e2443c800503c100c602e800d00a6050402e800d00a61dfc32c865b1066022c3708625022a01641e380310d0619f495c80f3006e04060369451035d03ce02e800d00aa022c046971f137e0444078824703b60244be7893107ce2c94241828c8063045402a89eb2c360e1c1078207042e21ec01884e30a3a024202cc00d00b20172029c00d00ba015400183d0803b29ac537400d803a030400682eb00ba109c1e7803914f2007403689c101e2014c0fc91f9172a3584229405385d6109c0d5806d079e0f44183838f10d5007602980ad05d603cc01c82b70586131c08c805d001a022c093801d026604d408082190a5e05341db8057254a14b405b83e7034d053629689c102d6072cb624101803a060c08082c308ca211c0de80011d5a05344da844105c905363b083b700ae02dc0628da0826b00e40798053015a040417582b70586119402e800d182e0fcc1b98b2b03f60a5a099c1912ed5049e02982eb01e6003402e81270d860ffc14b826b07a1049e02982c301e600e415b80ad14fe099c175808b02d604360e580b681e7017400682eb079e0a5c360813480a7017417382eb0472044c01c800d0116111c21385eb079e0f4496b964b00a6001c05b87e100bd014e52f8d611889003602e800d076a014c1748167021a00e453c844726220d6c2f780f30635014e006805d05d6022c0b3812702d61b0c0298dbf0a06057a029c3b502d60a0c1e1808d24e60e246338c4f1752285cbe7875b00a63182093c0b701160174175816703960b0c00680f3056e0fcc1a793108167001c14a803c801b02cc167800c81e70b0c559400d85d6085400681272622022c16184c7023258da006c12700ba0bac10a9311016605d40458119026600b40f68007007a0a5471380f316f200348eb40f383da012436987e104fa011c1f380f322e104ce08c88a700ae05749c181330a0621e2099c589056e37f41f8412780ba0bac21381ff015a01b401b80b30712022c098810508ca06549398007024e1b0c0cd825502ae457a093c03d044e05ac14a8b64816714e4213805d05d64c4410a808b071211940ca9273000e00f409394170166285a093c08b032a49cc161805d07920e2417382b7205e0fdcb628e0f142d017602e8833024e555c164412780ba02ec419808b0092196c32c87dd000a2c2c099816b0d7e1b5417581cb12b902ee41982e7018e4cb43aa80850f19018643c806104050176175805d017600e4232814d0232049c05680fd0d86495c8b38f7d0719049e0938d87047105369dc80c104d103f6113830302d502ee042805d05d60adc0248613000629941cb80bb02320534228939e80bb022c024815501fa43448c891a10332002c02e85330a4e01448dd91a7143625d202ec04921a2274c0059191023e46cc0e6805d010a14b48db91a7052a295202ec11f00921a641ae8bcf277201720ccc5350a5e14e48d991a713e246ea0aac039023e022c024811901024ee402881990a6a14bc29c88e50d3205542984199897a014401c808b0092002c0be819914f20d0c34c8c36833314cc1a1835d133d03f608f82b70da6454c07e90c9230e00bc0cc800b067e10e42bb82ee8333461c02486d30a6a14e434c91a3068210e207ec0fd015a0c2207ec0fd00720b9c15b830900a2012422088fb24ce30745e8820c81fb00e40458049061202b426380fd03320824bb5824700f21a62184c4a704d902ee85980a9017603f20bbcd6b02ed0c0e1d681da82af09bc012924c81df140c0ab405d96a203bc02e8c34860311fc2398fb885f3110407442f79fa211d48fd40c38102030a17ac0fb05a6030415f42f3aac603ea090c97f2ea9027e0e4809f001e0482177c7c9234614cc8ce42ed8c061d1c12e411f86ce14cc29a800b1f46095c7d0811f1e4e149c7cc9535000d047e00582571f423e8c304811f098e065c34082b710b23de47a98a8f0f8a037208fc2571f4212c42538a231f3a3e5c29985270232047c7d18f99037e002c00387c518023d4a174c37f03fd05de0bb8ca6835f381c0d840978e5606bc3518096835f006439597f913aa1e943d181af03410b960248a4885131b0c14442dd8092337a167c0492a910b36024871c83ff01b40ff42c980921baa161c04918850aee2b394be8573095c6b842a98e5a409a151c6090a190a6e505950a846f1b842a842018f02080206bc167046e035c3324215827a187a0b3c29b0b7e059a0f0c091044e076c0888c6f048d059e14d823705464f7c0f0800125b6059c23485eb04290a8e07886c3027a0a8c88284e2854704f401c8a18853726c409e9310852f095cbab40e581ca01845a042858a020a1213bc27701f50a362df853a851742dc0844249866e2b2c8da8249240e1dac8fd42858a06)))) (q (q (ReplayFast.packedGroup 6 0x58c4ab4964b02d63584a8586e9148a299c045808900b9022e00a80030092132c0a385bd0b621ed200ec031002a0074045844317a211941c381b1042e1244bb5408b802a0de426c826f0c72146c24782f8804b008c012835f063a0054251800300921b4c0458f2d1eba3f3404c80331b5e0c141f18f7e81330054251800300921b4c0458f2d1eba3f347c493770066382c6d788930bce3dfc45b82ff07a60f8a012c023076a00c400a8003009258c45ca875f02e249e4012851b1686026453486c3226a123c22f8813088a03a204cc02307660054001804906a20c14bfc80072cce072a035c419130a01aa048c10f10c1012e221801500060124265848f0d86204c23082f88047029c00a80990d863c941eb88370062012c011809102ce065401e8465273e05d400196c5000e005e23e81c3002d026601180a7006205ac04c92e91e99026605384650046012c00a8165070e0264792891105b90266175816702d6008c05381952d8902461e8958f053d008e053804b00620054001804908ca02ec01182dd0122132c02d83d7064620dc04c80c7032a07cc09e92252e01031e01e80b7000e11f46154099814e005400180490996016c1eb883705ba00c490c8a0f07a2059c0ca927310f1016e001804900b5024601180bb002a12e48b3867b0121016e1738c3d057d008e05d80a7009600c400a8099184e52d45eb805b0d860f5c271883704de4a0c01183ca80b7029c04c80bb012205ac123805b059220dc0ed8409016d016e0488031014e0264a5a8c270096005400180490d8a383402d801b0bde14cc29c84cb029e33f498880ae8177029c018801501761bf402d82cd1e4902ee81780c7014e005404883d7106e459c24786c305ba012c1be837300060124a2384e304120afc05d84bf26d2065433440c7814e0b74025837300620d0c81782eb0176089c0ed9579048d02ee08386c30076066a053c03117a2005402480852ff20bac374808500622184360861308a2542caf8804b014e089c048816b03b6091c3878409300d029e00a80030092056c271848d042e06b415f404b8176029c01888f3002a012c1418d8f02d60b247928c0f106e091c20481da8097029c01888f3002a000c0248f4d02d61b0c1eb8f25106e0e5c02588f901a502ee053803111e602441418f4d01da140c61540a7806223cca858085092e024417583970d8600c408f8bd104663df427140438086281408f806301c9010606b91e0806300c40208296811b1f14026d0b1193a200a020c6bf0d8200c408d82ce80631b8401880030092010402682bf0cb2196c2e481151066000c02482791e7e2a8c3f3404d8062024432c865b106601042e4811502a21dfc0428003009201744ab8f3f15460f9a020c08510660a6c3c687550082125c048404182d6012405d8f7500e2021414d82a9048e1f144ae403190660f5c0208031002a000c0248237168500c6020803110660f5c0a0877f0cb21b0c02683e300b901365cd89be808300c441983d70282000c0248137057d00c6419801507ae021432d8711043e123c094401f89725ea200ac04d003e059c2298041076a0bac00a803101e24534b6280a7057202340c540a78062007c020804d076a03c48a6816708a60f0c17580c7011a301c2b48d0c809b029c026408d818e00540188003009202348a48a110a4e14d429989ed095e1f5c5908fbf17ca3d02079d6690a660d6a026c0c7172a007c17583cf009a031c00a941924f240bc93385270119013606382c50082031c00a980b15b10106175801f00820f444198015078e3a94397872116ae0a5a020c041009a0054299823c809b031c00f82eb05ce04b4020853926224e84296884f002a00c4299859301e2086c36184e50a26029c63b404188a600540798031009a0102079c01f05d6031c00a8031059e03c4bb58b17274214bc42740c7818e012401880031d11031e00f82eb09de0e240c38e04814f005441982908117000c02486d31f9a3cb47e08f5d0cd6262200ac0030dc2007c02a80310092307c11580f1002600545e889bf09c204843d593c9057d007e018801f009b459c078401f806209b40268085003e08aa026c04900063a2453d8465008208940e082eb2b6211ec09f4031814e022c1738213014e00c404586c3018e138c0268f4908a5031e3168bd10402007a026c031014e05140cb82eb04da000c024821708a63dd425a8a0d009a04fc99987190895029e01880a71e9a114a053c2e70062029c079902f0596031c23d811f05d6298477b963118ee065c8908177052614e419d8fd681e7114c01880a705d6000c7a68185018e0b9c09f8c1d023e039c0da40a780622cbc229403181161b0c0188297011600c436182eb08a60bec05383d102ce097c05b40a78062022c232845305d6000c02480a7057e0ed4aa0828300824edc58b8d6081af0c0417b91e68063022c001804900620a2475b40318062022c3618bd103ed00c6175808b0dd20b9c10980a707a200c414483e2814f022c0018049057e0f8caa0828903760f3a018c08b0d860f441e380310cb21dfc32d92b903fa005400d8021293a066a020c00300920102046c003009244a2045c00324ba0882030cedf000d0176001822080b31f9c1a6405380c20312006c6f707661bb2002c503014d000e002805d001a0154045805305ce) (q (ReplayFast.packedGroup 6 0x5147e5407d823604b405c806b01ce01f40968147023e0f4401e82571faa02c411a856f12e61f149b580e8828f02e40a2c0630045050612d914880fb0e249dc825100f904fe00a856100a504de0b4816d03f2389206bc2ab00b902c606b8501016104d6943805c8267131c2c4413193820d72095c4c300b904a621b847081cf1d8407341278e660262090c3592432026208dc5010a06012208ac33903d904462cd80bc821f0d44672410d86ae067c04c4059820a10dc21a851d00b20262085c0ff1e3504263248f60820b0d0c1ae809882071ea44684101846610340e740fd93da43ea07dc0ff00d5039e32580e681ef2fec5fa8cd51645015ea238074803b1d8404b8057143e0072076c6832be1036606c80eb8a0e0042074c50301d102d632380b481d3140402140e78a0a01a2072cf610db23d8a001c00305e9038e00182f281c3000c60940d78006038a069c00304e10326001828a818f000c12c400980060022043c003010d00460018010818b000c18940c38006090205ec00303c902ee001823080d3000c03440b9800608b205bc003044502c600180b880cf000c03340ad80062b6a055c0030439029e0018562814b000c0e340a3800606e204dc0031325026600181a28123000c142408b800633ea040c0032c4d01f60018d3080f3000cb6d407780062f7203ac003021101ae001866480bb000c07d405b800603aa029c0030191012e00180b08093000c05240478006028a021c003013501060018076807f000c5cf402b800600aa018c17d08fe2c8a010c3d329c9007e3e2803c8037452c11c400d80060682000c039000600042de81a08003000c12b80970fd6358c9ed97090e6a1c94042801b00020f441e682e3106247bc21a81d9004207bc080801f001a042c07084db0179007e781801e80430f341e882e3010a0e649ea94190a72007e0018b9519fa08cc7198fca8003000c00d82570fd61c9439a97091ac60adc04b8001004203ec1e4816500620b6413b8275003e05bc0ee80c3091e0422018c003274206e2010c0010036095c3f580850e4a1cd49ed8d6305c620c48f78d67086a09343d881d9115618ec0188021025500c63d88025015a49b2012c33114fd000600d82570fd6021439287352e124f6c6b182b7012e01b4174849b026202b4082802505c620c48f78d67257e076445581bd000218ea012c00301f646fc1e4401b84ae1fac03c80032296095c3f580852e120adc012801b004201f404080ad1c0e06dc6678ed5033e2f2c4d78152804b000c8a582570fd60214b8493db056e025c012853900620c5401f9631165e05fa01fd3d52f2e493417180f7021500c61c1819f072208cc08f402584ae1fac385970927b6025c0388ddb0722499c0284023800605fa00fc1030d0e03a200ecbdf15950056001824a800b0c9c0234003802a008c00f82eb0006007400280230062014409f912101dd0076002802300620b9c6e491211729000e045801d000600fc37086e9006257c40028023002a23ec23b8a4f24ce047c758804308f6184c205881f02b20624533817917a21d143ca821709c607a4035802509a21e7a00ec03f000a0142001c2eb0586119400e8005004600c401f8041000644842be80508083001401185332d59000e002801d007e047c00a80231d62010402980030092132c80a91b10902039c23e8162807f00c409f8503007d010600f8014803b007400280230062010489088fa803b017400e80150046007e0019666803b0104175805b006200741758015003e03f2020c1710ebe15640028172803b001400e804b018a0b9c6e4803105d604fc020805b806204fc002826f08ca4e7c077404b803a016c0b5401d804600c402580750039022e011814301150236b188a62811700140cb407580b600c417580fc80b70054a0583d6809737a4817803105d6010409f401d98320eb41d88a3104fe071200bc01b04ea0ad2002c0150062007417583cf226605d4011800300920b9c15f800500b62f840e58007007a012c00b405b8062007417583cf004657c402a81430dd21b8415a80210155012e00a8031003a0bac1e7913300462f8408640058046001402a835105860fd4102820f0062007417583cf10ae008a002c2e7000a022c00e802300620bac1e7804b02860d6a025c015003a1b0c011803105d60f3c1a7830d06164e8402584e2800b0054001804905ce022c26597dd057e0bac018801d079e44cc589838903b605ac11382471e7e016c03a87b305e2238c46380912f6a02dc131840b2d1e0014129408b80465f740018049057e0ac4159829d05d60054018801d079e44cc58983890972050c22084430a4e0d6c45f80e90296074c178830b017a076c0b58227048e01d447188df118e22b49d083e1016e102c129800505a2503c5df4089811a452202ec0151d62008a012c11103b6078c129401d804a008c1da83b3006200540018049003a0d44183837306ee0dd418296672ff205ec221805d07c62d0c099855702d62e54b7d401d80460ed4018801d2c620ecc1c480030092022404c92f50115026600a80030092459c26581db0b363812045c03101121144161801508860074011805d07c61a141698ec1037606cc25086c30335022600a84430882008c1d98031011206c40a58a4508c9022600a84430882008c1da8031003a) (ReplayFast.packedGroup 6 0xab415780b1004602cc50891490c164ddc44d886500960f3c78180630e160d5430c805303ae072409b80f680c7015c004835b011200ec06c80519eae06c2025c057063a128c0ba809f00a60d5401d87ff025e063c09e80250e9a16dcb8b403380ae021c18e805d077e008c0598a11229200cc9bb889b112e4a2c03180230166011402840498a720012014c0990096015c00480290a72012471440298132015c00280d0800f0afc251805b0052021c02b83c3028e001c011831d0ec228448a4803326ee226c44b928b00a2018e1aa8c5300a501468a4804d011222f494e40298132016c02b804b028e02b41e280c5098600a2025c00900c214e40054049852a008a023c619174500be0238057005d011e00481e7010a0122017c53900120e4c75440298132002467e8e29001611fc032800900520cfc0e840298012011a005c009000e0cfc1938f38800b00241a080048013015c004809900c60144014852d0a7200bc025800a805300a402882e30012026402b81050f1e03ac0658535257e4ee4077833680a300a4004809900ae10d402886fd0a7202ea028c0930053018c004809900ae00a4296853900960144017800b81aa002a028c0570012026403180290a7203341b983c7025a04648a68074805f0af402b804b023e014400589d3005e032419f860b04ba00f48c4889b01f221dc09181bf02320bb48c3402980c60af4004809900ae017415b802900d2041c297806d0272213c08c80df00e901a6256803d0166477436c806880c7002404c8057017214e402580630016008c06ac33f0165018e004806301721bf429c809900ae10d405dc02301760e6416c810e8173018c004809900ae03540828257020e14bc3c780eb0a6a092402d82e3057e02e443c8f3704764f3c91387fb1e264b2a06ac0630127002404c805701aa024c21b837307320b6c17040d580ae002404c84ad01a302cc01140638012026402b80630a72095c02e84c3019b008c05dc0b3067e014a031c0090132015c031801900ba130c049c0231a6602ca031c00900ae00a2004c05700c600241a98351032e008c1718b2f183a176a004c05700c6024c01180b3069e002415e860108520c7415b82e3073201340299149011235841638959006a023c44c895111b21c5c20a8767037e04644f6409380c6015c3c782e30bae032a031c06306a20d3c00482b700ba0b0405882bd063a015c01180b301260dcc15b80aa812701340299149058e00d44ac866d1126226c45188772ad60a9400785e280c7448400482bd00ae008c7a6809300c6000ca4140638012024c39c80090046015c0498533135e02cc058806301c60382049c05700463d3405980b1057a0c7408281070b9614d408c89af0fd6018cbd88851023e1a640178295236e334c8cf40638352018a004c31d00ae024c214825701760d3c1a88009241e180401182610166014c0448a111132072486b40bb817655ec1a981968177024c17180bb0e66032a05dc0570046024c1718f4d0176032e02b80231e9a3bdc5ca8b2e817720d437d409381260d3c907831d06a2015c00c860104c2225c945889912a204ac01180b3009a452404482730e2e082c3238bfe8127017401180571e9a095c2614063800e271408f4029813202c43c78093023e008c60783410051014e0a282950541012e199811480930c8474b404783da0cb4886404380b6077a015c01500ba018c02280410206008c0658049027e014c04b80bb0086014406683c10776012c04c804728e2232c013892b102200aa065c503002102ee0118389074a02de085809880c70114031811b0185018e00a8041004601d400880630ad601749aa80b7050609947b74045829e010420f810300461adc065801500ba140406a80d901aa15b41d8850709f61404323811701a20114b57854d125225b43ba87c500ae00f2022c59b0b5601140aa886301c1011605d8155008903562b6825723de54bc2cd870b2d5e4d4c3ba40cb80ba141c00a8041004650ac28080d5004600541d880cb0ada03ea08bc56d10461d0c3bb89370f762c0a065c0150ada008c1d8876102ae026400a856d00460ec427d864700821adc411841f0206032c3a182bb2e821ddc49b8b03023a045c4b887bb122a51b42ba86f30b5e145a065c5070a02383c0654157879a01420aac23b284903361c483c1019a02620a9c2e3008105462de800c81d7095c067c53909290106020850301d501060208501019d053e3b0805b0021051681f904f050e3d1a088d7b50a6e0222081c22f002903ee1d980508193060421240ab8192017202bc0fb0156015c02e40bf817e0172077c1f510f203a6062805a81130224b6240e78c8e056205cd47b03ea49941ed40a18a720482048c1590f2101f6088800c80b703bc02d807d0236039c03580910172008c114856f00c60ec47cf80e901320ecc05b8823014103a601e80b90046018c0068257081a04740748f470a725fe2077c05b00fa046c02e8569016202440778075001a140428193871c0a1684015405b80fa046c02d805d0162008c1d685691c0a140c280809100ea00342d093870055016e0a78099028a01f408d80e700d600f404887f108021404281800d01d2040c02d414f877e175a0a6c143013105161c485d680fb01f43d881448297018c00a41458236039c03580b90ade))) (q (ReplayFast.packedGroup 6 0x10d4003831d00460f3400f82e324f21f3413d85290111007606c800b000e0c7403e800521ba04047af400b803a033c0054017800a4c02005c01d00020f141dc800701b2007c00b852b0a6e15540058089014d005e002831d002e36cc2068ec3013621e487b401d80020f1421a800713f2064c0b0801f02a2001c1e2801f0772004498180db003a33f200fc0050022036400d90db003b141c0da401b881a031a00bc005007a43742d5809a801300147b190fb21e64384820840d00610006000800d0b7e0014003831d0002002400f801d001a005c016801b0f9200142a783c7028e0304be887551eba04941c5401f803a00140088001000e007c2a780d9081202c200ec021001304b4000c005003a025c0048007000200b400280b10046051c084808080430d24003401d800e0c741e88009803a03a4000c005000e0c740088001012e0082000c007063a00940009127001100960088aad007a029c28380b480030174000895a80432ab400fc04f21c100760028007063a00b498893a1003e016c16580ad077a1b2400e92310269007e002802d000e34a489380d7264d006e00290ef1ebe11fc87b4017800a3d8c87d847f21e5003e00296c50e3e2554194800e80270e6416c82db0251003e799828f2069002e00290fb003e43f2003c0230132001c1aa800b010e022400783c100b603ac06c400f810e5b1402e82ab001e0f0c04b81490025003e02e82d5056e021c508805b055a0aac0a4803b2d8a0d541a78017079e01440074017800a00ec8a48355031e1ffc097818d004a1d343f585b70b1a062c2578b208017001404c800706aa0d3c00591492d8a0b1c4aa87730099002e04c800b05c60ecc03993d516c608442718074801700140038099057e01b41aa834f00ba002c1e180971c8a261c0168013800a005a005c00701320afc01b806d069e050c00984b7001200040074009800a00b2003c099000e021c004800b077e0f0415b83ef1ac214cc57584768017002404c800700ba0aac0338087056e1ccc30c83512d8a016c00587390e99002e09d8e2503ae0f3a004c0070132021c6b0800900ba0aac026808906b60adc50896c5229200a4758801b00420edca728027256206a2004c087009a02241ad82b714225b141718435086e0efc1e083b300822cb40f580092a5e4c143f2805901064f22004c00500160024799876708b900a60028099000e021c04482b714225b148a4805d055600a48a587eb031612bc84f8b20805301741558099010e01341ad82b714225b1411f81bf00421d841db94e50e2e2594432953b004f001479995351eb5008602d80d88037001490783b5078604b4a72808b135640fc15190ec802f06a40728076801f00140d4808b1ec1001e04c800705c60efc1e0805b0089001e0028007013214cc016835100ba0b040078f631ea23ccc7a78f5f07aa19b415287c9039a104a007c05d057e00bc002805d0c320afc2998039005a0d4439c873300f614b439489a50146003c00983cf096e0de40d480a90485003e002802d057e04b4988811907e2062c04580fc800f001404c835b057e00b4007800726320304263802f00ba0e6405e8132801f001404c835b1ec63d847ae8f331eca3d3c3b387c50cda0bf438b863f12be25944b388a30a8621dc46d8f5b001e0b0402e842907660084208400f8cda010415382a524a20b8c00785e30161001e1ad82bf000e0b0402e80a507320efc1d98d6101120134000800b802e002600290ad261209945ae4007857e0e2402082e30162002400583e5000d002e04b9305003604c405f40078712010417180090016009c1db8006804f04c46b08089009a005e2d387671741002e002802d057e0a640058263260a01fc00d400b800a43ec14c90fd21e2098c3e293090d9e00fc5c984e90d01002602083b5000f42dc078400584ae001c29c800500120432003c00500120482002c0050132008c003800900ae02cc00b83c1012e002c15b873306b601b401c8113096e08fa005c023000a002a00bc0570132002402d800b056e005c8a482c70c1619b4013806d2f320d6c02980472f6a00d406e81410871009e02b82c70072001c0898119004e14d429780010b12069443c4027800e08e4037811900ae4524336860b01660264004835b00a614cc01a951f2f6a162404784ab13da0a547c34017801600e415b805b00ae02cc04c80070012005c08984b724da17ac00092d705c61d3200bc039056e002409d806d229602a4bdf979906b614b4bd5824300260b8c21b83b3004e2502009d6d900b9002e15f8099010e002c0a4800901e5002e02b914914224ddc44b928b1132254404c800700160d5425a804d229209cc059400b80ae02cc02981c9096a2a7a002c023000e002418e800b03fe0afc014805501da0014030828714ea0b4c5dc862f0d2e04ac5eb932d0026005c21a92bf0bca1c02014c00b009202ca005c0092dba002c02a82951c51001e0048033000e0adc014804b076e0f04055404b800e00a402d804b05c60efc022c0450185012e02e802f897a138403a40078012001c3ac802e80670284086402f800e0264017802305260a5408f4007857e00a4043800700ae00cc04b80a50782036401182ab05ae0abc04497b501661e0c2dc874c8067015c15f8029010e0c7400384a3001200cc17182ab05aa) (q (ReplayFast.packedGroup 4 0x4405880130046000412b8017023e002c006868b0f8a102c02f80710006073a00ac013004602c4000814b002a047a00bc0110a0e091200ac3ab0029004e009800101a5004e02d806b002e00042eb93b9002602c4002800d080e026a00bc14d0002041409380010bae016c0088001020a021412b8043000a1b6400540018032015c0004013863a3daa007c31d1d35001600290ce801b0014862400b800a4342003c0051ec1000600280070002016c1e28023028e0424004c2e30055001e004914b00020364008800700121ec40058023086a10dc1dd82e30f7a45243458089001a14dc6b0831d001e33e437e941d1da62b62006c001001203640058023077610dc21a83712f6a0b8c04e400b8002002406c87b10022002c00082e3000e0c741e68023000200340448013015e42f2006c52924f22e5400b400b8002002406c87b1001a00040aa8437086a001c18e8023079a030415f97b503e2489440682df06f500260058009003a025c0088007063a0f3400b8bcd172900760008009012e002c21a8007063a4c0c0ea87a7000a008c1e682e308c62e548788f5d21de01e404840098016000421b8007063a036400e801f0776008c00480f50a6e044472282808013001400580d90022001c18e8009009e0404072401f803a000406c800b086e) (ReplayFast.packedGroup 2 0x2004c005800300b6003c00240038016004c011800100065f9404b80ff181e0024003801b01b1001e0a58649000d002e00980230002002c035805b1e9a001457d809502a653840464005802201ac011811f01ce0012005c001016e000e04b801501b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38934 : (runProg 6 (evenMask 217) (s38934,get4 s38934 0) p38934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h68 h82 h84 h86 h88 h94 h98 h100 h104 h106 h108 h112
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s38934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3252 127),Z6928,(R u1 Z3 1)⟩,⟨(R u15 Z735 15),(R Z4250 u84 84),(R Z7846 u108 108),(R u15 Z735 15)⟩,⟨Z1506,Z5159,Z1506,Z1506⟩,⟨Z2541,(R Z6104 u82 82),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z227 65),Z3451,(R Z7124 u94 94),(R u65 Z227 65)⟩,⟨(R Z967 u84 84),(R Z4734 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,Z5428,Z1871,Z1871⟩,⟨(R u113 Z2743 113),Z6292,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3670,(R Z7296 u94 94),(R u1 Z426 1)⟩,⟨Z1259,Z4873,Z1259,Z1259⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5664 u100 100),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u113 Z2953 113),(R Z6680 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z585,Z3878,Z7631,Z585⟩,⟨Z1389,(R Z5020 u100 100),Z1389,Z1389⟩,⟨(R Z2317 u47 47),Z5830,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3108,(R Z6790 u68 68),Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3269 63),(R Z6989 u94 94),(R u65 Z28 65)⟩,⟨(R u79 Z757 79),Z4422,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5192,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),Z6164,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3510,(R Z7175 u82 82),(R Z273 u22 22)⟩,⟨Z1038,Z4762,Z1038,Z1038⟩,⟨(R Z1923 u97 97),Z5523,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u86 Z2789 86),Z6436,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨Z480,Z3745,Z7341,Z480⟩,⟨Z1290,Z4910,Z1290,Z1290⟩,⟨(R u106 Z2116 106),Z5717,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z2994 106),(R Z6713 u68 68),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z620 15),Z3978,Z7665,(R u15 Z620 15)⟩,⟨Z1406,Z5056,Z1406,Z1406⟩,⟨(R u48 Z2352 48),(R Z5960 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3140 63),(R Z6827 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3322,(R Z7051 u82 82),(R u1 Z92 1)⟩,⟨(R u79 Z792 79),Z4518,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z5245 u84 84),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨Z2658,(R Z6212 u82 82),Z2658,Z2658⟩⟩,⟨⟨(R u86 Z293 86),Z3563,(R Z7224 u82 82),(R u86 Z293 86)⟩,⟨Z1129,Z4813,Z1129,Z1129⟩,⟨Z1959,Z5558,Z1959,Z1959⟩,⟨(R u127 Z2837 127),(R (R Z6514 u94 94) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u106 Z500 106),Z3799,(R Z7391 u108 108),(R u106 Z500 106)⟩,⟨Z1306,(R Z4936 u84 84),Z1306,Z1306⟩,⟨Z2193,(R Z5760 u100 100),Z2193,Z2193⟩,⟨(R u63 Z3023 63),(R Z6740 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z676,Z4066,(R Z7702 u94 94),Z676⟩,⟨Z1433,Z5102,Z1433,Z1433⟩,⟨(R u106 Z2393 106),(R (R Z6009 u68 68) u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3192,(R (R Z6858 u68 68) u108 108),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z160,Z3375,(R Z7102 u108 108),Z160⟩,⟨(R Z889 u22 22),Z4598,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1810,(R (R Z5272 u84 84) u100 100),Z1810,Z1810⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6250 u94 94),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z349,Z3615,(R (R Z7246 u82 82) u94 94),Z349⟩,⟨Z1181,(R Z4849 u100 100),Z1181,Z1181⟩,⟨(R Z2027 u104 104),(R Z5608 u100 100),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u88 Z2892 88),Z6616,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z539 79),Z3845,(R Z7480 u108 108),(R u79 Z539 79)⟩,⟨Z1343,(R Z4992 u100 100),Z1343,Z1343⟩,⟨(R u48 Z2249 48),Z5790,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3071,(R (R Z6761 u68 68) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z706,Z4154,(R Z7787 u108 108),Z706⟩,⟨Z1467,Z5137,Z1467,Z1467⟩,⟨(R u49 Z2515 49),Z6056,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3220,(R Z6890 u94 94),Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3256 127),(R Z6960 u94 94),(R u1 Z7 1)⟩,⟨(R u79 Z744 79),(R Z4331 u100 100),Z7851,(R u79 Z744 79)⟩,⟨Z1513,Z5164,Z1513,Z1513⟩,⟨(R u49 Z2546 49),Z6120,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3460,Z7144,(R u65 Z239 65)⟩,⟨Z974,(R Z4741 u100 100),Z974,Z974⟩,⟨Z1894,Z5463,Z1894,Z1894⟩,⟨Z2753,Z6336,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z441 65),Z3701,Z7305,(R u65 Z441 65)⟩,⟨Z1265,Z4878,Z1265,Z1265⟩,⟨(R u40 Z2053 40),Z5677,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2961,(R Z6688 u108 108),Z2961,Z2961⟩⟩,⟨⟨Z590,Z3882,(R Z7637 u94 94),Z590⟩,⟨Z1394,Z5026,Z1394,Z1394⟩,⟨Z2326,Z5855,Z2326,Z2326⟩,⟨(R Z3118 u108 108),(R (R Z6813 u68 68) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3273 63),Z7024,Z35⟩,⟨(R u48 (R u15 Z762 15) 48),Z4458,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1606,(R Z5224 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2621 113),(R Z6172 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3524,(R (R Z7183 u82 82) u108 108),(R u86 Z281 86)⟩,⟨(R Z1048 u22 22),(R Z4770 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u40 Z1928 40),Z5533,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2793,Z6444,Z2793,Z2793⟩⟩,⟨⟨(R Z484 u42 42),Z3760,(R Z7349 u94 94),(R Z484 u42 42)⟩,⟨Z1294,Z4919,Z1294,Z1294⟩,⟨(R u106 Z2168 106),Z5724,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3001 106),(R (R Z6720 u68 68) u94 94),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z634 15),Z3998,(R Z7678 u108 108),(R u15 Z634 15)⟩,⟨Z1410,(R (R Z5063 u84 84) u100 100),Z1410,Z1410⟩,⟨(R u48 Z2363 48),(R Z5968 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3154 127),(R (R Z6833 u68 68) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z113,Z3326,(R Z7057 u94 94),Z113⟩,⟨(R u49 (R u1 Z827 1) 49),Z4542,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,(R Z5249 u84 84),Z1765,Z1765⟩,⟨Z2666,(R Z6220 u82 82),Z2666,Z2666⟩⟩,⟨⟨(R u15 Z308 15),Z3577,(R Z7230 u82 82),(R u15 Z308 15)⟩,⟨(R Z1150 u24 24),Z4823,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u98 Z1969 98),Z5574,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u127 Z2847 127),(R Z6528 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u106 Z504 106),Z3813,Z7395,(R u106 Z504 106)⟩,⟨Z1310,(R Z4969 u100 100),Z1310,Z1310⟩,⟨(R Z2210 u47 47),(R Z5766 u100 100),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3035 63),(R Z6746 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z688,Z4086,(R Z7720 u94 94),Z688⟩,⟨(R Z1442 u84 84),Z5106,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6016 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3197,(R (R Z6874 u68 68) u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z164,Z3393,Z7109,Z164⟩,⟨Z924,Z4614,Z924,Z924⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z5277 u84 84),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2700,Z6264,Z2700,Z2700⟩⟩,⟨⟨(R Z374 u24 24),Z3619,(R Z7269 u82 82),(R Z374 u24 24)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4857,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u40 Z2033 40),(R Z5615 u100 100),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u88 Z2903 88),Z6628,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z550 79),Z3854,Z7577,(R u79 Z550 79)⟩,⟨Z1357,Z5003,Z1357,Z1357⟩,⟨(R u48 Z2259 48),Z5795,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3086,(R Z6766 u68 68),Z3086,Z3086⟩⟩,⟨⟨Z715,Z4178,Z7793,Z715⟩,⟨Z1490,Z5143,Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z6080,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3227 u94 94),(R Z6901 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3260 127),Z6974,(R u1 Z18 1)⟩,⟨(R u79 Z748 79),Z4366,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1522 u22 22),Z5178,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2569 113),Z6140,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z256,Z3467,(R Z7163 u108 108),Z256⟩,⟨Z984,Z4750,Z984,Z984⟩,⟨Z1901,Z5509,Z1901,Z1901⟩,⟨(R Z2776 u22 22),Z6346,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z455,Z3716,Z7328,Z455⟩,⟨Z1274,Z4891,Z1274,Z1274⟩,⟨Z2102,Z5707,Z2102,Z2102⟩,⟨Z2983,Z6696,Z2983,Z2983⟩⟩,⟨⟨(R Z612 u68 68),Z3886,(R Z7641 u94 94),(R Z612 u68 68)⟩,⟨Z1398,Z5034,Z1398,Z1398⟩,⟨Z2342,Z5868,Z2342,Z2342⟩,⟨(R Z3122 u108 108),(R Z6817 u68 68),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3294 127),Z7031,(R u1 Z40 1)⟩,⟨(R u15 Z766 15),(R Z4474 u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1630 u24 24),(R Z5230 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2632 113),(R Z6186 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3540,(R Z7187 u82 82),(R u86 Z285 86)⟩,⟨(R u86 Z1057 86),(R Z4775 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 Z1938 40),(R Z5543 u100 100),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u86 Z2798 86),Z6472,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u106 Z489 106),Z3765,Z7369,(R u106 Z489 106)⟩,⟨Z1298,(R Z4926 u84 84),Z1298,Z1298⟩,⟨(R u106 Z2172 106),Z5750,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3006,(R Z6728 u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z648 79),Z4018,Z7682,(R u79 Z648 79)⟩,⟨Z1414,(R Z5071 u84 84),Z1414,Z1414⟩,⟨(R u106 Z2379 106),(R Z5982 u68 68),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3165 127),(R (R Z6837 u68 68) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3351,Z7066,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4554 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1783,(R Z5259 u84 84),Z1783,Z1783⟩,⟨Z2670,(R Z6230 u82 82),Z2670,Z2670⟩⟩,⟨⟨(R u79 Z328 79),Z3591,(R Z7236 u82 82),(R u79 Z328 79)⟩,⟨Z1155,(R Z4828 u100 100),Z1155,Z1155⟩,⟨(R u40 Z1980 40),Z5585,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2855,(R Z6584 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z513 15),Z3823,(R Z7423 u94 94),(R u15 Z513 15)⟩,⟨Z1318,Z4978,Z1318,Z1318⟩,⟨Z2229,(R Z5777 u100 100),Z2229,Z2229⟩,⟨(R u127 Z3049 127),(R (R Z6751 u68 68) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z692,(R Z4122 u84 84),(R (R Z7726 u94 94) u108 108),Z692⟩,⟨(R Z1446 u84 84),Z5115,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u48 Z2467 48),(R Z6026 u68 68),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3201,(R Z6878 u68 68),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3413,Z7114,(R u1 Z200 1)⟩,⟨Z940,Z4646,Z940,Z940⟩,⟨(R u40 Z1825 40),(R Z5289 u84 84),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2717 49),(R Z6276 u108 108),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z406,Z3645,(R (R Z7284 u82 82) u108 108),Z406⟩,⟨Z1235,(R Z4862 u100 100),Z1235,Z1235⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5629,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u49 Z2921 49),Z6662,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3863,(R Z7586 u94 94),(R u79 Z557 79)⟩,⟨Z1366,Z5010,Z1366,Z1366⟩,⟨Z2295,Z5806,Z2295,Z2295⟩,⟨Z3093,(R Z6775 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R Z721 u94 94),(R Z4206 u84 84),(R Z7811 u108 108),(R Z721 u94 94)⟩,⟨(R Z1494 u94 94),(R Z5148 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2529 113),Z6088,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3237 63),(R Z6913 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3265 63),Z6980,(R u65 Z22 65)⟩,⟨(R u79 Z752 79),Z4386,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5185,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R u98 Z2575 98) 113),Z6156,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩⟩,⟨⟨Z269,Z3493,Z7169,Z269⟩,⟨(R Z992 u24 24),Z4756,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z1918 u97 97),Z5518,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2781,Z6420,Z2781,Z2781⟩⟩,⟨⟨Z465,Z3735,(R Z7332 u94 94),Z465⟩,⟨Z1286,Z4901,Z1286,Z1286⟩,⟨(R u106 Z2110 106),(R Z5712 u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2989 u42 42),Z6706,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3927,Z7657,(R (R Z616 u68 68) u108 108)⟩,⟨Z1402,Z5049,Z1402,Z1402⟩,⟨Z2347,(R Z5954 u68 68),Z2347,Z2347⟩,⟨(R u63 Z3126 63),(R Z6823 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3317,(R Z7041 u82 82),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u79 Z786 79),Z4502,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1655 u94 94),(R (R Z5237 u84 84) u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2636 113),(R Z6200 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u86 Z289 86),Z3557,(R Z7215 u82 82),(R u86 Z289 86)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4782 u84 84),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u98 Z1955 98),(R Z5549 u100 100),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u63 Z2821 63),Z6490,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z496,Z3773,Z7375,Z496⟩,⟨Z1302,(R Z4931 u84 84),Z1302,Z1302⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z5755 u100 100),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u106 Z3010 106),(R Z6735 u68 68),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z659 79),Z4042,Z7686,(R u79 Z659 79)⟩,⟨Z1426,Z5091,Z1426,Z1426⟩,⟨Z2383,(R Z5998 u68 68),Z2383,Z2383⟩,⟨Z3182,(R Z6852 u68 68),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z149,Z3357,Z7079,Z149⟩,⟨(R Z885 u22 22),(R Z4578 u100 100),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1788,(R Z5267 u84 84),Z1788,Z1788⟩,⟨Z2678,Z6242,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z341 79),Z3602,(R (R Z7242 u82 82) u94 94),(R u79 Z341 79)⟩,⟨(R u88 Z1161 88),(R Z4839 u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2015,Z5599,Z2015,Z2015⟩,⟨(R u40 Z2871 40),Z6600,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u15 Z524 15),Z3830,(R Z7440 u94 94),(R u15 Z524 15)⟩,⟨(R (R Z1336 u82 82) u94 94),Z4988,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2240 u108 108),(R Z5782 u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z6756 u68 68) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z696,Z4142,(R Z7730 u94 94),Z696⟩,⟨Z1455,(R Z5128 u100 100),Z1455,Z1455⟩,⟨(R u49 Z2509 49),(R Z6034 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3211,(R Z6883 u68 68),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3420,(R Z7119 u94 94),(R u1 Z213 1)⟩,⟨Z963,Z4698,Z963,Z963⟩,⟨(R u40 Z1835 40),(R Z5304 u84 84),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2732 113),Z6284,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3663,(R Z7289 u82 82),(R u1 Z415 1)⟩,⟨Z1247,(R Z4867 u100 100),Z1247,Z1247⟩,⟨(R u40 Z2042 40),Z5660,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u113 Z2943 113),Z6672,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z575,Z3873,(R Z7623 u108 108),Z575⟩,⟨Z1375,(R Z5015 u100 100),Z1375,Z1375⟩,⟨Z2303,Z5815,Z2303,Z2303⟩,⟨Z3097,(R Z6781 u68 68),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z727 15),(R Z4230 u84 84),(R Z7833 u108 108),(R u15 Z727 15)⟩,⟨Z1499,(R Z5154 u100 100),Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z6096,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3248 127),Z6920,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3253 127),Z6929,(R u1 Z4 1)⟩,⟨(R (R u15 Z741 15) u47 47),Z4322,(R Z7847 u108 108),(R (R u15 Z741 15) u47 47)⟩,⟨Z1507,Z5160,Z1507,Z1507⟩,⟨(R u49 Z2542 49),Z6106,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3452,(R Z7125 u94 94),(R u65 Z232 65)⟩,⟨Z969,Z4737,Z969,Z969⟩,⟨Z1873,Z5430,Z1873,Z1873⟩,⟨(R u113 Z2744 113),Z6316,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3690,Z7299,(R u65 Z434 65)⟩,⟨Z1260,Z4874,Z1260,Z1260⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5666 u100 100),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u113 Z2955 113),(R Z6682 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z586,Z3879,Z7632,Z586⟩,⟨Z1390,Z5021,Z1390,Z1390⟩,⟨(R Z2318 u47 47),Z5831,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3110,(R Z6791 u68 68),Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 (R u48 Z3270 48) 63),(R Z6990 u94 94),(R u65 Z29 65)⟩,⟨(R u15 Z759 15),Z4426,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5211 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6166,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z275,Z3517,(R Z7176 u82 82),Z275⟩,⟨(R Z1044 u22 22),Z4763,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1924,Z5529,Z1924,Z1924⟩,⟨Z2790,Z6438,Z2790,Z2790⟩⟩,⟨⟨(R Z481 u42 42),Z3756,Z7342,(R Z481 u42 42)⟩,⟨Z1291,(R Z4911 u100 100),Z1291,Z1291⟩,⟨(R u106 Z2119 106),Z5720,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2995,(R (R Z6714 u68 68) u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z621 15),(R Z3982 u84 84),Z7666,(R u15 Z621 15)⟩,⟨Z1407,(R Z5059 u84 84),Z1407,Z1407⟩,⟨Z2356,(R (R Z5962 u68 68) u82 82),Z2356,Z2356⟩,⟨(R u127 Z3151 127),(R Z6828 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3323,(R Z7052 u82 82),(R u1 Z100 1)⟩,⟨(R Z810 u112 112),Z4522,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z5246 u84 84),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨Z2662,(R (R Z6214 u82 82) u108 108),Z2662,Z2662⟩⟩,⟨⟨Z295,Z3566,(R Z7226 u82 82),Z295⟩,⟨Z1141,Z4815,Z1141,Z1141⟩,⟨Z1960,Z5561,Z1960,Z1960⟩,⟨(R u127 Z2840 127),(R (R Z6516 u94 94) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u106 Z501 106),Z3800,Z7392,(R u106 Z501 106)⟩,⟨Z1307,Z4966,Z1307,Z1307⟩,⟨Z2197,(R Z5762 u100 100),Z2197,Z2197⟩,⟨(R u63 Z3024 63),(R (R Z6743 u68 68) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z678,Z4070,(R (R Z7707 u94 94) u108 108),Z678⟩,⟨Z1436,Z5103,Z1436,Z1436⟩,⟨Z2394,(R (R Z6010 u68 68) u108 108),Z2394,Z2394⟩,⟨Z3194,(R Z6860 u68 68),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z161,Z3376,Z7104,Z161⟩,⟨Z917,Z4602,Z917,Z917⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z5274 u84 84) u100 100),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6252 u94 94),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z353,Z3616,(R (R Z7247 u82 82) u94 94),Z353⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4850,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2028 u104 104),(R Z5609 u100 100),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2896,Z6618,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z543 79),Z3847,(R Z7567 u94 94),(R u79 Z543 79)⟩,⟨Z1344,Z5000,Z1344,Z1344⟩,⟨Z2250,Z5791,Z2250,Z2250⟩,⟨Z3080,(R (R Z6762 u68 68) u82 82),Z3080,Z3080⟩⟩,⟨⟨Z708,Z4158,(R Z7788 u108 108),Z708⟩,⟨Z1469,(R Z5138 u100 100),Z1469,Z1469⟩,⟨(R u49 Z2516 49),Z6068,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3224,Z6897,Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3257 127),Z6970,(R u1 Z8 1)⟩,⟨(R u79 Z745 79),Z4334,Z7852,(R u79 Z745 79)⟩,⟨Z1516,Z5167,Z1516,Z1516⟩,⟨(R u49 Z2548 49),Z6124,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z244,Z3462,Z7149,Z244⟩,⟨Z978,Z4742,Z978,Z978⟩,⟨Z1896,(R Z5464 u100 100),Z1896,Z1896⟩,⟨Z2767,Z6338,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z446 65),Z3703,Z7306,(R u65 Z446 65)⟩,⟨Z1267,Z4880,Z1267,Z1267⟩,⟨Z2083,Z5678,Z2083,Z2083⟩,⟨Z2965,Z6690,Z2965,Z2965⟩⟩,⟨⟨Z591,Z3883,(R (R Z7638 u94 94) u108 108),Z591⟩,⟨Z1395,Z5027,Z1395,Z1395⟩,⟨Z2329,Z5860,Z2329,Z2329⟩,⟨Z3119,(R Z6814 u68 68),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 (R u48 Z3274 48) 63),(R Z7027 u108 108),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),Z4462,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1627 u24 24),(R (R Z5225 u84 84) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2622 113),(R Z6174 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z282,Z3525,(R Z7184 u82 82),Z282⟩,⟨(R u86 Z1051 86),(R Z4771 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1932,Z5539,Z1932,Z1932⟩,⟨(R u86 Z2794 86),Z6446,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R Z485 u42 42),Z3762,(R Z7350 u94 94),(R Z485 u42 42)⟩,⟨Z1295,Z4920,Z1295,Z1295⟩,⟨(R u106 Z2169 106),Z5729,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3003 106),(R Z6722 u68 68),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z645 79),Z4002,(R Z7679 u108 108),(R u79 Z645 79)⟩,⟨Z1411,(R Z5064 u84 84),Z1411,Z1411⟩,⟨(R u48 Z2364 48),(R Z5970 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3162 127),(R (R (R Z6834 u68 68) u94 94) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3327,Z7060,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4546,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1770,(R Z5255 u84 84),Z1770,Z1770⟩,⟨Z2667,(R Z6222 u82 82),Z2667,Z2667⟩⟩,⟨⟨(R u15 Z314 15),Z3578,(R (R Z7233 u82 82) u108 108),(R u15 Z314 15)⟩,⟨(R Z1151 u24 24),Z4824,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z1974 u104 104),Z5576,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6532 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u106 Z505 106),Z3814,Z7396,(R u106 Z505 106)⟩,⟨Z1311,Z4970,Z1311,Z1311⟩,⟨(R Z2211 u47 47),(R Z5767 u100 100),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 Z3036 63),(R Z6747 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z689,Z4098,(R (R Z7723 u94 94) u108 108),Z689⟩,⟨Z1443,Z5110,Z1443,Z1443⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6018 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3198,(R (R Z6875 u68 68) u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z165,Z3395,Z7110,Z165⟩,⟨Z934,Z4618,Z934,Z934⟩,⟨(R Z1817 u97 97),(R Z5282 u84 84),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2706 49),Z6270,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3620,(R Z7271 u82 82),(R u88 Z382 88)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4858,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5616 u100 100),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R Z2906 u104 104),(R Z6654 u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z551 79),Z3858,(R (R Z7583 u94 94) u108 108),(R u79 Z551 79)⟩,⟨Z1362,Z5004,Z1362,Z1362⟩,⟨(R u48 Z2260 48),Z5802,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3087,(R Z6767 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R Z718 u94 94),Z4182,Z7805,(R Z718 u94 94)⟩,⟨Z1491,Z5145,Z1491,Z1491⟩,⟨(R u113 Z2525 113),(R Z6082 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3228 u94 94),(R Z6905 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3261 127),(R Z6977 u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z749 79),Z4370,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1525 u22 22),Z5181,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 (R u98 Z2570 98) 113),Z6148,(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩⟩,⟨⟨Z258,Z3488,(R Z7164 u108 108),Z258⟩,⟨Z985,(R Z4751 u84 84),Z985,Z985⟩,⟨Z1906,Z5510,Z1906,Z1906⟩,⟨(R Z2777 u22 22),Z6348,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z459,Z3719,Z7329,Z459⟩,⟨Z1282,Z4892,Z1282,Z1282⟩,⟨(R Z2105 u42 42),(R Z5708 u100 100),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2986 u42 42),Z6700,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3895,(R Z7642 u94 94),(R (R Z613 u68 68) u108 108)⟩,⟨Z1399,Z5035,Z1399,Z1399⟩,⟨Z2343,Z5890,Z2343,Z2343⟩,⟨(R Z3123 u108 108),(R (R Z6818 u68 68) u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3295 127),Z7035,(R u1 Z41 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4478,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1631 u24 24),(R Z5232 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2633 113),(R Z6188 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z286,Z3542,(R Z7190 u82 82),Z286⟩,⟨(R u86 Z1058 86),(R Z4776 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u40 Z1939 40),(R Z5545 u100 100),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u86 Z2799 86),(R Z6474 u108 108),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z491,Z3767,Z7371,Z491⟩,⟨Z1299,(R (R Z4927 u84 84) u100 100),Z1299,Z1299⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5751,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u106 Z3007 106),(R (R Z6731 u68 68) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z656 79),Z4026,Z7683,(R u79 Z656 79)⟩,⟨Z1421,(R Z5072 u84 84),Z1421,Z1421⟩,⟨(R u106 Z2380 106),(R Z5984 u68 68),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3166 127),(R (R Z6838 u68 68) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3352,Z7067,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4558 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1785,(R Z5260 u84 84),Z1785,Z1785⟩,⟨Z2671,(R Z6232 u82 82),Z2671,Z2671⟩⟩,⟨⟨(R u79 Z331 79),Z3593,(R Z7237 u82 82),(R u79 Z331 79)⟩,⟨(R u88 Z1156 88),Z4835,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z1984 40),Z5587,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2859,Z6588,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z517 15),Z3827,Z7426,(R u15 Z517 15)⟩,⟨Z1324,Z4980,Z1324,Z1324⟩,⟨(R Z2236 u108 108),(R Z5778 u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z6752 u68 68) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z693,Z4130,(R Z7727 u94 94),Z693⟩,⟨Z1447,Z5116,Z1447,Z1447⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z6028 u68 68),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨Z3203,(R Z6880 u68 68),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3415,Z7115,(R u1 Z201 1)⟩,⟨Z941,Z4682,Z941,Z941⟩,⟨Z1826,(R Z5298 u84 84),Z1826,Z1826⟩,⟨(R u49 Z2719 49),Z6278,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3647,(R (R Z7285 u82 82) u108 108),(R u1 Z408 1)⟩,⟨Z1236,(R Z4863 u100 100),Z1236,Z1236⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5653 u100 100),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u49 Z2929 49),Z6664,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z562,Z3864,(R Z7587 u94 94),Z562⟩,⟨Z1369,Z5011,Z1369,Z1369⟩,⟨Z2300,Z5808,Z2300,Z2300⟩,⟨Z3094,(R Z6776 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R Z722 u94 94),(R Z4210 u84 84),Z7812,(R Z722 u94 94)⟩,⟨(R Z1495 u94 94),(R Z5149 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2530 113),Z6090,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3238 63),(R Z6914 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3266 63),(R Z6983 u94 94),(R u65 Z24 65)⟩,⟨(R u79 Z753 79),Z4410,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5186,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2594,Z6158,Z2594,Z2594⟩⟩,⟨⟨(R Z270 u22 22),Z3495,Z7171,(R Z270 u22 22)⟩,⟨(R Z995 u24 24),Z4757,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z1919 u97 97),Z5520,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2782,Z6428,Z2782,Z2782⟩⟩,⟨⟨Z470,Z3738,(R Z7338 u108 108),Z470⟩,⟨Z1287,Z4902,Z1287,Z1287⟩,⟨(R u106 Z2112 106),(R Z5714 u100 100),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2990 u42 42),Z6708,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z3931,(R Z7662 u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1403,Z5050,Z1403,Z1403⟩,⟨Z2348,(R Z5956 u68 68),Z2348,Z2348⟩,⟨(R u63 Z3127 63),(R (R Z6824 u68 68) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3318,(R (R Z7042 u82 82) u94 94),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u79 Z787 79),Z4506,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5238 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,(R Z6202 u82 82),Z2645,Z2645⟩⟩,⟨⟨(R u86 Z290 86),Z3559,(R (R Z7216 u82 82) u94 94),(R u86 Z290 86)⟩,⟨(R u86 Z1112 86),(R Z4783 u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u98 Z1956 98),(R Z5550 u100 100),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u63 Z2824 63),Z6492,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z497,Z3774,Z7376,Z497⟩,⟨Z1303,(R Z4932 u84 84),Z1303,Z1303⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5756 u100 100),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u106 Z3011 106),(R Z6736 u68 68),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z660 79),Z4046,Z7687,(R u79 Z660 79)⟩,⟨Z1427,(R Z5092 u100 100),Z1427,Z1427⟩,⟨Z2384,(R Z6000 u68 68),Z2384,Z2384⟩,⟨Z3185,(R Z6854 u68 68),Z3185,Z3185⟩⟩⟩,⟨⟨⟨Z153,Z3359,Z7081,Z153⟩,⟨(R Z886 u22 22),(R Z4579 u100 100),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1789,(R (R Z5268 u84 84) u100 100),Z1789,Z1789⟩,⟨Z2684,Z6244,Z2684,Z2684⟩⟩,⟨⟨(R u79 Z343 79),Z3604,(R (R (R Z7243 u82 82) u94 94) u108 108),(R u79 Z343 79)⟩,⟨(R u88 Z1162 88),Z4840,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2016,Z5605,Z2016,Z2016⟩,⟨(R Z2881 u24 24),Z6608,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z529 15),Z3831,(R Z7441 u94 94),(R u15 Z529 15)⟩,⟨(R (R Z1339 u82 82) u94 94),Z4989,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2241,(R Z5786 u100 100),Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R (R Z6758 u68 68) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z697,Z4146,(R Z7731 u94 94),Z697⟩,⟨Z1456,Z5129,Z1456,Z1456⟩,⟨(R u49 Z2510 49),(R Z6036 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3214,(R Z6884 u82 82),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3432,(R Z7120 u94 94),(R u65 Z221 65)⟩,⟨(R Z964 u84 84),Z4706,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1836 40),(R Z5306 u84 84),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2733 113),Z6286,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3665,(R Z7290 u82 82),(R u1 Z420 1)⟩,⟨Z1248,Z4868,Z1248,Z1248⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5661,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u113 Z2946 113),(R Z6674 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z579,Z3874,(R Z7625 u108 108),Z579⟩,⟨Z1376,(R Z5016 u100 100),Z1376,Z1376⟩,⟨Z2304,Z5816,Z2304,Z2304⟩,⟨Z3099,(R (R Z6782 u68 68) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z728 15),(R Z4234 u84 84),(R Z7843 u108 108),(R u15 Z728 15)⟩,⟨Z1501,(R Z5155 u100 100),Z1501,Z1501⟩,⟨(R u113 Z2536 113),Z6098,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3249 127),(R Z6921 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3254 127),Z6931,(R u1 Z5 1)⟩,⟨(R u79 Z742 79),Z4326,(R Z7848 u108 108),(R u79 Z742 79)⟩,⟨Z1510,Z5162,Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6108,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3456,(R Z7126 u94 94),(R u65 Z233 65)⟩,⟨Z972,Z4738,Z972,Z972⟩,⟨Z1879,(R Z5444 u100 100),Z1879,Z1879⟩,⟨(R u113 Z2745 113),(R Z6330 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3691,Z7303,(R u65 Z437 65)⟩,⟨Z1262,Z4875,Z1262,Z1262⟩,⟨(R u40 Z2049 40),(R Z5669 u100 100),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2956 113),(R Z6684 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z588,Z3880,(R Z7634 u94 94),Z588⟩,⟨Z1392,Z5023,Z1392,Z1392⟩,⟨(R Z2319 u47 47),Z5835,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3112,(R (R Z6807 u68 68) u94 94),Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3271 63),Z7006,(R u65 Z31 65)⟩,⟨(R u15 Z760 15),Z4434,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5212 u84 84) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2608 49),Z6168,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3521,(R (R Z7177 u82 82) u94 94),(R u86 Z276 86)⟩,⟨(R Z1045 u22 22),Z4765,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u40 Z1926 40),Z5531,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2791,Z6440,Z2791,Z2791⟩⟩,⟨⟨(R Z482 u42 42),Z3758,(R Z7345 u94 94),(R Z482 u42 42)⟩,⟨Z1292,Z4915,Z1292,Z1292⟩,⟨(R Z2135 u97 97),Z5722,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u106 Z2997 106),(R Z6715 u68 68),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z622 15),Z3990,(R Z7673 u108 108),(R u15 Z622 15)⟩,⟨Z1408,(R Z5061 u84 84),Z1408,Z1408⟩,⟨Z2358,(R (R Z5964 u68 68) u82 82),Z2358,Z2358⟩,⟨(R u127 Z3152 127),(R (R Z6830 u68 68) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3324,Z7055,(R u1 Z101 1)⟩,⟨Z811,Z4530,Z811,Z811⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z5247 u84 84),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2664,(R (R Z6216 u82 82) u108 108),Z2664,Z2664⟩⟩,⟨⟨Z300,Z3572,(R (R Z7227 u82 82) u94 94),Z300⟩,⟨Z1142,(R Z4816 u100 100),Z1142,Z1142⟩,⟨(R u98 Z1967 98),Z5563,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u127 Z2841 127),(R Z6520 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z502,Z3810,Z7393,Z502⟩,⟨Z1308,Z4967,Z1308,Z1308⟩,⟨Z2198,(R Z5763 u100 100),Z2198,Z2198⟩,⟨(R u63 Z3025 63),(R Z6744 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z682,Z4074,(R Z7708 u94 94),Z682⟩,⟨Z1439,Z5104,Z1439,Z1439⟩,⟨(R Z2398 u112 112),(R (R Z6012 u68 68) u108 108),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3195,(R Z6862 u68 68),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z162,Z3378,Z7106,Z162⟩,⟨Z922,Z4610,Z922,Z922⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z5275 u84 84) u100 100),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6260,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u40 Z357 40),Z3617,(R Z7262 u82 82),(R u40 Z357 40)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4851,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2029,(R Z5611 u100 100),Z2029,Z2029⟩,⟨(R u88 Z2898 88),Z6620,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z544 79),Z3848,(R Z7573 u108 108),(R u79 Z544 79)⟩,⟨Z1355,Z5001,Z1355,Z1355⟩,⟨Z2251,Z5793,Z2251,Z2251⟩,⟨Z3082,(R (R Z6763 u68 68) u82 82),Z3082,Z3082⟩⟩,⟨⟨Z710,Z4166,(R Z7790 u108 108),Z710⟩,⟨Z1470,Z5139,Z1470,Z1470⟩,⟨(R u49 Z2517 49),Z6072,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R Z3225 u94 94),Z6898,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3258 127),(R Z6971 u94 94),(R u1 Z9 1)⟩,⟨(R u79 Z746 79),Z4350,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1519,Z5169,Z1519,Z1519⟩,⟨(R u49 Z2550 49),(R Z6128 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z247,Z3463,Z7151,Z247⟩,⟨Z979,Z4748,Z979,Z979⟩,⟨Z1899,(R Z5470 u100 100),Z1899,Z1899⟩,⟨Z2774,Z6340,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z449 65),Z3704,(R Z7321 u94 94),(R u65 Z449 65)⟩,⟨Z1268,Z4881,Z1268,Z1268⟩,⟨Z2095,Z5679,Z2095,Z2095⟩,⟨Z2969,Z6692,Z2969,Z2969⟩⟩,⟨⟨Z594,Z3884,(R Z7639 u94 94),Z594⟩,⟨Z1396,Z5028,Z1396,Z1396⟩,⟨Z2330,Z5862,Z2330,Z2330⟩,⟨(R Z3120 u108 108),(R Z6815 u68 68),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3291 127),(R Z7028 u108 108),(R u1 Z37 1)⟩,⟨(R u15 Z764 15),Z4466,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1628 u24 24),(R Z5226 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2623 113),(R Z6176 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3536,(R Z7185 u82 82),(R u86 Z283 86)⟩,⟨(R u86 Z1052 86),(R Z4773 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1933,Z5541,Z1933,Z1933⟩,⟨(R u86 Z2795 86),Z6448,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨Z486,Z3763,(R Z7351 u94 94),Z486⟩,⟨Z1296,(R Z4923 u84 84),Z1296,Z1296⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5731,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3004,(R (R Z6726 u68 68) u108 108),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z646 79),Z4006,(R Z7680 u108 108),(R u79 Z646 79)⟩,⟨Z1412,(R Z5068 u84 84),Z1412,Z1412⟩,⟨Z2368,(R Z5978 u68 68),Z2368,Z2368⟩,⟨(R u127 Z3163 127),(R (R Z6835 u68 68) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3328,Z7064,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4550,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1773,(R Z5257 u84 84),Z1773,Z1773⟩,⟨Z2668,(R Z6226 u82 82),Z2668,Z2668⟩⟩,⟨⟨(R u15 Z317 15),Z3579,(R Z7234 u82 82),(R u15 Z317 15)⟩,⟨(R Z1153 u24 24),Z4825,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1977,Z5578,Z1977,Z1977⟩,⟨(R u127 Z2850 127),Z6572,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z506,Z3816,(R Z7412 u94 94),Z506⟩,⟨Z1314,Z4974,Z1314,Z1314⟩,⟨(R Z2212 u47 47),(R Z5774 u100 100),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3037 63),(R (R Z6748 u68 68) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z690,Z4110,(R (R Z7724 u94 94) u108 108),Z690⟩,⟨(R Z1444 u84 84),Z5112,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6020 u68 68),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3199,(R (R Z6876 u68 68) u108 108),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z167,Z3397,Z7112,Z167⟩,⟨Z935,Z4619,Z935,Z935⟩,⟨(R u40 Z1823 40),(R Z5283 u84 84),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2707 49),Z6272,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u88 Z393 88),Z3642,(R Z7280 u82 82),(R u88 Z393 88)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4859 u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u40 Z2036 40),Z5622,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2912,(R Z6656 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z555 79),Z3860,(R Z7584 u94 94),(R u79 Z555 79)⟩,⟨Z1363,Z5006,Z1363,Z1363⟩,⟨(R u48 Z2261 48),Z5804,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3089,(R (R Z6768 u68 68) u94 94),Z3089,Z3089⟩⟩,⟨⟨Z719,Z4186,(R Z7809 u108 108),Z719⟩,⟨Z1492,Z5146,Z1492,Z1492⟩,⟨(R u113 Z2526 113),(R Z6084 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3229 u94 94),(R (R Z6906 u82 82) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3262 127),Z6978,(R u65 Z20 65)⟩,⟨(R u79 Z750 79),Z4374,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1526 u22 22),Z5182,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2572 113),(R Z6150 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z262,Z3489,(R Z7165 u108 108),Z262⟩,⟨Z986,Z4754,Z986,Z986⟩,⟨Z1911,(R Z5511 u100 100),Z1911,Z1911⟩,⟨(R Z2778 u22 22),Z6404,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z460,Z3722,Z7330,Z460⟩,⟨Z1283,Z4895,Z1283,Z1283⟩,⟨(R Z2107 u42 42),(R Z5709 u100 100),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2987,Z6702,Z2987,Z2987⟩⟩,⟨⟨(R Z614 u108 108),Z3903,Z7654,(R Z614 u108 108)⟩,⟨Z1400,Z5045,Z1400,Z1400⟩,⟨Z2344,(R Z5934 u108 108),Z2344,Z2344⟩,⟨Z3124,(R Z6820 u68 68),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3297 127),(R Z7037 u82 82),(R u1 Z43 1)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4482,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u88 Z1649 88),(R Z5234 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2634 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3543,(R (R Z7191 u82 82) u94 94),(R u86 Z287 86)⟩,⟨Z1075,(R Z4778 u84 84),Z1075,Z1075⟩,⟨(R u40 Z1940 40),(R Z5546 u100 100),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2800,(R Z6476 u108 108),Z2800,Z2800⟩⟩,⟨⟨(R u106 Z492 106),Z3769,Z7373,(R u106 Z492 106)⟩,⟨Z1300,(R Z4928 u84 84),Z1300,Z1300⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5752,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u106 Z3008 106),(R Z6732 u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z657 79),Z4030,Z7684,(R u79 Z657 79)⟩,⟨Z1423,Z5088,Z1423,Z1423⟩,⟨(R u106 Z2381 106),(R (R Z5986 u68 68) u94 94),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3175,(R Z6848 u68 68),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3353,Z7070,(R Z139 u68 68)⟩,⟨Z878,(R Z4570 u100 100),Z878,Z878⟩,⟨Z1786,(R Z5265 u84 84),Z1786,Z1786⟩,⟨Z2672,Z6234,Z2672,Z2672⟩⟩,⟨⟨(R u79 Z335 79),Z3595,(R (R Z7239 u82 82) u94 94),(R u79 Z335 79)⟩,⟨(R u88 Z1158 88),Z4836,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1989,Z5589,Z1989,Z1989⟩,⟨Z2860,Z6592,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z518 15),Z3828,(R Z7429 u108 108),(R u15 Z518 15)⟩,⟨Z1330,(R Z4981 u100 100),Z1330,Z1330⟩,⟨(R Z2237 u108 108),(R Z5780 u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3051 127),(R (R (R Z6753 u68 68) u82 82) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z694,Z4134,(R Z7728 u94 94),Z694⟩,⟨Z1452,Z5118,Z1452,Z1452⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6030,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3208,(R Z6881 u68 68),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3417,Z7116,(R u1 Z206 1)⟩,⟨Z960,Z4686,Z960,Z960⟩,⟨Z1827,(R Z5300 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2727 113),Z6280,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3651,(R (R Z7286 u82 82) u108 108),(R u1 Z411 1)⟩,⟨Z1241,(R Z4865 u100 100),Z1241,Z1241⟩,⟨(R u40 Z2040 40),Z5654,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2932 49),Z6666,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z565,Z3866,Z7604,Z565⟩,⟨Z1370,(R Z5012 u100 100),Z1370,Z1370⟩,⟨Z2301,Z5810,Z2301,Z2301⟩,⟨Z3095,(R Z6777 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4214 u84 84) u100 100),Z7814,(R Z723 u94 94)⟩,⟨(R Z1496 u94 94),(R Z5151 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2531 113),Z6092,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),Z6917,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 (R u48 Z3267 48) 63),(R (R Z6987 u94 94) u108 108),(R u65 Z25 65)⟩,⟨(R u79 Z754 79),Z4418,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5190,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2595 49),Z6160,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3496,Z7172,(R Z271 u22 22)⟩,⟨Z1023,(R Z4758 u100 100),Z1023,Z1023⟩,⟨(R Z1920 u97 97),Z5521,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u86 Z2783 86),(R Z6430 u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z471,Z3739,Z7339,Z471⟩,⟨Z1288,Z4907,Z1288,Z1288⟩,⟨(R u106 Z2113 106),(R Z5715 u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2991 u42 42),Z6710,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z618,Z3939,Z7663,Z618⟩,⟨Z1404,Z5054,Z1404,Z1404⟩,⟨(R u48 Z2350 48),(R Z5957 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3128 63),(R Z6825 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨Z88,Z3320,(R (R Z7048 u82 82) u108 108),Z88⟩,⟨(R u79 Z789 79),Z4510,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5239 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2647,(R Z6204 u82 82),Z2647,Z2647⟩⟩,⟨⟨Z291,Z3560,(R (R Z7222 u82 82) u108 108),Z291⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4803 u100 100),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u98 Z1957 98),Z5554,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u63 Z2826 63),(R Z6500 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u106 Z498 106),Z3793,(R Z7388 u108 108),(R u106 Z498 106)⟩,⟨Z1304,(R Z4934 u84 84),Z1304,Z1304⟩,⟨Z2189,(R Z5758 u100 100),Z2189,Z2189⟩,⟨Z3013,(R (R Z6737 u68 68) u94 94),Z3013,Z3013⟩⟩,⟨⟨Z669,Z4050,(R (R Z7700 u94 94) u108 108),Z669⟩,⟨Z1430,Z5093,Z1430,Z1430⟩,⟨(R u106 Z2391 106),(R Z6006 u68 68),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3188,(R Z6855 u68 68),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z158,Z3372,Z7095,Z158⟩,⟨(R Z887 u22 22),(R Z4586 u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1808,(R (R Z5269 u84 84) u100 100),Z1808,Z1808⟩,⟨(R Z2694 u100 100),Z6246,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u79 Z344 79),Z3613,(R (R Z7244 u82 82) u94 94),(R u79 Z344 79)⟩,⟨Z1167,Z4846,Z1167,Z1167⟩,⟨(R Z2024 u104 104),Z5606,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2886,(R Z6610 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z530 15),Z3832,(R Z7442 u94 94),(R u15 Z530 15)⟩,⟨(R (R Z1340 u82 82) u94 94),Z4990,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u48 Z2247 48),(R Z5787 u100 100),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3062 127),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z702,Z4147,(R Z7732 u94 94),Z702⟩,⟨Z1464,Z5135,Z1464,Z1464⟩,⟨(R u49 Z2511 49),Z6038,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3215,Z6885,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3434,(R Z7122 u94 94),(R u65 Z225 65)⟩,⟨(R Z965 u84 84),Z4722,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1837 40),(R Z5310 u84 84),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2738 113),Z6288,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3666,(R Z7291 u82 82),(R u1 Z421 1)⟩,⟨Z1256,Z4870,Z1256,Z1256⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5662,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u113 Z2947 113),(R Z6676 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z580,Z3875,(R Z7626 u108 108),Z580⟩,⟨Z1381,(R Z5018 u100 100),Z1381,Z1381⟩,⟨Z2313,Z5825,Z2313,Z2313⟩,⟨Z3101,(R Z6784 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z731 15),(R Z4242 u84 84),(R Z7844 u108 108),(R u15 Z731 15)⟩,⟨Z1503,(R Z5156 u100 100),Z1503,Z1503⟩,⟨(R u113 Z2538 113),Z6100,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3250 127),Z6924,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3255 127),(R Z6935 u94 94),(R u1 Z6 1)⟩,⟨(R u79 Z743 79),(R Z4330 u100 100),Z7850,(R u79 Z743 79)⟩,⟨Z1512,Z5163,Z1512,Z1512⟩,⟨(R u49 Z2545 49),Z6112,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3458,(R Z7127 u94 94),(R u65 Z237 65)⟩,⟨Z973,Z4740,Z973,Z973⟩,⟨Z1892,(R Z5454 u100 100),Z1892,Z1892⟩,⟨Z2750,(R Z6332 u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z440 65),Z3697,Z7304,(R u65 Z440 65)⟩,⟨Z1264,Z4877,Z1264,Z1264⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5671 u100 100),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u113 Z2958 113),(R Z6686 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z589,Z3881,(R Z7635 u94 94),Z589⟩,⟨Z1393,Z5024,Z1393,Z1393⟩,⟨(R Z2321 u47 47),Z5836,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3115,(R Z6810 u68 68),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u63 (R u48 Z3272 48) 63),(R Z7011 u108 108),(R (R u65 Z34 65) u97 97)⟩,⟨(R u15 Z761 15),Z4450,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5222 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R Z6170 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z277,Z3522,(R Z7180 u82 82),Z277⟩,⟨(R Z1046 u22 22),Z4767,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u40 Z1927 40),(R Z5532 u100 100),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u86 Z2792 86),Z6442,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R Z483 u42 42),Z3759,(R (R Z7348 u94 94) u108 108),(R Z483 u42 42)⟩,⟨Z1293,Z4916,Z1293,Z1293⟩,⟨(R u106 (R u98 Z2167 98) 106),Z5723,(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨Z2998,(R Z6719 u68 68),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z630 15),Z3994,Z7676,(R u15 Z630 15)⟩,⟨Z1409,(R Z5062 u84 84),Z1409,Z1409⟩,⟨(R u48 Z2362 48),(R Z5966 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3153 127),(R (R Z6831 u68 68) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3325,Z7056,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4534,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R Z5248 u84 84) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,⟨Z2665,(R Z6218 u82 82),Z2665,Z2665⟩⟩,⟨⟨(R u15 Z305 15),Z3575,(R Z7229 u82 82),(R u15 Z305 15)⟩,⟨Z1145,Z4818,Z1145,Z1145⟩,⟨(R u98 Z1968 98),Z5565,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u127 Z2846 127),(R Z6524 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u106 Z503 106),Z3811,Z7394,(R u106 Z503 106)⟩,⟨Z1309,Z4968,Z1309,Z1309⟩,⟨Z2204,(R Z5765 u100 100),Z2204,Z2204⟩,⟨(R u63 Z3031 63),(R Z6745 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z685,Z4078,(R Z7709 u94 94),Z685⟩,⟨(R Z1441 u84 84),(R Z5105 u100 100),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6014 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3196,(R Z6873 u68 68),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z163,Z3380,(R Z7107 u94 94),Z163⟩,⟨Z923,Z4611,Z923,Z923⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z5276 u84 84) u100 100),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6262,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u40 Z366 40),Z3618,(R Z7264 u82 82),(R u40 Z366 40)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4856,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5614 u100 100),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u88 Z2900 88),Z6624,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z545 79),Z3849,Z7575,(R u79 Z545 79)⟩,⟨Z1356,(R Z5002 u100 100),Z1356,Z1356⟩,⟨Z2252,Z5794,Z2252,Z2252⟩,⟨Z3085,(R Z6764 u68 68),Z3085,Z3085⟩⟩,⟨⟨Z712,Z4170,Z7791,Z712⟩,⟨Z1471,Z5140,Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6078,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3226 u94 94),Z6900,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3259 127),Z6973,(R u1 Z12 1)⟩,⟨(R u79 Z747 79),Z4358,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1521 u22 22),Z5171,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2568 113),Z6136,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z249,Z3465,Z7162,Z249⟩,⟨Z980,Z4749,Z980,Z980⟩,⟨Z1900,(R Z5472 u100 100),Z1900,Z1900⟩,⟨(R Z2775 u22 22),Z6342,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z452 65),Z3706,Z7324,(R u65 Z452 65)⟩,⟨Z1273,Z4882,Z1273,Z1273⟩,⟨Z2096,Z5706,Z2096,Z2096⟩,⟨Z2978,Z6694,Z2978,Z2978⟩⟩,⟨⟨Z603,Z3885,(R Z7640 u94 94),Z603⟩,⟨Z1397,Z5033,Z1397,Z1397⟩,⟨Z2338,Z5867,Z2338,Z2338⟩,⟨(R Z3121 u108 108),(R Z6816 u68 68),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3292 127),(R Z7029 u108 108),(R u1 Z38 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4470,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1629,(R Z5227 u84 84),Z1629,Z1629⟩,⟨(R u113 Z2624 113),(R Z6184 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z284,Z3539,(R Z7186 u82 82),Z284⟩,⟨(R u86 Z1053 86),(R (R Z4774 u84 84) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1934,(R Z5542 u100 100),Z1934,Z1934⟩,⟨(R u86 Z2797 86),Z6460,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z488,Z3764,(R Z7352 u94 94),Z488⟩,⟨Z1297,(R Z4924 u84 84),Z1297,Z1297⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5746,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u106 Z3005 106),(R Z6727 u68 68),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z647 79),Z4014,(R Z7681 u108 108),(R u79 Z647 79)⟩,⟨Z1413,(R Z5070 u84 84),Z1413,Z1413⟩,⟨(R Z2373 u42 42),(R Z5980 u68 68),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3164 127),(R (R Z6836 u68 68) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3345,Z7065,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4551,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1782,(R (R Z5258 u84 84) u100 100),Z1782,Z1782⟩,⟨Z2669,(R Z6228 u82 82),Z2669,Z2669⟩⟩,⟨⟨(R u15 Z320 15),Z3589,(R Z7235 u82 82),(R u15 Z320 15)⟩,⟨(R Z1154 u24 24),Z4827,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z1978 40),Z5584,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2852 127),Z6580,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z512,Z3817,Z7422,Z512⟩,⟨Z1317,Z4976,Z1317,Z1317⟩,⟨(R Z2214 u47 47),(R Z5776 u100 100),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3045 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z691,Z4114,(R (R Z7725 u94 94) u108 108),Z691⟩,⟨(R Z1445 u84 84),Z5114,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u48 Z2466 48),(R Z6022 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3200,(R (R Z6877 u68 68) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z194,Z3412,(R Z7113 u108 108),Z194⟩,⟨Z936,Z4638,Z936,Z936⟩,⟨(R u40 Z1824 40),(R Z5287 u84 84),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2712 49),(R Z6274 u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3644,(R (R Z7283 u82 82) u108 108),(R (R Z401 u68 68) u104 104)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4860 u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u40 Z2037 40),Z5623,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u49 Z2920 49),Z6660,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3861,(R Z7585 u94 94),(R u79 Z556 79)⟩,⟨Z1364,Z5009,Z1364,Z1364⟩,⟨Z2262,Z5805,Z2262,Z2262⟩,⟨Z3091,(R (R Z6774 u68 68) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R Z720 u94 94),(R Z4202 u84 84),(R Z7810 u108 108),(R Z720 u94 94)⟩,⟨Z1493,Z5147,Z1493,Z1493⟩,⟨(R u113 Z2527 113),Z6086,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3233 63),(R (R Z6912 u82 82) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3263 127),Z6979,(R u65 Z21 65)⟩,⟨(R u79 Z751 79),Z4378,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1553,Z5184,Z1553,Z1553⟩,⟨(R u113 (R u98 Z2573 98) 113),(R Z6152 u108 108),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3491,(R Z7166 u108 108),(R Z268 u22 22)⟩,⟨Z990,Z4755,Z990,Z990⟩,⟨Z1912,Z5512,Z1912,Z1912⟩,⟨(R Z2779 u22 22),Z6416,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z462,Z3733,Z7331,Z462⟩,⟨Z1285,Z4897,Z1285,Z1285⟩,⟨(R Z2108 u42 42),(R Z5711 u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2988 u42 42),Z6704,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z3907 u84 84),(R Z7655 u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1401,Z5046,Z1401,Z1401⟩,⟨Z2345,Z5938,Z2345,Z2345⟩,⟨(R u63 Z3125 63),(R Z6821 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3299 127),(R Z7040 u82 82),(R u65 Z66 65)⟩,⟨(R u79 Z785 79),Z4494,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u88 Z1650 88),(R Z5236 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2635 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z288,Z3553,(R Z7199 u82 82),Z288⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4781 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1944,(R Z5548 u100 100),Z1944,Z1944⟩,⟨(R u63 Z2815 63),Z6482,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u106 Z495 106),Z3771,Z7374,(R u106 Z495 106)⟩,⟨Z1301,(R Z4929 u84 84),Z1301,Z1301⟩,⟨(R u106 Z2181 106),(R Z5753 u100 100),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3009,(R Z6733 u68 68),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z658 79),Z4038,Z7685,(R u79 Z658 79)⟩,⟨Z1424,Z5090,Z1424,Z1424⟩,⟨Z2382,(R Z5996 u68 68),Z2382,Z2382⟩,⟨Z3177,(R (R Z6851 u68 68) u108 108),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z147,Z3355,(R Z7071 u94 94),Z147⟩,⟨Z879,(R Z4577 u100 100),Z879,Z879⟩,⟨Z1787,(R Z5266 u84 84),Z1787,Z1787⟩,⟨Z2673,Z6236,Z2673,Z2673⟩⟩,⟨⟨(R u79 Z340 79),Z3596,(R (R Z7240 u82 82) u94 94),(R u79 Z340 79)⟩,⟨(R u88 Z1159 88),Z4838,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1990,(R Z5598 u100 100),Z1990,Z1990⟩,⟨(R u40 Z2865 40),Z6596,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u15 Z519 15),Z3829,(R (R Z7439 u94 94) u108 108),(R u15 Z519 15)⟩,⟨(R (R Z1335 u82 82) u94 94),Z4982,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2238 u108 108),(R Z5781 u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z695,Z4138,(R Z7729 u94 94),Z695⟩,⟨Z1454,Z5127,Z1454,Z1454⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6032,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3209,(R Z6882 u68 68),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3418,Z7117,(R u1 Z211 1)⟩,⟨Z961,Z4690,Z961,Z961⟩,⟨Z1828,(R Z5301 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2731 113),Z6282,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3661,(R Z7287 u82 82),(R u1 Z414 1)⟩,⟨Z1242,(R Z4866 u100 100),Z1242,Z1242⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5655,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u113 Z2940 113),Z6668,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z569,Z3868,Z7611,Z569⟩,⟨Z1371,(R Z5013 u100 100),Z1371,Z1371⟩,⟨Z2302,Z5814,Z2302,Z2302⟩,⟨Z3096,(R Z6778 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z726 15),(R Z4218 u84 84),Z7816,(R u15 Z726 15)⟩,⟨(R Z1497 u94 94),(R Z5152 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2533 113),Z6094,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6919,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3268 63),(R Z6988 u94 94),(R u65 Z26 65)⟩,⟨(R u79 Z755 79),Z4419,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5191,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2596 49),Z6162,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3498,(R Z7173 u82 82),(R Z272 u22 22)⟩,⟨Z1037,Z4759,Z1037,Z1037⟩,⟨(R Z1922 u97 97),(R Z5522 u100 100),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u86 Z2788 86),(R Z6432 u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z476,Z3741,Z7340,Z476⟩,⟨Z1289,Z4909,Z1289,Z1289⟩,⟨(R u106 Z2115 106),(R Z5716 u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2992,Z6712,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z619 15),Z3974,Z7664,(R u15 Z619 15)⟩,⟨Z1405,Z5055,Z1405,Z1405⟩,⟨(R u48 Z2351 48),(R Z5958 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3137 63),(R Z6826 u68 68),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3321,(R Z7050 u82 82),(R u1 Z91 1)⟩,⟨(R u79 Z790 79),(R Z4514 u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5244 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2654,(R Z6210 u82 82),Z2654,Z2654⟩⟩,⟨⟨(R u86 Z292 86),Z3561,(R Z7223 u82 82),(R u86 Z292 86)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4810,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z1958,Z5556,Z1958,Z1958⟩,⟨(R u127 Z2834 127),(R Z6512 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z499,Z3794,(R Z7389 u108 108),Z499⟩,⟨Z1305,(R Z4935 u84 84),Z1305,Z1305⟩,⟨Z2191,(R Z5759 u100 100),Z2191,Z2191⟩,⟨Z3018,(R Z6739 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z671,(R Z4054 u84 84),(R Z7701 u94 94),Z671⟩,⟨Z1432,Z5096,Z1432,Z1432⟩,⟨(R u106 Z2392 106),(R Z6008 u68 68),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3190,(R Z6857 u68 68),Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z159,Z3373,(R Z7096 u94 94),Z159⟩,⟨Z888,Z4590,Z888,Z888⟩,⟨Z1809,(R (R Z5271 u84 84) u100 100),Z1809,Z1809⟩,⟨(R Z2695 u84 84),Z6248,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u79 Z346 79),Z3614,(R (R Z7245 u82 82) u94 94),(R u79 Z346 79)⟩,⟨Z1168,Z4848,Z1168,Z1168⟩,⟨(R Z2025 u104 104),Z5607,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u88 Z2889 88),(R Z6612 u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z531 15),Z3842,(R Z7479 u108 108),(R u15 Z531 15)⟩,⟨Z1341,Z4991,Z1341,Z1341⟩,⟨(R u48 Z2248 48),(R Z5788 u100 100),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3063 127),(R (R Z6760 u68 68) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z704,(R Z4150 u100 100),Z7775,Z704⟩,⟨Z1465,Z5136,Z1465,Z1465⟩,⟨(R u49 Z2514 49),Z6040,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3217,Z6889,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3437,(R (R Z7123 u94 94) u108 108),(R u65 Z226 65)⟩,⟨(R Z966 u84 84),Z4726,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1838,(R Z5311 u84 84),Z1838,Z1838⟩,⟨(R u113 Z2739 113),Z6290,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3668,Z7294,(R u1 Z424 1)⟩,⟨Z1257,Z4871,Z1257,Z1257⟩,⟨(R u40 Z2046 40),(R Z5663 u100 100),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u113 Z2952 113),(R Z6678 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z581,Z3876,Z7629,Z581⟩,⟨Z1388,(R Z5019 u100 100),Z1388,Z1388⟩,⟨(R Z2316 u47 47),Z5827,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3106,(R (R Z6788 u68 68) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z732 15),(R Z4246 u84 84),(R Z7845 u108 108),(R u15 Z732 15)⟩,⟨Z1504,Z5157,Z1504,Z1504⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6102 u82 82),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u127 Z3251 127),(R Z6927 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38934 ok38934)
