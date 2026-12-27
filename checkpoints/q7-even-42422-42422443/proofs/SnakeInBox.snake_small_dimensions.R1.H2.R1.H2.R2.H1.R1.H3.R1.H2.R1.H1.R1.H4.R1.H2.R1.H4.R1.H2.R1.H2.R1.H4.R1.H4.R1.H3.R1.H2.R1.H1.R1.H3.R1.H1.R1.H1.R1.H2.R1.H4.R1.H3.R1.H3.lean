import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s38459 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 101158828245028) (lf 57349)) (node (lf 1269903) (lf 9150593946049359642640) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 136353669906516) (lf 1630403) (lf 1630403)) (node (lf 16712016041) (lf 115461539659858) (lf 16712016041) (lf 16712016041))) (node (node (lf 756683911430455428) (lf 3375481) (lf 93466273382442) (lf 756683911430455428)) (node (lf 96218878664843) (lf 7895981168451274506268) (lf 96218878664843) (lf 96218878664843)) (node (lf 1728595) (lf 1004413776973873164) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 909801896485978120) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 18143082815497) (lf 878304193461829676) (lf 6936804531906789441586) (lf 18143082815497)) (node (lf 102266796662930) (lf 116559507521576) (lf 102266796662930) (lf 102266796662930)) (node (lf 16644751572) (lf 120959097602084) (lf 16644751572) (lf 16644751572)) (node (lf 68727329235005) (lf 1062926485121433612) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330428896601853558792) (lf 6420169578360718196752) (lf 1044942873474957380) (lf 10330428896601853558792)) (node (lf 16644513960) (lf 1116988373153153070) (lf 16644513960) (lf 16644513960)) (node (lf 1843421) (lf 1004410481391730744) (lf 1843421) (lf 1843421)) (node (lf 3293449) (lf 846758097833033748) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3260747) (lf 1062947375842476068) (lf 1597579)) (node (lf 270353) (lf 1134999473395925016) (lf 270353) (lf 270353)) (node (lf 98531217821735768226848834) (lf 860268901815189512) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846250187) (lf 630578717843881992) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3473791) (lf 1062942978333311018) (lf 13624254603)) (node (lf 59926672416811) (lf 102265050841116) (lf 59926672416811) (lf 59926672416811)) (node (lf 8929206034056162730178) (lf 122605479002132) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130775) (lf 8560117987306438590472) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570224147) (lf 12214362166) (lf 8560136028093227171896) (lf 5570224147)) (node (lf 7852236857) (lf 9150368781461153497132) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956933029675162) (lf 882798991828877354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606779068) (lf 1044912086343614476) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8043618171440365453450) (lf 9150341744470226436112) (lf 1044950570056351826) (lf 8043618171440365453450)) (node (lf 7010609527555859234970) (lf 12214403126) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 1004423675799896124) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 801722105317441556) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3195229) (lf 103361878130724) (lf 13221568645)) (node (lf 15503532167) (lf 100060390408216) (lf 15503532167) (lf 15503532167)) (node (lf 1663051) (lf 909801897895477256) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 7231790284410349322248) (lf 16980484269) (lf 16980484269))) (node (node (lf 95117487743115) (lf 107212852920344) (lf 1062950674377408560) (lf 95117487743115)) (node (lf 59927477723149) (lf 9298086840443081441308) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832804051) (lf 1004418175557320724) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070710259417144) (lf 8707754990291166740488) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 46731190542357) (lf 13826023502) (lf 8560280143281303289912) (lf 46731190542357)) (node (lf 101717107957911) (lf 927836086473392172) (lf 101717107957911) (lf 101717107957911)) (node (lf 105181121531399715726983196) (lf 108858027065392) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 2105535) (lf 846753703544717324) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186381) (lf 8264925050528321617936) (lf 103914386186381) (lf 103914386186381)) (node (lf 1024061) (lf 1135009369000837178) (lf 1024061) (lf 1024061)) (node (lf 15906709733) (lf 1062957271447494724) (lf 15906709733) (lf 15906709733)) (node (lf 3162411) (lf 7748515297854340235284) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1237127) (lf 3309923) (lf 1044950569250865188) (lf 1237127)) (node (lf 57727112224777) (lf 16643981336) (lf 57727112224777) (lf 57727112224777)) (node (lf 43435743043599) (lf 765688908842614796) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958121) (lf 990866690986508296) (lf 1958121) (lf 1958121))) (node (node (lf 5301723143) (lf 878301993364799516) (lf 990900775847247920) (lf 5301723143)) (node (lf 11745452175) (lf 8264925063722461151272) (lf 11745452175) (lf 11745452175)) (node (lf 14430134471) (lf 122607492284452) (lf 14430134471) (lf 14430134471)) (node (lf 8255135803) (lf 7453151215494289850380) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 1008926176385433690) (lf 8560280145480326545468) (lf 3691192343)) (node (lf 66524279136281) (lf 8265069181109560524844) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135028616763703452) (lf 1004410480989077554) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1056889) (lf 801722100888141844) (lf 1056889) (lf 1056889))) (node (node (lf 8117414157133615939724) (lf 119856431841296) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564859) (lf 981901273039798344) (lf 1564859) (lf 1564859)) (node (lf 1892551) (lf 1004418179181199434) (lf 1892551) (lf 1892551)) (node (lf 3408183) (lf 945837293393559572) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 90119) (lf 3293509) (lf 111055640854564) (lf 90119)) (node (lf 1564823) (lf 85766739034136) (lf 1564823) (lf 1564823)) (node (lf 97926681115941660810297348) (lf 136353804124246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8255283307) (lf 1062970465587028060) (lf 8255283307) (lf 8255283307))) (node (node (lf 92368641532038) (lf 3539321) (lf 8707691958588081111082) (lf 92368641532038)) (node (lf 129204227498123) (lf 6862972507520915324956) (lf 129204227498123) (lf 129204227498123)) (node (lf 102157552558725185994768402) (lf 1004423672578670604) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121131109) (lf 1062924286098276360) (lf 8121131109) (lf 8121131109))) (node (node (lf 10035244966473436872712) (lf 963877534184423468) (lf 846774594265645106) (lf 10035244966473436872712)) (node (lf 1089973376620322962) (lf 136350717116456) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133398278219) (lf 127550328922148) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 6936741460621285212172) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 7600761199080276983824) (lf 8117513257211776352326) (lf 3959660571)) (node (lf 11585104750433446281242) (lf 123156980039726) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1843361) (lf 1004418177973239864) (lf 1843361) (lf 1843361)) (node (lf 3293453) (lf 945837291111579668) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3440975) (lf 891813885987192868) (lf 872488965)) (node (lf 15100813469) (lf 11543085080) (lf 15100813469) (lf 15100813469)) (node (lf 98531217821735768159698950) (lf 74773166325768) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 7305541231908302716936) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 878287698908119056) (lf 945853783786012720) (lf 13624369291)) (node (lf 33538124898317) (lf 954848888547246108) (lf 33538124898317) (lf 33538124898317)) (node (lf 8929206034056095482002) (lf 860288693830090772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 7305757404690416893960) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 1135014320695902262) (lf 7748515317645549535288) (lf 10403094675)) (node (lf 4093943829) (lf 100067101294636) (lf 4093943829) (lf 4093943829)) (node (lf 53332555817045) (lf 1004423674591936554) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056891) (lf 801717707270930444) (lf 1056891) (lf 1056891))) (node (node (lf 51129505521677) (lf 774698305577123856) (lf 51129505521677) (lf 51129505521677)) (node (lf 9224227823600260169882) (lf 1135007169977581622) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1089999768121016514) (lf 122608163913788) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3359007) (lf 8117396136133673811988) (lf 3359007) (lf 3359007)))) (node (node (node (lf 882786900221427845) (lf 3318163) (lf 1044942872669356068) (lf 882786900221427845)) (node (lf 15503646855) (lf 12482723864) (lf 15503646855) (lf 15503646855)) (node (lf 12175328513094792527882) (lf 990866691188293640) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960527) (lf 8117233999950018412552) (lf 7449960527) (lf 7449960527))) (node (node (lf 95118293082253) (lf 107214866432024) (lf 909830483788398640) (lf 95118293082253)) (node (lf 130303739125901) (lf 6862963506918730334248) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510330785941) (lf 1044957719029415956) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130745) (lf 945830696323792904) (lf 16712130745) (lf 16712130745))) (node (node (lf 83418980732527781374738436) (lf 14630469667) (lf 1044936276405190712) (lf 83418980732527781374738436)) (node (lf 12282388631) (lf 1116987273641525292) (lf 12282388631) (lf 12282388631)) (node (lf 139103322218715) (lf 122609640030256) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056383) (lf 7748524300655548481548) (lf 2056383) (lf 2056383))) (node (node (lf 103914654638229) (lf 7896044212248988041232) (lf 103914654638229) (lf 103914654638229)) (node (lf 4094009373) (lf 138550948364346) (lf 4094009373) (lf 4094009373)) (node (lf 1892455) (lf 1004413780866187334) (lf 1892455) (lf 1892455)) (node (lf 3440941) (lf 7453376399873705295892) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13745036271623) (lf 3309929) (lf 1062970465587003428) (lf 13745036271623)) (node (lf 57728185999369) (lf 1135030259721961496) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893198023) (lf 122604942131212) (lf 13893198023) (lf 13893198023)) (node (lf 2105577) (lf 765686706665242632) (lf 2105577) (lf 2105577))) (node (node (lf 11745239183) (lf 954870333855924252) (lf 945866977925742640) (lf 11745239183)) (node (lf 3288719405) (lf 8264961092519480180776) (lf 3288719405) (lf 3288719405)) (node (lf 14430036119) (lf 122608163455012) (lf 14430036119) (lf 14430036119)) (node (lf 16980598971) (lf 666609718449569804) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 1135030264486920288) (lf 1062952873937961020) (lf 12282159251)) (node (lf 3825541145) (lf 9298113870836938735660) (lf 3825541145) (lf 3825541145)) (node (lf 778331) (lf 1004413779524010034) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 891794094777729044) (lf 17249050849) (lf 17249050849))) (node (node (lf 270359) (lf 9298086833846011674640) (lf 270359) (lf 270359)) (node (lf 8657543217) (lf 1008926169741606984) (lf 8657543217) (lf 8657543217)) (node (lf 66527500509225) (lf 1044957722653294666) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359035) (lf 1062930883705405460) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 129749620228132) (lf 1106053)) (node (lf 8191210140627507527822) (lf 783718697226534936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 116561454579844) (lf 136354475212896) (lf 116561454579844) (lf 116561454579844)) (node (lf 8255266891) (lf 1062977070374420584) (lf 8255266891) (lf 8255266891))) (node (node (lf 2885787659) (lf 3391869) (lf 8707709972986590625834) (lf 2885787659)) (node (lf 1053944579064430763) (lf 7822203199355556839452) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410953392339) (lf 1062972117002059788) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 8117369107938839773192) (lf 2023543) (lf 2023543))) (node (node (lf 88520417976457) (lf 107214061240366) (lf 909824989048946738) (lf 88520417976457)) (node (lf 4094058533) (lf 6715398563727063498796) (lf 4094058533) (lf 4094058533)) (node (lf 138003542139083) (lf 129757338239012) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067180221) (lf 8707628891700623392780) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361547) (lf 9297861653864642740240) (lf 8707908146763358076998) (lf 10537361547)) (node (lf 138001394393267) (lf 9150512897748741242926) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 105015709433912) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 81371645476884) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3162451) (lf 101162854842404) (lf 1409392645)) (node (lf 417827) (lf 1008900880973791256) (lf 417827) (lf 417827)) (node (lf 1035941177349128326) (lf 74773166424072) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639378441399517228) (lf 8707493781512778776584) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 24740957921293) (lf 878304191582781456) (lf 97864319909936) (lf 24740957921293)) (node (lf 26941055082509) (lf 113260167282716) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995624981) (lf 1004410478975811604) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 8707709954294892953608) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 1135014320964337722) (lf 882806689819557944) (lf 14161207443)) (node (lf 11363464596172407341076) (lf 8264961094718503436332) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 51133398294557) (lf 105014769909802) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007727) (lf 8560117989505461846028) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569869) (lf 7895981161854204739600) (lf 51131384569869) (lf 51131384569869)) (node (lf 4094124061) (lf 123157516910646) (lf 4094124061) (lf 4094124061)) (node (lf 7047258181) (lf 1004413780731969604) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 7305757411287486660628) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 1062958370958917668) (lf 4764803079)) (node (lf 126456052383878) (lf 123151745351704) (lf 126456052383878) (lf 126456052383878)) (node (lf 120410416439435) (lf 1062972116733624328) (lf 120410416439435) (lf 120410416439435)) (node (lf 1958095) (lf 765686706262540296) (lf 1958095) (lf 1958095))) (node (node (lf 774698310208405636) (lf 117660831105048) (lf 1062952873400696880) (lf 774698310208405636)) (node (lf 129753983303820) (lf 7895981175048344272936) (lf 129753983303820) (lf 129753983303820)) (node (lf 14295802005) (lf 81371645861908) (lf 14295802005) (lf 14295802005)) (node (lf 16712016057) (lf 1044909888126124040) (lf 16712016057) (lf 16712016057))) (node (node (lf 954848892909928580) (lf 15033983072) (lf 8560172059089269456956) (lf 954848892909928580)) (node (lf 1515577) (lf 117659287601196) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 129755190755376) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 7748542315054057996300) (lf 1958111) (lf 1958111))) (node (node (lf 121508719763613) (lf 963849490866438160) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021021) (lf 14227767368) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040927463) (lf 990900782491205702) (lf 16040927463) (lf 16040927463)) (node (lf 3506479) (lf 8707754996888236507156) (lf 3506479) (lf 3506479)))) (node (node (node (lf 40134926016521) (lf 3309933) (lf 129750157590564) (lf 40134926016521)) (node (lf 15637749897) (lf 92369446043676) (lf 15637749897) (lf 15637749897)) (node (lf 13893165199) (lf 846753702135431180) (lf 13893165199) (lf 13893165199)) (node (lf 7852679219) (lf 8560054936911655288840) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222791) (lf 878297596123529256) (lf 1062964968028782640) (lf 11745222791)) (node (lf 3288702993) (lf 11274879016) (lf 3288702993) (lf 3288702993)) (node (lf 9076798001593970114710) (lf 108864469516324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 828739301008506892) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 774698303697911824) (lf 891820486144081988) (lf 14429905047)) (node (lf 8120639513) (lf 9150593961442522431532) (lf 8120639513) (lf 8120639513)) (node (lf 1827035) (lf 1044940128856637490) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 1044916484390027284) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 9150539902853831098384) (lf 188431) (lf 188431)) (node (lf 1441222253529727008) (lf 116562057658446) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 108807751456828358694338600) (lf 122609103437898) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3350935) (lf 846770192460890148) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 882803388063301668) (lf 1138823)) (node (lf 6509830173) (lf 954855485616750616) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 8265105231896812109908) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 129757338304620) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033517067) (lf 3359103) (lf 8707755008982864412714) (lf 5033517067)) (node (lf 1417261) (lf 9297942725255005323292) (lf 1417261) (lf 1417261)) (node (lf 120410819158163) (lf 122605478903828) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147447) (lf 7231952413996934955016) (lf 8121147447) (lf 8121147447))) (node (node (lf 720655664502898824) (lf 1116999921649516590) (lf 1062947376379822130) (lf 720655664502898824)) (node (lf 7852154917) (lf 7600842279266732589100) (lf 7852154917) (lf 7852154917)) (node (lf 138003407855771) (lf 93464864096298) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224522429) (lf 846753699786522636) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698111123) (lf 756683907067609104) (lf 990902976481296458) (lf 14698111123)) (node (lf 102816351084699) (lf 9150593962542034059310) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 1004411581171810364) (lf 1990885) (lf 1990885)) (node (lf 3408153) (lf 7748434233061047418900) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 945859281344233508) (lf 4630683653)) (node (lf 11745435783) (lf 95662343831576) (lf 11745435783) (lf 11745435783)) (node (lf 40136939708425) (lf 1004403881100640264) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726061) (lf 666607514862911496) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652997286160605194) (lf 954870333050617872) (lf 909828284765110320) (lf 9887652997286160605194)) (node (lf 59926672416781) (lf 123155772080156) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327672045637) (lf 909832138022010900) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077753) (lf 8560172030501967134728) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7748434236364146507923) (lf 113262784528456) (lf 8560199078488010473528) (lf 7748434236364146507923)) (node (lf 1396180759429439538) (lf 102266124582956) (lf 1396180759429439538) (lf 1396180759429439538)) (node (lf 68725987057693) (lf 122607894986800) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 7305757406889440149516) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 9297933711458680799248) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8389107771) (lf 12482838586) (lf 8389107771) (lf 8389107771)) (node (lf 7315693605) (lf 1004423676336767044) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 8560136008302017871892) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122439) (lf 3162467) (lf 1044946171204288548) (lf 1122439)) (node (lf 26940786647049) (lf 14227767320) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053962173196812426) (lf 1004384090159480844) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911023) (lf 846751500763168776) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 138551552344088) (lf 990899676335603760) (lf 1171471)) (node (lf 1360113478899417102) (lf 9297933724652820332584) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 65426780905495) (lf 122606955348004) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615723) (lf 666609713886167052) (lf 8389615723) (lf 8389615723))) (node (node (lf 116558702747780) (lf 1117009268907638868) (lf 8117459208518689669180) (lf 116558702747780)) (node (lf 3825655849) (lf 138550008840236) (lf 3825655849) (lf 3825655849)) (node (lf 139103053717661) (lf 860288695843356722) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067577) (lf 8707908114877520871436) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730829) (lf 1134986279256653840) (lf 121508719730829) (lf 121508719730829)) (node (lf 138551150198940) (lf 16643981384) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040911047) (lf 1062958370959122502) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 8707773011286746021908) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79791760605869319544422404) (lf 3195253) (lf 891806189405732906) (lf 79791760605869319544422404)) (node (lf 32438747504683) (lf 6862963500321660567580) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101190289) (lf 891817738975625228) (lf 15101190289) (lf 15101190289)) (node (lf 16846315731) (lf 828737101985349640) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 1008913530189774888) (lf 120954064437296) (lf 1187857)) (node (lf 3959873587) (lf 1008898681950765096) (lf 3959873587) (lf 3959873587)) (node (lf 16711950549) (lf 111057050353700) (lf 16711950549) (lf 16711950549)) (node (lf 68727732084829) (lf 909804095509135372) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 31337759285257) (lf 963849490866044944) (lf 8560280149878373056580) (lf 31337759285257)) (node (lf 136351858475176) (lf 9150422825756193669166) (lf 136351858475176) (lf 136351858475176)) (node (lf 1585337444088922204) (lf 122607492825138) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3285391) (lf 8707628896098669903892) (lf 3285391) (lf 3285391))) (node (node (lf 1319055) (lf 9150548910053085855760) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 136353267253326) (lf 581699) (lf 581699)) (node (lf 15638257833) (lf 1044950569250971730) (lf 15638257833) (lf 15638257833)) (node (lf 3473729) (lf 1044928579017981988) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 103358119936036) (lf 90117)) (node (lf 1564827) (lf 9298167898639304491024) (lf 1564827) (lf 1564827)) (node (lf 1663171) (lf 138552693194836) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425576) (lf 122609640308818) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 79174032212100) (lf 3424633) (lf 6936804527508742930474) (lf 79174032212100)) (node (lf 129204361732267) (lf 8264916049926136627228) (lf 129204361732267) (lf 129204361732267)) (node (lf 50033618231379) (lf 945832893937762316) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867109) (lf 945830694041813000) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 26939175837705) (lf 107213927022636) (lf 828760195756130354) (lf 26939175837705)) (node (lf 133053390700723) (lf 117659019165736) (lf 133053390700723) (lf 133053390700723)) (node (lf 16644833494) (lf 120952655151140) (lf 16644833494) (lf 16644833494)) (node (lf 68726792364093) (lf 76973598867468) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10330428900450345598984) (lf 6862891436130552741904) (lf 1062957271984472132) (lf 10330428900450345598984)) (node (lf 1531963) (lf 113261375242286) (lf 1531963) (lf 1531963)) (node (lf 17248821469) (lf 891817741928415288) (lf 17248821469) (lf 17248821469)) (node (lf 3326217) (lf 882786895388868628) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3293515) (lf 97864319909924) (lf 1597587)) (node (lf 6509830161) (lf 783720896249823256) (lf 6509830161) (lf 6509830161)) (node (lf 98530627489893313900199942) (lf 666607518017028104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250155) (lf 6789032397843495747592) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3506559) (lf 828760191729549360) (lf 11476787339)) (node (lf 33538124898341) (lf 8264979100320919928860) (lf 33538124898341) (lf 33538124898341)) (node (lf 8043744303020015894674) (lf 860285395295158292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130743) (lf 8707691939896383438856) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 13087719478) (lf 8707709980683172020280) (lf 5570256915)) (node (lf 3825508373) (lf 9297942734051098345516) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956933029609626) (lf 1004410480452206634) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513899808129212) (lf 1062926485121531916) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1286173) (lf 6420241635954756255760) (lf 1062964968565866578) (lf 1286173)) (node (lf 9224227824150620029098) (lf 954863182198407222) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 1044957721713770556) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 6936804515414115024916) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3244381) (lf 891820483057057828) (lf 10000375941)) (node (lf 12282355847) (lf 12214255640) (lf 12282355847) (lf 12282355847)) (node (lf 58829979639883) (lf 1004413776705437704) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104127590573) (lf 7305577260705321746440) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95118293049483) (lf 107213658325016) (lf 101162854842416) (lf 95118293049483)) (node (lf 90673421238059478307651596) (lf 9298167905236374257692) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916741) (lf 990873288258060308) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710125199416) (lf 891787500795248648) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1677893637) (lf 14227767331) (lf 8707854095871248138296) (lf 1677893637)) (node (lf 135802102669491) (lf 954857684640268332) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492372788973043740) (lf 111057050353712) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056439) (lf 7305793435686459179020) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230797) (lf 9297942718657935556624) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094009373) (lf 116560715481146) (lf 4094009373) (lf 4094009373)) (node (lf 15638241477) (lf 107764958265412) (lf 15638241477) (lf 15638241477)) (node (lf 3244331) (lf 8117450179329202356244) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 1062964968028782628) (lf 13355901063)) (node (lf 31339370061833) (lf 16912449560) (lf 31339370061833) (lf 31339370061833)) (node (lf 12322920488879339945998) (lf 1004396184787566604) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248919785) (lf 1044909887320260616) (lf 17248919785) (lf 17248919785))) (node (node (lf 5301985295) (lf 878304192388087836) (lf 1044943972181000240) (lf 5301985295)) (node (lf 16040452267) (lf 9150368779262130241576) (lf 16040452267) (lf 16040452267)) (node (lf 16577650899) (lf 105015708942372) (lf 16577650899) (lf 16577650899)) (node (lf 16980599027) (lf 7748299120674179547148) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 1117012567442522202) (lf 990895279899902012) (lf 5838675991)) (node (lf 466985) (lf 9150512896649229615148) (lf 466985) (lf 466985)) (node (lf 1135030266232471708) (lf 891817741525762098) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1056865) (lf 828743699055018004) (lf 1056865) (lf 1056865))) (node (node (lf 8117414155484147122316) (lf 123154966773776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564855) (lf 1008922871206674504) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 990902975072010314) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 8707854076080038838292) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 115454224236580) (lf 155655)) (node (lf 1826967) (lf 10469212184) (lf 1826967) (lf 1826967)) (node (lf 11953940565910645915652) (lf 138552827412566) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742795) (lf 1062972122370768988) (lf 7315742795) (lf 7315742795))) (node (node (lf 92368641532036) (lf 3187075) (lf 7231970447087142141994) (lf 92368641532036)) (node (lf 102816082649227) (lf 783712101901647900) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438002440724053245970) (lf 1044912086343999500) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121131093) (lf 74774575710216) (lf 8121131093) (lf 8121131093))) (node (node (lf 79724190736521) (lf 1008913530458210348) (lf 8117450195821876772914) (lf 79724190736521)) (node (lf 4094107699) (lf 138549740404776) (lf 4094107699) (lf 4094107699)) (node (lf 67626206978123) (lf 127558314950692) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852565098911132447113276) (lf 7231889365801174908940) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6107144219) (lf 7822122127965194256400) (lf 8707809067571555745862) (lf 6107144219)) (node (lf 11585104750433446215706) (lf 136351119769646) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 843877) (lf 1044940129259290680) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 990873288056373268) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 990893079265738788) (lf 1409359877)) (node (lf 123156108116112) (lf 927836086473162776) (lf 123156108116112) (lf 123156108116112)) (node (lf 127008023109831) (lf 122604673597448) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639378441399517284) (lf 7748263089678137262088) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624500363) (lf 878294295977984016) (lf 990889780730806320) (lf 13624500363)) (node (lf 59927477723179) (lf 1008892084880998428) (lf 59927477723179) (lf 59927477723179)) (node (lf 1744981) (lf 1004403881905946644) (lf 1744981) (lf 1744981)) (node (lf 16577781943) (lf 7453331357280361742344) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 107214866546746) (lf 8117450199120411656248) (lf 12013707411)) (node (lf 7852236837) (lf 7600878308063751618604) (lf 7852236837) (lf 7852236837)) (node (lf 68725987057755) (lf 1044957720505810986) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 6936804511016068513804) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 94567664025616) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 116560447045686) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 891820484734795844) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 8560117993903508357140) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3375457) (lf 1062957271447273508) (lf 1105927)) (node (lf 100067236446342) (lf 589848) (lf 100067236446342) (lf 100067236446342)) (node (lf 12175328519691862294538) (lf 1004423672310235144) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 8559955857719852957704) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293049477) (lf 13086818328) (lf 945859281344233520) (lf 95118293049477)) (node (lf 130304812884109) (lf 774711499716657192) (lf 130304812884109) (lf 130304812884109)) (node (lf 117112149942421) (lf 1062930883168428052) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018089) (lf 8560280116893024223240) (lf 17249018089) (lf 17249018089))) (node (node (lf 117108525670547) (lf 14631329882) (lf 1062950674914705464) (lf 117108525670547)) (node (lf 16577388723) (lf 1135001672419442732) (lf 16577388723) (lf 16577388723)) (node (lf 123709890977949) (lf 120952655151152) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 8560181039900245147660) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682645) (lf 8264979093723850162192) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389107741) (lf 8265123232001670463546) (lf 8389107741) (lf 8389107741)) (node (lf 7449944167) (lf 945864786217418822) (lf 7449944167) (lf 7449944167)) (node (lf 3506477) (lf 7748524305053594992660) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40133315338247) (lf 3178861) (lf 120954064437284) (lf 40133315338247)) (node (lf 10920940896786848227336) (lf 6346436651858344083484) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 16040714443) (lf 801717705861644300) (lf 16040714443) (lf 16040714443)) (node (lf 140753462198504) (lf 6936741458422261956616) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 13892722831) (lf 1008913529384468508) (lf 1044946171204288560) (lf 13892722831)) (node (lf 3288719401) (lf 9150404808059149271080) (lf 3288719401) (lf 3288719401)) (node (lf 16577650839) (lf 107764957872164) (lf 16577650839) (lf 16577650839)) (node (lf 16846315739) (lf 765688905285795852) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 1135043458626453624) (lf 7748524331441874059332) (lf 14429642899)) (node (lf 8120639513) (lf 8265105209906579554348) (lf 8120639513) (lf 8120639513)) (node (lf 778327) (lf 1004418177570586674) (lf 778327) (lf 778327)) (node (lf 2105593) (lf 909808493555646484) (lf 2105593) (lf 2105593))) (node (node (lf 270351) (lf 7896161305839299887120) (lf 270351) (lf 270351)) (node (lf 8657510449) (lf 1117015860944044104) (lf 8657510449) (lf 8657510449)) (node (lf 13282196222757368004680) (lf 1062960569982378058) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391803) (lf 93461709930532) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 7785021476) (lf 1138821)) (node (lf 2214830105) (lf 819747494782369816) (lf 2214830105) (lf 2214830105)) (node (lf 125357547602052) (lf 138553498501216) (lf 125357547602052) (lf 125357547602052)) (node (lf 7181262891) (lf 127556167565416) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 3416479) (lf 7305793452179133595690) (lf 5033271307)) (node (lf 1053937981860438154) (lf 7895990175650529263644) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 133605092925651) (lf 122604942688268) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147507) (lf 8560090965708674318344) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731940489) (lf 13087653934) (lf 945853786067976242) (lf 9731940489)) (node (lf 4094058517) (lf 6862972516317008347180) (lf 4094058517) (lf 4094058517)) (node (lf 138003542139035) (lf 12818743332) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067049149) (lf 765688910251900940) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12550643867) (lf 6346436645261274316816) (lf 1044943972986585158) (lf 12550643867)) (node (lf 103916399583387) (lf 8265096203806836424750) (lf 103916399583387) (lf 103916399583387)) (node (lf 106994141370981130044981282) (lf 122607895478328) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 6936777493816350752788) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483134469) (lf 3227987) (lf 882808885621522468) (lf 2483134469)) (node (lf 3020234789) (lf 1116987273641295896) (lf 3020234789) (lf 3020234789)) (node (lf 1035945575395639430) (lf 860285394489851912) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788191944845590572) (lf 630578722407284744) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 80999653353768227677749252) (lf 107212047974416) (lf 846777889042399280) (lf 80999653353768227677749252)) (node (lf 59926672416805) (lf 116558702215196) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327135158341) (lf 891817739512496148) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 846751504521461768) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013756563) (lf 589859) (lf 8560181064089500958776) (lf 12013756563)) (node (lf 11363716799950966112276) (lf 9150404810258172526636) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 68725718605853) (lf 105015306240048) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 8707691942095406694412) (lf 1007711) (lf 1007711))) (node (node (lf 85835946946058649289785356) (lf 8043555114444149587984) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107771) (lf 136351656640566) (lf 8389107771) (lf 8389107771)) (node (lf 7047258149) (lf 945863680263340100) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 7453331363877431509012) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 108859436351524) (lf 4764917767)) (node (lf 126456052433030) (lf 136347495497752) (lf 126456052433030) (lf 126456052433030)) (node (lf 1053962173398212802) (lf 105012488208392) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1958063) (lf 74770012209160) (lf 1958063) (lf 1958063))) (node (node (lf 774704907479523466) (lf 119859854393368) (lf 103361878130736) (lf 774704907479523466)) (node (lf 1062952877763674252) (lf 8043555127638289121320) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510330671253) (lf 122605479559188) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315186360) (lf 1062924286635638792) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 116558702747794) (lf 16644595832) (lf 8707746011679214305340) (lf 116558702747794)) (node (lf 466999) (lf 119858310889516) (lf 466999) (lf 466999)) (node (lf 139103322218709) (lf 129749620613168) (lf 139103322218709) (lf 139103322218709)) (node (lf 1958079) (lf 8560235083095773691916) (lf 1958079) (lf 1958079))) (node (node (lf 103914386137229) (lf 981863889644355600) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100905906333) (lf 14362001480) (lf 139100905906333) (lf 139100905906333)) (node (lf 16577798375) (lf 990900776048754758) (lf 16577798375) (lf 16577798375)) (node (lf 3211569) (lf 891794097865015316) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40134926082057) (lf 3342701) (lf 828755793683021866) (lf 40134926082057)) (node (lf 128105521160329) (lf 9297915703657241051164) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040714383) (lf 1004406080392364044) (lf 16040714383) (lf 16040714383)) (node (lf 7718199347) (lf 8707628889501600137224) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 107213658587176) (lf 115456506216496) (lf 13892706439)) (node (lf 3288670225) (lf 954855485617012776) (lf 3288670225) (lf 3288670225)) (node (lf 15101255893) (lf 108858027065380) (lf 15101255893) (lf 15101255893)) (node (lf 16846119099) (lf 846753699786424332) (lf 16846119099) (lf 16846119099))) (node (node (lf 963870385950048390) (lf 837748699420622864) (lf 8117513256112264724548) (lf 963870385950048390)) (node (lf 66524279021593) (lf 9298167914032467279916) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827031) (lf 1044957721042681906) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 1062930883167944724) (lf 3195139) (lf 3195139))) (node (node (lf 10551960966120767406094) (lf 9298113855443775946768) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1441222253529661472) (lf 117661569302606) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 13282196222757367775272) (lf 990907373118521426) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3375425) (lf 882798990016725028) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 891810587452260388) (lf 1204359)) (node (lf 2214797329) (lf 981877083783626776) (lf 2214797329) (lf 2214797329)) (node (lf 47834058006599) (lf 8265123246295321624660) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 5460866824533992112136) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3383707) (lf 891806192492920874) (lf 9597722763)) (node (lf 26941055131685) (lf 819740898920677404) (lf 26941055131685) (lf 26941055131685)) (node (lf 133605361377491) (lf 765693306889125908) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 7305739390291907379208) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 1135014320159031342) (lf 7231970454783723536440) (lf 1204243)) (node (lf 7852154901) (lf 7822203208151649861676) (lf 7852154901) (lf 7852154901)) (node (lf 138003407790235) (lf 860285396771553322) (lf 138003407790235) (lf 138003407790235)) (node (lf 139104127525053) (lf 882782497342357516) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550627467) (lf 92368640737296) (lf 1062960570519355466) (lf 12550627467)) (node (lf 138001260109995) (lf 9298167915131978907694) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 1004413780195098684) (lf 1876163) (lf 1876163)) (node (lf 3424537) (lf 8117369114535909539860) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 990895278289027108) (lf 4630814725)) (node (lf 15503581353) (lf 11677319192) (lf 15503581353) (lf 15503581353)) (node (lf 57729259986953) (lf 1004406080123928584) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127639725) (lf 6567707497755597504520) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887652997285959254020) (lf 963877532305375248) (lf 945857082320945200) (lf 9887652997285959254020)) (node (lf 33538124849165) (lf 136349911810076) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995510293) (lf 909808494965243924) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926621024313) (lf 8707745983091911983112) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1220629) (lf 117660831105096) (lf 909828287583830072) (lf 1220629)) (node (lf 11437512781245968695318) (lf 7822257251347178405932) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 68725718556701) (lf 103360468844592) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 7748479264659274694668) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 783705504831881232) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 954865381221662778) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 1044942878508122180) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 8707709960891962720276) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 1062960569982205988) (lf 13355786375)) (node (lf 57727649128485) (lf 14362001432) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634058124478159274122) (lf 105012755988492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 882780298319003656) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 878296495806578716) (lf 1044942872669356080) (lf 3154255887)) (node (lf 11142328842871013457934) (lf 783718698971414568) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12618104422856248672326) (lf 12818186276) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615707) (lf 6567707499954620760076) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237015) (lf 1008923977362178134) (lf 8560181066288524214332) (lf 1237015)) (node (lf 3825655833) (lf 7822347323339725979692) (lf 3825655833) (lf 3825655833)) (node (lf 1135030266232520916) (lf 1004403883919212594) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658067553) (lf 1062926485658894348) (lf 8658067553) (lf 8658067553))) (node (node (lf 6936696433977169445004) (lf 113259361976336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1135011022429847708) (lf 16912449608) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1958119) (lf 108864469893190) (lf 1958119) (lf 1958119)) (node (lf 3391797) (lf 909808496374530068) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760605869320014209028) (lf 3277173) (lf 990885382684278826) (lf 79791760605869320014209028)) (node (lf 90068884478223274941366282) (lf 774704902646890524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695889) (lf 891789698409218060) (lf 1695889) (lf 1695889)) (node (lf 16846315699) (lf 846751500763267080) (lf 16846315699) (lf 16846315699))) (node (node (lf 9346855575561) (lf 1135014319756378152) (lf 1062977062656868400) (lf 9346855575561)) (node (lf 92487031319406406267060242) (lf 1116985074618269736) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 136354475983060) (lf 122609103093796) (lf 136354475983060) (lf 136354475983060)) (node (lf 70926889558109) (lf 945832893064970252) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 84626873552489231146975240) (lf 1008885487810838544) (lf 8707854102468317904964) (lf 84626873552489231146975240)) (node (lf 16644513974) (lf 11677532206) (lf 16644513974) (lf 16644513974)) (node (lf 12987084341976450695200) (lf 860290895269298232) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293443) (lf 765693308298412052) (lf 3293443) (lf 3293443))) (node (node (lf 1564833) (lf 9298122862643030704144) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 117661971955796) (lf 614467) (lf 614467)) (node (lf 16712016101) (lf 1044957723190165586) (lf 16712016101) (lf 16712016101)) (node (lf 3506497) (lf 1062942977795899428) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 107756703318052) (lf 155653)) (node (lf 1826971) (lf 9298275985030361579536) (lf 1826971) (lf 1826971)) (node (lf 1728707) (lf 119861129461846) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 1044956072647655516) (lf 1925227) (lf 1925227))) (node (node (lf 756683911430455428) (lf 3449251) (lf 8117396148228301717546) (lf 756683911430455428)) (node (lf 102815948431499) (lf 9150359765465805717532) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033483997203) (lf 1004418175020449804) (lf 50033483997203) (lf 50033483997203)) (node (lf 68727597867093) (lf 990866690986606600) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035172900632860393480) (lf 13087637548) (lf 7231970451485188653106) (lf 10035172900632860393480)) (node (lf 133053122240658) (lf 119858042454056) (lf 133053122240658) (lf 133053122240658)) (node (lf 16644833492) (lf 122610311200804) (lf 16644833492) (lf 16644833492)) (node (lf 114852675792889672658419772) (lf 765688905688498188) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330428900450345582600) (lf 702640711539064848) (lf 7748542346939895201862) (lf 10330428900450345582600)) (node (lf 33539064487979) (lf 116559910174766) (lf 33539064487979) (lf 33539064487979)) (node (lf 17248821469) (lf 1004411580903374904) (lf 17248821469) (lf 17248821469)) (node (lf 3178765) (lf 891794094777827348) (lf 3178765) (lf 3178765)))) (node (node (node (lf 873778601320824964) (lf 3342667) (lf 846777889042399268) (lf 873778601320824964)) (node (lf 794657) (lf 819749693805658136) (lf 794657) (lf 794657)) (node (lf 98531217785703672605851654) (lf 1004384089891045384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 6936606350433440595976) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3539327) (lf 846774590507466800) (lf 13624270987)) (node (lf 24741897609229) (lf 9297996768450533867548) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929188018558074372242) (lf 801722103908155412) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880279) (lf 828737106011947016) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 1008913531129298998) (lf 846777892800528440) (lf 5570453523)) (node (lf 7852204069) (lf 6863008545114027376684) (lf 7852204069) (lf 7852204069)) (node (lf 9224371956382669815962) (lf 945849386612178986) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548160517701820) (lf 76973598965772) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33537051025429) (lf 6715389541134645952528) (lf 1044956067614490716) (lf 33537051025429)) (node (lf 9224227824150620029082) (lf 1008906378532159542) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925315) (lf 1062954528037240892) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 7231952420594004721684) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3277149) (lf 945863679390810148) (lf 13221601413)) (node (lf 15503646895) (lf 1116992771199516696) (lf 15503646895) (lf 15503646895)) (node (lf 12175328519692063694914) (lf 945830694914506760) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1135037413930598572) (lf 7453151213295266594824) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 86321394720901) (lf 107214061027352) (lf 882808885621522480) (lf 86321394720901)) (node (lf 103915460059277) (lf 6420241649148895789096) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916693) (lf 1004423673115541524) (lf 14295916693) (lf 14295916693)) (node (lf 16712130793) (lf 909801899304763400) (lf 16712130793) (lf 16712130793))) (node (node (lf 5704458261) (lf 14228676692) (lf 990893080876646456) (lf 5704458261)) (node (lf 12416639127) (lf 963864884029227052) (lf 12416639127) (lf 12416639127)) (node (lf 12839492374438441811996) (lf 122609103093808) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2056431) (lf 8560172032700990390284) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730843) (lf 100065222246416) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107757) (lf 123157785346106) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 122608700784708) (lf 15906676933) (lf 15906676933)) (node (lf 3309867) (lf 8560172037099036901396) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3178857) (lf 115456506216484) (lf 1630343)) (node (lf 57728186064937) (lf 981901273039798296) (lf 57728186064937) (lf 57728186064937)) (node (lf 12322920488879339913230) (lf 105012756086796) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1941737) (lf 1062924286098178056) (lf 1941737) (lf 1941737))) (node (node (lf 9731956875) (lf 107212853280796) (lf 1062958370958917680) (lf 9731956875)) (node (lf 131403384971407) (lf 819747495990444072) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134423) (lf 122607894986788) (lf 14430134423) (lf 14430134423)) (node (lf 16980599019) (lf 8117234002149041668108) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838659603) (lf 1135026965952036954) (lf 8707908141265799938108) (lf 5838659603)) (node (lf 466969) (lf 9298086849239174463532) (lf 466969) (lf 466969)) (node (lf 1826911) (lf 1004411580500721714) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 846758097832935444) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615890572) (lf 136349106503696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564847) (lf 1135023662652096584) (lf 1564847) (lf 1564847)) (node (lf 66527500755017) (lf 1004423676739420234) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506487) (lf 990873289667346452) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 120952453464100) (lf 155659)) (node (lf 1564815) (lf 1008892084880637976) (lf 1564815) (lf 1564815)) (node (lf 125908377182341) (lf 123159932829786) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742763) (lf 122610311397468) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 3219847) (lf 7305757423382114566186) (lf 1138699)) (node (lf 129205167055019) (lf 95667980976156) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020455122562727954) (lf 1044957718492545036) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389566549) (lf 6789203534629336137736) (lf 8389566549) (lf 8389566549))) (node (node (lf 9731956877) (lf 1135014320024813612) (lf 882803391284674610) (lf 9731956877)) (node (lf 3825623077) (lf 9150593959243499175976) (lf 3825623077) (lf 3825623077)) (node (lf 121510733439179) (lf 129755190755364) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 7305676342096147333132) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107389979) (lf 8264843985735028801552) (lf 945864781184254022) (lf 6107389979)) (node (lf 103916399648939) (lf 138550143057966) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 1062950674377728056) (lf 876645) (lf 876645)) (node (lf 3375377) (lf 1044916484390125588) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 1044936275599491108) (lf 2483101701)) (node (lf 303139) (lf 954857684640038936) (lf 303139) (lf 303139)) (node (lf 1035945575865442498) (lf 1004396184519131144) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788191944845590572) (lf 8117197971152999383048) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7453250302387237781643) (lf 878296495001272336) (lf 1044932977064558640) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 1116978477548503068) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995625029) (lf 1004406080929234964) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 8117414143935113560072) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 13087752250) (lf 8560172056890246201400) (lf 14161191059)) (node (lf 7852236821) (lf 7822239236948668891180) (lf 7852236821) (lf 7852236821)) (node (lf 53332555816989) (lf 1062942977796333610) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 7231952416195958210572) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 7600833256674315042832) (lf 51129237020685) (lf 51129237020685)) (node (lf 499771) (lf 117659958689846) (lf 499771) (lf 499771)) (node (lf 7315726437) (lf 1004411581708681284) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 828743703081713684) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 107759924707364) (lf 1006706695)) (node (lf 126456052433064) (lf 116553870278680) (lf 126456052433064) (lf 126456052433064)) (node (lf 99740291233317385788735498) (lf 1044957718224109576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958123) (lf 8707529810309797806088) (lf 1958123) (lf 1958123))) (node (node (lf 6346382602072256233604) (lf 1597464) (lf 990895278289027120) (lf 6346382602072256233604)) (node (lf 103365704237196) (lf 94569274638376) (lf 103365704237196) (lf 103365704237196)) (node (lf 14832804037) (lf 1062972117538930708) (lf 14832804037) (lf 14832804037)) (node (lf 141303956185273) (lf 990866692597579784) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108525670533) (lf 15033172003) (lf 7305793462074738245692) (lf 117108525670533)) (node (lf 16577388695) (lf 113261241024556) (lf 16577388695) (lf 16577388695)) (node (lf 139103053766869) (lf 122610311200816) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023647) (lf 8707754992490189996044) (lf 2023647) (lf 2023647))) (node (node (lf 103914654638221) (lf 9664266256) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399599773) (lf 9298167921729048674362) (lf 103916399599773) (lf 103916399599773)) (node (lf 7986815079) (lf 945864779774967878) (lf 7986815079) (lf 7986815079)) (node (lf 3359023) (lf 8117459186528457113620) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 1062977062656868388) (lf 22541666230281)) (node (lf 12416524425) (lf 6862945485923151052828) (lf 12416524425) (lf 12416524425)) (node (lf 13893197967) (lf 1004403881369075724) (lf 13893197967) (lf 13893197967)) (node (lf 1990771) (lf 7231889363602151653384) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 1116999920441557020) (lf 111058459639856) (lf 11745222795)) (node (lf 3288719377) (lf 102265856147496) (lf 3288719377) (lf 3288719377)) (node (lf 135804116164807) (lf 107758515421220) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315707) (lf 76969035464716) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 702640708586242064) (lf 8117459212916736180292) (lf 12282159239)) (node (lf 3825541145) (lf 9298122878036193493036) (lf 3825541145) (lf 3825541145)) (node (lf 778319) (lf 990889780932476978) (lf 778319) (lf 778319)) (node (lf 2105569) (lf 945837291111481364) (lf 2105569) (lf 2105569))) (node (node (lf 221207) (lf 8043735258429244735504) (lf 221207) (lf 221207)) (node (lf 1441184869865881632) (lf 1135030259721961544) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 13282196222757368004648) (lf 1062972121162809418) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440955) (lf 801734195516096548) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 828760191729549348) (lf 1204357)) (node (lf 2214830097) (lf 92363808899096) (lf 2214830097) (lf 2214830097)) (node (lf 1026937276495052932) (lf 138555109113976) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040960235) (lf 127558315049064) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 3441021) (lf 8560172049193664806954) (lf 2885804043)) (node (lf 1053944578930204810) (lf 8264925057125391384604) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 118211795902611) (lf 105013292859412) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147495) (lf 801715508247674888) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 963877534318641198) (lf 8560280139982768406578) (lf 10805715085)) (node (lf 7852236851) (lf 783720897994670124) (lf 7852236851) (lf 7852236851)) (node (lf 138003407855819) (lf 14966226980) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653533) (lf 801717702841729036) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698127515) (lf 6420223621556246741008) (lf 1062958371496099910) (lf 14698127515)) (node (lf 138001394393259) (lf 8265105211006091182126) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 882808887433527356) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 7231925398996240449556) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3277139) (lf 891816085010481188) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 1135001672419213336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 1004400582565707784) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639378441399468076) (lf 666607514057605128) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 9887580933094851559428) (lf 13087408144) (lf 882806686598234160) (lf 9887580933094851559428)) (node (lf 33538393350157) (lf 117658213859356) (lf 33538393350157) (lf 33538393350157)) (node (lf 46734814781461) (lf 891794096455729172) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440295481) (lf 7748515291257270468616) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14161240211) (lf 589891) (lf 8707755016679445807160) (lf 14161240211)) (node (lf 11363716799950965997588) (lf 9297978762848117375020) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 68725987057749) (lf 97862910623792) (lf 68725987057749) (lf 68725987057749)) (node (lf 974959) (lf 828739305035202572) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 8264916043329066860560) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124077) (lf 138550679928886) (lf 4094124077) (lf 4094124077)) (node (lf 7852630117) (lf 1004418178778546244) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 7748479269057321205780) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 945866977925742628) (lf 9597689991)) (node (lf 1384489) (lf 138546787188760) (lf 1384489) (lf 1384489)) (node (lf 981897982089117834) (lf 122604674252808) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 801715503818375176) (lf 16040943823) (lf 16040943823))) (node (node (lf 774704907278172292) (lf 123158389325848) (lf 891820483057057840) (lf 774704907278172292)) (node (lf 129754989961356) (lf 8264916056523206393896) (lf 129754989961356) (lf 129754989961356)) (node (lf 990909030104334484) (lf 105014769303588) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056315) (lf 666609713080860684) (lf 2056315) (lf 2056315))) (node (node (lf 116558232961156) (lf 16913031292) (lf 882808888842813500) (lf 116558232961156)) (node (lf 3825655833) (lf 123156845821996) (lf 3825655833) (lf 3825655833)) (node (lf 123709890928797) (lf 7785406512) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445859000902036996286) (lf 945832895347048460) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 1008885487811231760) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916332482716) (lf 14630469704) (lf 103916332482716) (lf 103916332482716)) (node (lf 15638257863) (lf 1004423676470984774) (lf 15638257863) (lf 15638257863)) (node (lf 3244337) (lf 7748542319452104507412) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 846770192460939306) (lf 79790579942186610048679940)) (node (lf 127555698237576) (lf 6420241642551826022428) (lf 127555698237576) (lf 127555698237576)) (node (lf 8781650092016033906830) (lf 882782499154460684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 765686711228645384) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 927848736896958504) (lf 1044956066809086000) (lf 13892968591)) (node (lf 11215841098488869093392) (lf 963862685005971496) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711868629) (lf 122608834625572) (lf 16711868629) (lf 16711868629)) (node (lf 9298289549712696230074) (lf 882782497342259212) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13745439023113) (lf 9663873040) (lf 8560235113882099269700) (lf 13745439023113)) (node (lf 136901614297257) (lf 9298276000423524368428) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827023) (lf 105015306780722) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 81371645378580) (lf 3219847) (lf 3219847))) (node (node (lf 1319067) (lf 8043744265628499492880) (lf 1319067) (lf 1319067)) (node (lf 1441222253261226016) (lf 119860592590926) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 13282196222757233557544) (lf 1004423677276291154) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3408193) (lf 891806189405683748) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 909824986230177828) (lf 1597575)) (node (lf 270361) (lf 1008898681950502936) (lf 270361) (lf 270361)) (node (lf 56630687899719) (lf 630578720997998600) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943819) (lf 630578717038575624) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3408255) (lf 909820591002435626) (lf 10403029131)) (node (lf 33538393350187) (lf 100066027552796) (lf 33538393350187) (lf 33538393350187)) (node (lf 120410953375891) (lf 1004396185324437524) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 7453313342881852227592) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 878304194132918326) (lf 7305757431078695960632) (lf 3422724115)) (node (lf 4094107685) (lf 7895990184446622285868) (lf 4094107685) (lf 4094107685)) (node (lf 9224371956933029675210) (lf 860288695306485802) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606910172) (lf 891789696731316236) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698111115) (lf 7822176171160722800656) (lf 8560280157574954451026) (lf 14698111115)) (node (lf 138001260109979) (lf 9298276001523035996206) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 1004418178241675324) (lf 1925351) (lf 1925351)) (node (lf 3490073) (lf 8560090972305744085012) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 1044938474622779428) (lf 9463472261)) (node (lf 12282306695) (lf 1008901980485435416) (lf 12282306695) (lf 12282306695)) (node (lf 57729259970569) (lf 882780300131205128) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484325) (lf 6789068426640514777096) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652997286160605188) (lf 1116999919636250640) (lf 990893079265738800) (lf 9887652997286160605188)) (node (lf 59927477723173) (lf 138548935098396) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672045589) (lf 1004413777510744084) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515448) (lf 882780301540491272) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1677893651) (lf 123158389325896) (lf 8117513249515194957880) (lf 1677893651)) (node (lf 1396180759429439510) (lf 8264979109117012951084) (lf 1396180759429439510) (lf 1396180759429439510)) (node (lf 12839492374438441861204) (lf 107758515421232) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105583) (lf 8560136003903971360780) (lf 2105583) (lf 2105583))) (node (node (lf 103914386186389) (lf 95667175669776) (lf 103914386186389) (lf 103914386186389)) (node (lf 499757) (lf 1008908577555415098) (lf 499757) (lf 499757)) (node (lf 7852564517) (lf 1044942872669577284) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 846758101591228436) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1171591) (lf 3228003) (lf 111058459639844) (lf 1171591)) (node (lf 31338833158153) (lf 14630469656) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 76972189581324) (lf 1695823) (lf 1695823)) (node (lf 16040960233) (lf 891787497707962376) (lf 16040960233) (lf 16040960233))) (node (node (lf 5301739535) (lf 783712100156727324) (lf 1062957271447273520) (lf 5301739535)) (node (lf 1360147563827027982) (lf 95668786282536) (lf 1360147563827027982) (lf 1360147563827027982)) (node (lf 12618104422856248672278) (lf 6375735332) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 6936642381429482881036) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910035) (lf 1117010368419266646) (lf 8707755018878469062716) (lf 1677910035)) (node (lf 8120639543) (lf 7896134299634698403884) (lf 8120639543) (lf 8120639543)) (node (lf 1008927827197329564) (lf 1004406082942500914) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056893) (lf 765693303332306964) (lf 1056893) (lf 1056893))) (node (node (lf 8117288054694580748428) (lf 116557896908816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1135011022429847708) (lf 1008919572671742024) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16577781959) (lf 122608835002438) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 8117513229723985657876) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92918464454791) (lf 3309941) (lf 1044928579018031146) (lf 92918464454791)) (node (lf 90068884532266470469812234) (lf 94568469331996) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1843345) (lf 1004411577950584844) (lf 1843345) (lf 1843345)) (node (lf 16309182643) (lf 882780298319101960) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175854093) (lf 878297596391964716) (lf 127551134302256) (lf 26939175854093)) (node (lf 102816619585683) (lf 1134999473396187176) (lf 102816619585683) (lf 102816619585683)) (node (lf 15034138836) (lf 115455096930340) (lf 15034138836) (lf 15034138836)) (node (lf 68727329366109) (lf 990868890009763852) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330320810210796666888) (lf 1116971880478343184) (lf 990899677946413124) (lf 10330320810210796666888)) (node (lf 136351858475176) (lf 927837185985019950) (lf 136351858475176) (lf 136351858475176)) (node (lf 12987084341976450695200) (lf 1004406083345154104) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3318163) (lf 801722100888240148) (lf 3318163) (lf 3318163))) (node (node (lf 1826977) (lf 8265123208911926280208) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 119860995244116) (lf 680003) (lf 680003)) (node (lf 15638241449) (lf 1062964968028889170) (lf 15638241449) (lf 15638241449)) (node (lf 3522881) (lf 93466273333284) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 108856349163556) (lf 548869)) (node (lf 1237135) (lf 783712100156669976) (lf 1237135) (lf 1237135)) (node (lf 11953940559313576148996) (lf 123159664394326) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449976939) (lf 1044957723861254236) (lf 7449976939) (lf 7449976939))) (node (node (lf 92368171745412) (lf 3506553) (lf 8560118005998136262698) (lf 92368171745412)) (node (lf 129205167038635) (lf 9297933718055750565916) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438020456222141603906) (lf 990868890211549196) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389599349) (lf 1044909887320358920) (lf 8389599349) (lf 8389599349))) (node (node (lf 10035244966473436872716) (lf 927848737165393964) (lf 7305757427780161077298) (lf 10035244966473436872716)) (node (lf 133053390676114) (lf 123156577386536) (lf 133053390676114) (lf 133053390676114)) (node (lf 1794139) (lf 127556167467044) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 6789167508031340363788) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 85771570872336) (lf 909835984165224518) (lf 1269787)) (node (lf 11584825526706189451290) (lf 117659421818926) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 2105569) (lf 1004413779926663224) (lf 2105569) (lf 2105569)) (node (lf 3244301) (lf 909808493555744788) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3359055) (lf 882806686598234148) (lf 1089541)) (node (lf 10805813393) (lf 94562832187416) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821732469624815622) (lf 105012487553032) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 7231754255613330292744) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 107212047581200) (lf 882803388063301680) (lf 11476885643)) (node (lf 59926403964965) (lf 10469572636) (lf 59926403964965) (lf 59926403964965)) (node (lf 8929206032956583854226) (lf 1004400583371014164) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880247) (lf 7231970428395444469768) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 1116999922186387510) (lf 7305793459875714990136) (lf 10134659219)) (node (lf 7852204053) (lf 819749695013699628) (lf 7852204053) (lf 7852204053)) (node (lf 1810525) (lf 990885382885965866) (lf 1810525) (lf 1810525)) (node (lf 1153060608667254972) (lf 6936777489418304241676) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 51129237069837) (lf 6862963493724590800912) (lf 1062970466124005468) (lf 51129237069837)) (node (lf 9224227824150619963546) (lf 1116992771199664182) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 1062952873400983612) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 7748461254658811691028) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3293533) (lf 990899676335603748) (lf 13221666949)) (node (lf 15503581319) (lf 102259413696536) (lf 15503581319) (lf 15503581319)) (node (lf 12175256455500754599946) (lf 1004418174752014344) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 7748299118475156291592) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 107214597963800) (lf 891816085010481200) (lf 95117487743109)) (node (lf 130304812884139) (lf 6715389554328785485864) (lf 130304812884139) (lf 130304812884139)) (node (lf 121510330785989) (lf 1044916484390510612) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905775456441) (lf 8117513223126915891208) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5704491029) (lf 14362894422) (lf 8707908139066776682552) (lf 5704491029)) (node (lf 16577405111) (lf 1008900880974020652) (lf 16577405111) (lf 16577405111)) (node (lf 123709890978005) (lf 115455096930352) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056415) (lf 8707745985290935238668) (lf 2056415) (lf 2056415))) (node (node (lf 88521223348365) (lf 102264245534736) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389107741) (lf 136351925076026) (lf 8389107741) (lf 8389107741)) (node (lf 129757943210180) (lf 909835982755938374) (lf 129757943210180) (lf 129757943210180)) (node (lf 3326251) (lf 882786898610257940) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3211625) (lf 1044956066809085988) (lf 1122313)) (node (lf 57727649128457) (lf 1008922871206674456) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644899552838074382) (lf 76972189679628) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2105581) (lf 74774575611912) (lf 2105581) (lf 2105581))) (node (node (lf 9731956871) (lf 13087506460) (lf 108859436351536) (lf 9731956871)) (node (lf 1071961176664260750) (lf 100066832859176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577650887) (lf 105015977410596) (lf 16577650887) (lf 16577650887)) (node (lf 16980599003) (lf 8707529812508821061644) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 1117015865977405536) (lf 1044938475428446268) (lf 5838921751)) (node (lf 991289) (lf 8265096202707324796972) (lf 991289) (lf 991289)) (node (lf 794719) (lf 909832140035276850) (lf 794719) (lf 794719)) (node (lf 2105597) (lf 882786895388770324) (lf 2105597) (lf 2105597))) (node (node (lf 270363) (lf 138548129792016) (lf 270363) (lf 270363)) (node (lf 4094107697) (lf 1008923970718318664) (lf 4094107697) (lf 4094107697)) (node (lf 66527500738633) (lf 1044946171204460618) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522871) (lf 1044916485195890708) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 127550328537124) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 774711497837576216) (lf 1826959) (lf 1826959)) (node (lf 125358554259650) (lf 138553095848026) (lf 125358554259650) (lf 125358554259650)) (node (lf 7449960523) (lf 1062977062656868447) (lf 7449960523) (lf 7449960523))) (node (node (lf 1006739467) (lf 3375485) (lf 8560136020396645777450) (lf 1006739467)) (node (lf 837765199746654346) (lf 7600842270470639566876) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 102158438020456222074355730) (lf 1062926485121916940) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676557187077582389332) (lf 6936777487219280986120) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956873) (lf 878301994572759086) (lf 891810590539431986) (lf 9731956873)) (node (lf 7852204083) (lf 9298167911833444024360) (lf 7852204083) (lf 7852204083)) (node (lf 138003542139091) (lf 129749620613156) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 8560054939110678544396) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361555) (lf 9150287701274697891856) (lf 990900777458040902) (lf 10537361555)) (node (lf 103916399648923) (lf 8265069182209072152622) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 1062972119954849848) (lf 876647) (lf 876647)) (node (lf 3440913) (lf 1062930883168043028) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 1062950674377408548) (lf 4630585349)) (node (lf 352291) (lf 963864884028997656) (lf 352291) (lf 352291)) (node (lf 963883583311200390) (lf 105012487651336) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639370194860933164) (lf 8559919828922833928200) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1155085) (lf 878297594512916496) (lf 1062947375842476080) (lf 1155085)) (node (lf 33538393350181) (lf 1134992876326420508) (lf 33538393350181) (lf 33538393350181)) (node (lf 64327672045651) (lf 882786897200971796) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 8560136001704948105224) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 1008913531397734458) (lf 8707746009480191049784) (lf 12013723795)) (node (lf 7852040213) (lf 7896026213243641315372) (lf 7852040213) (lf 7852040213)) (node (lf 68725718605909) (lf 1062972119015325738) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007735) (lf 7305739392490930634764) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569877) (lf 7822194185559232315408) (lf 51131384569877) (lf 51131384569877)) (node (lf 4094124077) (lf 119858981978166) (lf 4094124077) (lf 4094124077)) (node (lf 7852597349) (lf 909834883244310596) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 7231970434992514236436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 1044943972181000228) (lf 1543577607)) (node (lf 126455515512966) (lf 119852807815192) (lf 126455515512966) (lf 126455515512966)) (node (lf 129207314800843) (lf 1062924286098661384) (lf 129207314800843) (lf 129207314800843)) (node (lf 1958119) (lf 666607519426314248) (lf 1958119) (lf 1958119))) (node (node (lf 702640716170477700) (lf 113262784528408) (lf 1044938474622779440) (lf 702640716170477700)) (node (lf 129754989961386) (lf 7600833269868454576168) (lf 129754989961386) (lf 129754989961386)) (node (lf 14832803989) (lf 105013293514772) (lf 14832803989) (lf 14832803989)) (node (lf 17249018041) (lf 8707908112678497615880) (lf 17249018041) (lf 17249018041))) (node (node (lf 85771907383428) (lf 15033172035) (lf 8117450201319434911804) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 116559775957036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733455517) (lf 127550328922160) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023615) (lf 891789699818504204) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682637) (lf 954842291477479440) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100906021037) (lf 13825065032) (lf 139100906021037) (lf 139100906021037)) (node (lf 7047274567) (lf 1004418178912763974) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 8560181044298291658772) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133852274697) (lf 3260781) (lf 127551134302244) (lf 40133852274697)) (node (lf 15637881001) (lf 756690504137375772) (lf 15637881001) (lf 15637881001)) (node (lf 16040714439) (lf 860290892316508172) (lf 16040714439) (lf 16040714439)) (node (lf 7852679251) (lf 7305676339897124077576) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706443) (lf 1135014318951071772) (lf 990907372917112880) (lf 13892706443)) (node (lf 3288703017) (lf 8264979106917989695528) (lf 3288703017) (lf 3288703017)) (node (lf 135804116066455) (lf 122608700391460) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 801717702841630732) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 756683904919994384) (lf 8707755023276515573828) (lf 14429642887)) (node (lf 8120639529) (lf 8265123224305089069100) (lf 8120639529) (lf 8120639529)) (node (lf 1843423) (lf 1004423675128807474) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 990873288056274964) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 8265096187314162008080) (lf 221199) (lf 221199)) (node (lf 1441222253529727024) (lf 1135043453861691464) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 13282128667113555558440) (lf 111063493148746) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506491) (lf 828755793682972708) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 846774590507466788) (lf 1597573)) (node (lf 270365) (lf 11274616856) (lf 270365) (lf 270365)) (node (lf 1026937276495052932) (lf 8265105228598277226574) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846266603) (lf 129755190820972) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885902347) (lf 3539325) (lf 8560181056392919564330) (lf 2885902347)) (node (lf 1053944579064422538) (lf 9150368772665060474908) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605361361107) (lf 81370236092436) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147479) (lf 6936804508817045258248) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 1008913530592428078) (lf 1044932977870307378) (lf 10805715081)) (node (lf 3422855189) (lf 95669054717996) (lf 3422855189) (lf 3422855189)) (node (lf 120410684874907) (lf 105014769352746) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653501) (lf 828739301008605196) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550627475) (lf 6715371526736136437776) (lf 945866980207509578) (lf 12550627475)) (node (lf 138001394393243) (lf 8265123225404600696878) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925349) (lf 1004410481660166204) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 7305712375291212873748) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 909830483788398628) (lf 2483200005)) (node (lf 12282355881) (lf 837765192095219736) (lf 12282355881) (lf 12282355881)) (node (lf 57729259987013) (lf 860288693024784392) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484331) (lf 6272559592575707807752) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887652990688889487364) (lf 927848735286345744) (lf 891813885987192880) (lf 9887652990688889487364)) (node (lf 59927477755949) (lf 119857237147676) (lf 59927477755949) (lf 59927477755949)) (node (lf 64327135158293) (lf 1004411578487455764) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926621122665) (lf 8117450172732132589576) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161436819) (lf 1597512) (lf 891813889074315320) (lf 14161436819)) (node (lf 1396146674501828630) (lf 837764093523214380) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 53332555767837) (lf 105015708942384) (lf 53332555767837) (lf 53332555767837)) (node (lf 14093889000144529899614) (lf 7231970430594467725324) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 85837127663781805736280076) (lf 9150359758868735950864) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124061) (lf 9150539923744552026166) (lf 4094124061) (lf 4094124061)) (node (lf 7315693637) (lf 990899676537126980) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 8117414150532183326740) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 990902974870536228) (lf 10134560903)) (node (lf 31339370061861) (lf 13825064984) (lf 31339370061861) (lf 31339370061861)) (node (lf 1053955576127045770) (lf 666609717040283660) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 828737101985251336) (lf 16040943791) (lf 16040943791))) (node (node (lf 774704907479523460) (lf 136352529055768) (lf 945863679390810160) (lf 774704907479523460)) (node (lf 1433647) (lf 9150359772062875484200) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 93464864047140) (lf 1761367) (lf 1761367)) (node (lf 8389615731) (lf 6272559594774731063308) (lf 8389615731) (lf 8389615731))) (node (node (lf 954848892909928580) (lf 1008919579315667022) (lf 7748524327043827548220) (lf 954848892909928580)) (node (lf 8120639543) (lf 136350985551916) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218653) (lf 14966226992) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105473) (lf 990868891620835340) (lf 2105473) (lf 2105473))) (node (node (lf 121508719730837) (lf 1116971880478736400) (lf 121508719730837) (lf 121508719730837)) (node (lf 138551150198956) (lf 15033172040) (lf 138551150198956) (lf 138551150198956)) (node (lf 1908967) (lf 1044957722384859206) (lf 1908967) (lf 1908967)) (node (lf 3309873) (lf 8117477200926966628372) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 882798990016774186) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 6715389547731715719196) (lf 1400875) (lf 1400875)) (node (lf 1843407) (lf 1004410478438940684) (lf 1843407) (lf 1843407)) (node (lf 16577880243) (lf 801715503818473480) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 963877533915988008) (lf 1062970465587003440) (lf 7600842263877932630150)) (node (lf 1466419) (lf 981877083783888936) (lf 1466419) (lf 1466419)) (node (lf 16711950551) (lf 111063492804644) (lf 16711950551) (lf 16711950551)) (node (lf 2072701) (lf 891789696731217932) (lf 2072701) (lf 2072701))) (node (node (lf 18143619751945) (lf 954842291477086224) (lf 945863681672626244) (lf 18143619751945)) (node (lf 12416630952) (lf 8043618181331607306286) (lf 12416630952) (lf 12416630952)) (node (lf 1843297) (lf 97864320278578) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 6936741465019331723284) (lf 3227907) (lf 3227907))) (node (node (lf 1319063) (lf 8265105194513416765456) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 123159127523406) (lf 565315) (lf 565315)) (node (lf 16712016103) (lf 1044950575089516626) (lf 16712016103) (lf 16712016103)) (node (lf 3440961) (lf 945849385739436068) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3244363) (lf 1044932977064558628) (lf 1204363)) (node (lf 6509830169) (lf 1116985074618007576) (lf 6509830169) (lf 6509830169)) (node (lf 47833655336967) (lf 1004379691844468744) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040943787) (lf 6272523563778688778248) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3441023) (lf 8707908131370195288106) (lf 11476770955)) (node (lf 26941055131661) (lf 837755297430192156) (lf 26941055131661) (lf 26941055131661)) (node (lf 133605092909203) (lf 81370236190740) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 8117396129536604045320) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 12214255651) (lf 8117414170323392626744) (lf 5570207763)) (node (lf 4094107669) (lf 8264925065921484406828) (lf 4094107669) (lf 4094107669)) (node (lf 8191345281055680184474) (lf 1004403883382341674) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606910140) (lf 990868890009862156) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698373275) (lf 8264898028930557345808) (lf 990907374527807570) (lf 14698373275)) (node (lf 138001260044443) (lf 102266795671606) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 990895278490615868) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 8707664924895688933396) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3178845) (lf 1062952873400696868) (lf 10000343173)) (node (lf 15503646889) (lf 1116988373152940056) (lf 15503646889) (lf 15503646889)) (node (lf 1477237857281687560) (lf 1004410478170505224) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15906676909) (lf 6936642379230459625480) (lf 15906676909) (lf 15906676909))) (node (node (lf 86321394720907) (lf 1135014318145765392) (lf 1044936275599491120) (lf 86321394720907)) (node (lf 59926403915789) (lf 7896134290838605381660) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 945837291984273428) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543863466164280) (lf 7748524298456525225992) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1946361877) (lf 138551552344136) (lf 945857084602859576) (lf 1946361877)) (node (lf 12416639155) (lf 11543314476) (lf 12416639155) (lf 12416639155)) (node (lf 12839366271999406669852) (lf 122608700391472) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105567) (lf 8707709956493916209164) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230805) (lf 7822203192758487072784) (lf 121506572230805) (lf 121506572230805)) (node (lf 499741) (lf 1116994970222919738) (lf 499741) (lf 499741)) (node (lf 6778560549) (lf 1044957722250641476) (lf 6778560549) (lf 6778560549)) (node (lf 3424553) (lf 7305793440084505690132) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355835527) (lf 3260771) (lf 990907372917112868) (lf 13355835527)) (node (lf 57728185999397) (lf 15033171992) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028197556295) (lf 122604942032908) (lf 61028197556295) (lf 61028197556295)) (node (lf 1958125) (lf 909801896485879816) (lf 1958125) (lf 1958125))) (node (node (lf 5301723147) (lf 783712101566103580) (lf 107759924707376) (lf 5301723147)) (node (lf 1360147563759878158) (lf 7822203205952626606120) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 12618104422856248573974) (lf 105015306240036) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255266907) (lf 7305577262904345001996) (lf 8255266907) (lf 8255266907))) (node (node (lf 1677910023) (lf 1135024766928781398) (lf 891816088097570876) (lf 1677910023)) (node (lf 31339772715033) (lf 8043708252224643252268) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135030266232520860) (lf 882810542271004722) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034785) (lf 81367081975828) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615939732) (lf 117657408552976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138551150084252) (lf 963886874261880904) (lf 138551150084252) (lf 138551150084252)) (node (lf 2023655) (lf 945866978798223434) (lf 2023655) (lf 2023655)) (node (lf 3359031) (lf 8560235087493820203028) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 1062942977795948586) (lf 92918464454789)) (node (lf 102816082665643) (lf 7822194192156302082076) (lf 102816082665643) (lf 102816082665643)) (node (lf 15034073232) (lf 909804096918732812) (lf 15034073232) (lf 15034073232)) (node (lf 1126035163082014898) (lf 891787497708060680) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 26939175854089) (lf 878301994438541356) (lf 129750157590576) (lf 26939175854089)) (node (lf 133603213631667) (lf 113260972589096) (lf 133603213631667) (lf 133603213631667)) (node (lf 136354475983060) (lf 122609640030244) (lf 136354475983060) (lf 136354475983060)) (node (lf 68727329366077) (lf 1044912086343516172) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10330428900450345598996) (lf 1134986279256260624) (lf 8707908145663846449220) (lf 10330428900450345598996)) (node (lf 136351858475176) (lf 1008901980485648430) (lf 136351858475176) (lf 136351858475176)) (node (lf 1585337444088922144) (lf 882810542673657912) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3211529) (lf 828743699055116308) (lf 3211529) (lf 3211529))) (node (node (lf 1269911) (lf 9298140877041540218896) (lf 1269911) (lf 1269911)) (node (lf 1614019) (lf 123159530176596) (lf 1614019) (lf 1614019)) (node (lf 136904835899561) (lf 1062972121699680338) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 97859890708516) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p38459 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ca97ec03908111efe44287bea5f7011c0a7483d90aa20f23f1c8850fc54be602e8210a5ef194c33552f584fe0e82979c06d1cf14bc60c981daa5df133c0a952ed8bbe175c36944178b8a105a975c6370c7a16a221ac0650bc210d2974c0f101da0092204c3f708114b9e2d0801d049d4b962b387630af54aa67c590cd03563c7a572d2a9142a0d6c57252a986da4aa2971c6e70aa21c82252c40509494b860728210a5bf170430147a78ffe1e9a964c22525914b7637483a2a55f4abc8228f670962411a2bfc5670afd4b6e2eb8602a5b3193c32685a8a5af213c441c88511054b561b78a1386e20d7450952d39fca45f425a919e948b1cec3a1871c894b19f42524a1f948a287a968c7670c821c7a967ccd31c0612d46e252cda1be3e4425a90f2894b04dc25252cb8ece494495c85a8a593159c3b1857b24b60fca575c4030c4a16a21d2c3e10749020602c80808f8f1fc43e34a4586da0d6c5754a1f948a0d6450f52c7825a129a962c017003a0202961d2b925794b0600d8080a57f15cc2b784fea57b016412852bb8ae215cc25052b98bbe176c3aa52b784fe0e8a95ac2b705823bb2959c405025a1292958c6e907494abe9578f6d095a3dba957c4bb096a417a956cabb07622f1a928c76724a14aae20284a4a5530d6452052a790d21e064248780a54b00fc04352a38802175421852a18bae093294fc0db05b90e9e1f083a6a53b0f8437483a6a537064c0f052998c4a02ac14a52978eb21a1c3835295a52a3c4478482a11e7d3c468d6829d1e214a567828f1905563c8a32cc5b10be1195e32c86570b5109f6117809104f94a4e4e68aa701622cfa944c2ad25114a4621e85b108111f16156809107f6184c3e2928ca51f00d4945528d845e026413e528b8b6e102a944c5b70c1a0fdc1178091006a09f43e0840a90132124404479590161fc43ca52879d8e3b342598eb6a50b16742cf86f4a507165c2cc86f4a3bf17848ef5281828e06d293fc5c10bae035a93ec75d07e11c9e06480c30e4e0174012527b8b6a1bfc319527981ae1d943aa5277880215d42b984348d9b1b1c3668754a4eb026413d47d991161f628c1d2750b7a16e48c15275a09616d48265273826e12a23bfc77f100549c60178406a4df0cfc8ef526d81421152935c19503221152934c57323d200940c782108f9b226c3e65267909a499644987a081af1b9437185a881a7034c00980d6a4c7028422b52618dce1544391525f8142116292ec6eb092e148292dc7fb10a721544295259844a0fd292bc04323fa009292ac6e1031a0e22929c3e10de249463268754a49f15c41f086f30ea9104e023841283cb19f409b830483c7078c0fa81e4a49b01dc925c7b70eff22343bf52498226033a923c6e90ea949163b3871ca48721b43dc52419072226c3cb523f84c208d291ec6fd0c6548ee3b88800a473096c14d8234a46f166c2ca8430a46b164c435888b10b148ce305862ea4631834156862ea45f03340dd81c7042148b61c98210a457101c914c633244b2014436c87f10d91f0691287c0a44f1ab40b8834e9037206c912c88b1001488e40d888b0f69488601080130825487e00c8013243b044c041521b8b7600e425f840aa433198c32e8754a42f19ec3798306a42b058c34b921383061b04908c79d10aa221a907c7df113622020acc6e70a41054e0ac801502a5022e04582b3056238c2045ce1d05723992044c08b00220222906c6c50d961d52902c4032409482e2eb826f0c6b0d14318c06104a1163631a858d0c6148268fe814ea40f182c31952058c4a02ac22b52038b1e17ba8fec129024e0842173c3e505cd46ce2ba865b08e91c9e0dd81c70186084409391b28e4b1c9439c8726a367033c01281bb038e46ca003c007000647f2409c84910252036445881a8ee31dc4406520191161f0241ac80f10391de63bc88348003001c00088678b9e10923bac77510cd203e3ba880ea3ff0ffc2688410a3fb182c22451fb903e21fc41947c588921df43e251f98c6647de40d888b10d547ce1ff85c30825208e017802d0052009c8f991f11de91df63be8822a3eb134420ac3ff082947ce77a85c31dfd47c61ff84128f8721fc3e151ef825a13140ab51ed90a21e4643b8790a3d7089c06281dca3d305ac0b78024a3cf05b40b48024a3cb15c407580e7004a1264290851f0c42115a8f1c6e7032a14828f0c0db05da04228efc06504a147763f4889b111d476e0958304a3b301f403f8024a3af0d9c1a98365148947568e98f05057e41fa8e9c2b305620a6c78851d19dda40441568feaa39f0b8414751cda0e2404c15c8f02a3970afc1598f24a39307dc0ff81e0a38f06440ca8458a38b00742d08252a38707e410081e0a38312e4256913ea3770cfc1bd4235845a08d2880c59f05fe094a80ac30b202a4402793cf271de60c647a05015a3764104186910886174054190830b063a408a8dcd1b906420c7480951bf9296120c4a351bd8e821ce40c983a4a3770c3c1929016a14b400c18c90a4a203440480ad1bb062a0cac80a51bba0620c4488151b9a0020cac8615101a04a440418c9124a36f0d941b388d6a36b01748d9c061042146c60218156a35f46bc8d88029005a3b528d8d1af1c6a00cc70d51af805600c401b8e1ca35b0b0415b82ab1e0946ae15582b7057a3faa8d4c22507e1) (ReplayFast.packedGroup 6 0x1e6c0bd40ff8f461e7c3cd877b01fe05ea9f2c06f03054f8e3118294a7c304fc10981b4a7bf1e743f253dd86323a2a9edcc110a722aea9ecc03f010520ae4158850a7af0be492a53d582560c0296ad30d25aa1c1a5c8c0dd01b62e429e9c4a909a94e6e0b1806f083603740c18797104e20e49cd8464a5eb1d6c97a53d1880a100c28f53cf8d360cea9b6c01b029d4c7e34681471fc920be98f81b290534db441447a98f5220ba9e6c18526ce04129e5c79b0f414f263d38706a78f010c066457d8a7215f29e2c28105cd4f0e3f4877b0712056c17b834ea4bb0c0c180813324b94c5e07a9316a7831e2c40553bf8e921c8a9afc75d26be0fd29dec045082d4eee8fe8154a7130f849c453b9807e4a2c012538f8c824e3a9dbc04108214ed60ca854b03c14ece0cf83a4a7530a149d453b187e606dc9d7c7a50ff54eb63a2934aa757090c9d4c2fd00494e9e0c7819123b14e9613f929ca747031493453a1827605fa9bcc18926f14e7e0c7819100494de61dd9378a73b05840c1539b8e6a137a9ccc34906091eb63c887aca72f064c94e5395831e052c0ef53018afe4c040c253938e761d0c39153918f1621ca9c7c6e90e454e3609684c502a94e2e3528754a7131bb41d293878cee1d529c2c64b05b54e0e3ba87b6a703016c041537f84fe4d2c100929ca6fb0f1c3ae83f2a6f7036c1768106a6f31b741c553778c360a429bac2250ec615fa9b9c70926e321ec3fa536f84f20e2a42fc85f26db20ec26f532f80de042206cc0d903de4cba9b5c57f2602060a9b4c04508214d9e3cd878ea6cb1ef440551eda3da15fa9b1c7cd0f194d861f8935fa63a060a9aec0e308c94d6e3798524a6b318fc2d45357818e0304012535588361a6c0b384dea6a70bb406d934ea6a3010c067534f87e64ca4083534d81d24d2e13f82e6912f49943d547a78f4e225a9a4c18d0dc20e2a9a3c29705a14d1613b82d0a687016412753418bae093a99fc5c5081d4cf60b18182a6770654291533980e2042299bc5e108654cd69218632a667067c3798522a66305040da532f871609dc173532da64a4cae3fd88530afd4ca63c987faa64f03a417353258ec60fca991c1ad1f194c860749318a63f49943cc531d8f3a1fea21fc41b087d4c6e074827f2633194c17353178cb60b9a98ac6450cd54c4e2e1840ea6231de440352f5a61a1c2496ac87b10994ade3fd885326154ad63e387b0a5231dec425528b80aa015c108400f801e1eba93ac1f310c149c606e8108a4a340142dd9012a47b1d6c91cc539261948be2598f82a45738d425b8e66a3cb04dc8f0c67d060d3c46008801b02ad287e43d870c8e4f010c39348a581ca4792451c043245d22861fb922a913f0ad4788457b8ebe15ea44ec5b52479226e1f092f4912700bc94848918dca4942446c2bd2569222e1f292b6910b4b5450f487f87ee4a2a43bc3f724e1219e309927490ab0fe443348498eca1c82416c5b3247109ee117827a889b0fec22647ff84424782210c3f90841109e1fc842688930fec22442fb84620bea203c3f7080d102e1fb840a89170ff4245442387f2108a212c3f9084910a61fc8428890f0ff4243448f87fa123a244c3fd0911118e2b684628f531ffc3d447fd8ffe1ff23f3c7ff0fcd07ce42a81f28f4b21543d247f190aa20b23c9c8550f251e7642a879c8f7b1fc43de478b8fe21e2a3c1c7f10f05003e424800e908f2124423478990921e22415c87710551f3e43b87ce8fbb22143ee483b910a20ea40cc885103121ee44988908fd7224c3f547db91261f6a42ec89b10b91dee44d877a9073226c41c48279136209a3f4c89b0fd11f7e44d87de90eb21d443d484590ea2112421c87f1085207e43f881e8fab21fc3ea478790fe1e1a3e9c88d0fa51ece44587b28edf222c3b74831911620c239bc8a10e6d2266452873690c7227439b486191461cda42fc89f0e6d217644c87368b27217c2c9485b90ba164a42cc85b0b251ece42c85928f63218c2c947af90c2164a0f9c7b103e51eb63d781f28f531ecc0f947a18f5a07ca3bdc7a903e5003e3bd800e8eef1ddc00747738ee6003a3b7c76f001d15f610c85670afa213444987a1031206d444886dd0e0e212c44d87e906360e22987c04709a6105226dc56b09b513762b584dc89bf15ac26f44678ada119a232c56d08c9111e1fd844688970fec225444587f61112246c3fd09194c362b3857a8af3159c2bc441787fe105a985c22525c94b761f092dc82b315c40ac52b187c24ac2963c405258d49be2f0926ea4b31d8c92c528d8c264a32935c40324d549b6201926ca4e719f4939525f8806497a90dc3f72435498e201926288270ffc209525d8ae24972984c04523e147d62e191f4a3c715448f151ff808e47fa23ac57508e914762b8851c88230ffc208440f87fe103a22dc40308b51156201845488a7100c22944a1880a12821d4c3e107510e8e1f083a287430f841d051cf8146473a254c4050951128e20284a28867100421944f18ae613c21a7c3e3069d10c62008430885b1004216442f880210ba22bc40308ad11662018458894f101425345258ae21492290c5710a41147e2b8851e8a4715c429151c78806471a21ac40108694aee20292baa44f0f8c9135307808a47ca982c05d049d4c0e0bf9301909e1e6e442879aa5ff04b40ab47ab8f56)) (q (ReplayFast.packedGroup 6 0x309e3c4949287d70fac6178c37184e344c1868d32992b074c06a4c5b8b02077a613cc3707c60f94950825504e2524462d8ceb0b760c946788c27192a10e40178179097e33543bf840898b730dc62d8ceb864a33aa62dc3e307ca175c129801b0032012c00892a104aa09bc13894911a3a16ec6c18e131afe03e4946832519b6040c62d528d87c20f8c06781d327e1384e21c832519e1360e1928c269aff00bc204877f00ed3476255815499c70b54166861b052d30de1f183e5254209bc6bf83e307ca4a841378d3704e230dc671803b04aa52446c184390b7e381414c829b1a0e34726e1c613256a4a323e0c7c1080d36ee2ce86449b1700bc3c1880b080d35c6306862e9a0f0f841f183e5052252341474c2f87d630bc68385b30b6233aa683cdbb0b7e341a617c3eb185d2b161768ac49ac701641294d5f8eea17b2698c11327b1346e908817e9a0318649314c2f985e380266fc25506ed33560288078985f52846178d5f1b8530bea50949107c630bc6838cf119be10dc6b18ce31a62309c0178d130ce20c6c18a8c9519ce335437b871b1a0212e4204880710ea51743474cd587c20f641eb81a303ae074c14c82c71a02316c66a84b91a3610226b1c30f1a25346e9e09468985f346c699830d185d3566008801b02a934c6136944a985f30bc01d94911bb6384c6c885cf086e51341368c5300a234c2617c255289609541f18c2f06ee362a617c25b04c230ba699d4a11ae9346e01d94a129220c641928d591ac635c421b944d04aa34cc68d87bb0f6e20243ba84090d16516268dc235105a0a64a378d1aa89b0f8ca264d5f99d60c646af4ca38b9e328aa50c3e107c60f94a4fc3030602167ca4ec01b04a5526e14b82cea933027c14b5493812202da702c2350f7620242034e018ea61d043354df7880e30cc4014dd18b9e10ec6514dcb8c4a02ac14b4d3190ee0f8c40588030f061dd403c85f106d61ac41bd8d9099471edc619c7750bdd1ec641e886087d752441f585ab0b8617141f283e30b2a093412a825300b20f842cb80190b32006c1848c330022104465187b119e2358c18c8dda9947341c70983191ae11ec61f083e5052e1ec466a8d310632346a3d8c7b11a26337c268831b19291ec611785cf07f200b46518d751c2e130c30682a71c0208d433987b099470c64268832f194530ce6298c27063230ca1f5c3eb082647c40208c21184e0cbc6294cf7802a105263cc59d08ad0faea4c856b29220f843a9820d03f6080c1f183e508264c248f8840f0022004c00a84c3099a524c12981dd0b3a167c2eb8459061211d467b8c791bee2ee45bd8ba117aa2a9c5e7869b02ce063437082170c96038ca4a87d10fca218416e83eb284d31e60fd820303ba37446e58c790a122ada6fbc41b08762fd46fb85091c09526620780672922082410681fb0e9e130c2788a5b26122f4c037811913bd31e663c8cb3035a3742a4bc7791021492e9258234a92b15b407181f28ee7203c3b94d678f6a1dc442a4cf7997233dc18b8d66a9271d2410184c3099a1482a48c3e307ca523e2f0806504a552362ce801904a5522e30c925ea913020ca43c019019d521602384d30821520e16780d4a903024c3dd8789017551fe23492048843173c210547d89c251ee02d8432a8f3024c05d54778b0213f2a3ac7e50f3a05faa39c5c3289d47d602391f4a8e30f841f2945ea8df0f841f29376a8db16b4317546ba8760deaa34c0910175519e2c08562a8cb007c0aa47878f0e1ee2a31c6d106f5518601f9450a36307548d8545f813e0a3aa2ec6b106f5516e21d85cf00a2109aa2cc4370b9e1962a2bc4e12565515627094538baa10caa28c12d02a95136a268378a89f01048f8544d8e820f8c3a783770da5512e1f183e5289301641255447878249f2a22c6dd10b9510e1d981670d360be41a9833b24fa51063ef87f2a87f4d9411a543d8b3e10c424fc49f09e150ee3b586010cd54e1e33d9386a8731b7438454378b0211fa9e2c02525d24f12a1ac2e7050608ec2d454338e761d2c33554318d2e058c26f542f833e1bcc29052d58eb64b52a16c0e501ce0092994d32907e94a761e7929ca8571d8ca14c2230afd509e34d8167067950960b1869709b9508e3f187eca84340fc758825921a11ec63de87b0a1c7438c21c90daa83f0974807541da83a507c8168259217d507e13382612001507673c8ea104b6395a3f3c57f28361f9c42b5257813e495aa0dc36102c2506634c833ca82f505c15f82b9201d505e79082b31dfd5056a0a8f1705663bc2a0ac2bf05724002799cf33056240baa09d06d21f60ac47ac541182e213c2a07c6db25e9503610f8182a8171a5c35e540982c2058c5974131826a04c410854078922140a834c2b920d150160098019010d500e3af936b843e4daaa00c011003203529ffc21d07821d741b283f0a7fb0f840c98210a7f7064c1d353f980de4e729ccd10127314fde1528cdaa7eb400c78c82a520e94f3e0b393cea7e707248fe53f1a7aa4052992c279075e1b840c6932507164fbe3f587f4a7db027c9f5c61b05254e5e1e89396a7d3089499253e781920b529d2c19325614a462ab822925354a060c58531250147b60c993a48f5b3e2c0e98f1e8f471eb4083479f844647b4084417b8ace058c07fd2910afd03f60c4821501fe06cc07e81030f42) (q (ReplayFast.packedGroup 6 0x16ac2ca85e5090a18cc6598f751fb6098415f8457046a11743da877129b211a47e94cb38b2e16ac2ca8cb31ed6115c7e484af1ede3e7c65c4fc984ce3d7a7cfc45d10ca1dc4a6c84691ed132e62d594b90b023da47f194c49967098415f82350f6a1eec3dc87b70f0221b43ba8cb3095e3f5c3b885811dbe3f24218843308e213a465c47738a0e1b9c2478755001a1dca65ccfd7090232e47cf862d0dee3f462ad85631f9b06542924cb99fae32e43168f9f8b1e3f8c2f64cb9997232f437b86ff0ab6158c7d9851303a2084276fc43b00a2536403b845d01f250da659c45908ae098415f82350f6a1dc422e94d90a0e20c4257866f1966123c26b843328ee3f32659c261057e08d43da877108ba53642b887bb0f1212bc00684691f9a32cc288846b0b0240743b987551287141435084fc8ee702cc0d185630eca1412319cfe91ee63f643b984570f6a11743b894d908d23f42242c4851fd23dcc4a186131ef218cc7b98fe906560c1c1c68fba92871dcc3da880d045a19bc04983fd0f66173c7e8843108ba11223b9c261298618ce18c8f9e890b533c7ba84af1ede1214412880d0f1621ac30580930ee618cc05d86f70346519a3b9c2b91ebd1216305809307fa535c225845d090612142188f690b9e10ec028842712661dca41bcd13046917962d585951dce3b547748261106e12bc3da87b91dca21b42f28dd11dbd17964a184310866135c2f284691dc13f8e35885048bcb1174418880d0cde182c2f28507089a003424745e58b02156c37b862c801f165c2d58595004e0054009801107fa5304007841f0bca3b9c76a8ee9045a19bc41b87b50ee220344188fe31dc2182c3d985cf1dbe10c4219845d09ae122c00684489fc7116422b850708ba121ca6c84d708663b7a4a1c2b31db120de13085990b560cac18c82351dba3b6c15389431dad17962cc85970b5616542f28fe91ee620dca648fd0906f098433784310866117426b83191f3e530c7f187b51fb220c441b84589fc7024c13094c30f6a203422385070a123f8c2c094d106563eeaa61c23505760a947dd8f7912870e3418345e58b2e16ac2ca83fd29863dd433794c91ed210c421994b908ba135c7b5860b29ae2f444a188210efa21d43bc87af090e179428385090d1e30047b786f709ee156aa61c261057e08d43da87712986533c7ed845708d21174a6c8fd2a99f098415f82350f7221b491954c384c20afc11a87b910da530c91994c90cde098415f82350f761e243da88311f9210cc26b848b001a533aa68c55b0aba0f4418354cf816e040c7c354c38cde098415f82350f76211c3da88310ee2116422b850708ba1234243800b09ae10cca6184fd0aee16047e6915f8dfa14f280ec1031f0920de2838486883f38d420f8e4e89130c1c1c1838d299a38da20fc59906320c9471d94bf1c79003e2cc85970b56165401380150026004408f84890cde40741978e651c3a0cb472c800f106e1f1c18d8e55060e0e0c1c694cd1ca1003e1fe848b091a135c283843308b2397472f85cf0126182c5e88943083e003a80ec59922be533c197866f023e534418d859529aa20cc40f901ca9b3173c21d8051084940762ca8bd10876406c21894b908ba4074a6bc0930c161122a6ac48b09ae10cca64901aa9a716045ff54d186364082a67c595065e19bc08f8599065a0c9c1828307299e20dc24584d70866532419f9028a99f0e0c3e3833f205e4094a66838d1fdd533630682ad04f9532621d8bd0a2bf53248af54cb867e0942a64c32f064e0c1419f8ef0a2bf0c6c1978eee8913166400a84891e06457ca63c3171e5153162e7843b0be1457e781913b864652fc79a44898b32005424490710646452c18b94bf223112262cc80150912399c84dc3171d2a1f161918305067e3a92244c5990b2e16ac2ca80150022122408f8bd10876414c218843308d2117426b905d0126182c22488210ef2122c339902308ba0c14183833f070640c418f9041071a3ff43e2846920b9122608f8027002a004c008822d057e098411a83230f6a203441883170652426c004805122be10c4219845d09ae122c24485910a0e1164224913aa2bf44dca5f910ea27744eca5f9110a13720c43b88027002a004c00883fd0ede024404994c5060a0c1c5e8843b213610cc26b84890a0e116419f913aa137426c1c6915ea98b004c008911108b2115c283845d0912135c219910f298710ec42a54c18b3200547d594c1297741bc00a8317064652ec88b833f2291530600a8599065e0c6c193901f205a52fe19f8304a97b024c305800e9f573f9c7b88319064a52f47ce833f1f5552f618c83051f3952ee18b8305222d50463569410a973165c2ca8469086252de00c8456a3f3024c30591f908914a461e89290a96b00cc0168e26a967007c06a54b1a622102aa57c50d258d52b63b083f12957523435e54a991021b02a53c01f01a14df69be94a58ef61fca9d8c2172761528e0928673091952863068632a9231d8435e83f5291b1ff444454898ec20fd2a2ec01901a1513601e9488a64b005400f80cea56b102c912862ea51b4c4424552438da20dfa90ec3e107c64f52709c03d2439360e01e8113270134ce15f8234913b183444e4d1d8a12112a689d2430c5d33c603b92a70bdd33ae174932499ab173c2f74c27984e21c2617c05927b1) (ReplayFast.packedGroup 6 0x16548f84e378ae615c4634482d905a3232634c12d0945307e2029272905b20b462f825b18d120b660f8e370b62101c4018775105a39162b785731c771ac42814c7d899e31f271bc03b18bd385e2b885751bdf18642294c7d8ade15c438d855a983f15cc2ba843d086e307c63e8c2180b610ba416c5730aea51643e3c43518f91f165aa852b16a51f0e379819f074d150e30584898b6e4ad220fc065266d0ff63b39246801f01040238015002632e4255841f0cde1f140078e35023e314c19683271cb2395c26683fd1e9d10762a1853f0df64daa1fece6109020e34a178e5108b2397c2848613091a47ec68e427d867e4404182400f883e0cbc20f8041008e314c20f8041008e003c1928e3c801f004c02380410f8a385c007841f0b7a19bc65c84ab004e0054008827d046a1ed4418848d0a0e116472285091ca909f612a8125a996167ca5f400f883e16f411687c50cde32e4255800f0082011c0138015002600441fe8481024a047c71d8e1718421ed4435823506560c9471f8e3d04fa1164762882d1c9a10742cf85c909120c1c3e1838d10b6183471b441d84aa532a13ece170b7a0c9471e832b1c7e08d4116866f07fa120472292331c9a20b47248fc90a122094410877d1f561f1c3bc87af04fa121c2e4867b09ae14742198bd5083a390a416c2551bde38dc71c882d1c96175ca654c218026011c02087c5023e049471d841f197220341928e3d1842393476984591c8a182c73a4ed3802a12042668ec5a85e3d3a610c11f008e010420f8cb90f8a0c941958e3f101a004c0928e3b1c2e3094610800d002a1204762871b0e2e39247e48e4508b250bc1838ed3270d3f267d58d1c9da711ac22b4ec5808e010471e92011c7616f4116866f001e0054009801107fa120424794bf1c6e167c76287b30c26391422c84cd285e0cfc92e4ec58b1e09ec16b833f04a5385e14c82bb054a38fc70b8e369ceb347472ac4cd1c9109f619583071c7e0e0c1c68e37054a09f23e2c7c5083d34760498d1c9c331fac1c44cb3854a39ca3e2c015008e01043e28c5398a60c6418d8e3498a738ec1978e548f8b168c18287c51c6a0c9c19f8e568f8b0cbc192833f1c79107e0078041008e009c00a80130022393c7338c5518a632cc76287c51da60afc2dc8e190f6a08d420f8317064609547688e951d4a39d42ce861d0c42417273ac25518a6315422b84590ca2485c36692da9c3301040238e4f023e399c65c84ab0f8a3b4c1948eb319663b1400a8013240220c418b8e951c321164283848d0cda3f2270cc5a30c4a0c1c73a838329991f160208cb31d8a399c0238e4f023e32e4255800f002a004c240861908b2141c3e2920110621234a5185910cda3a541948eb31c323f8c73a827d07060c1a3e2c0130082399c0238e4f004e005400887b5062e0ca474a8eb31fc61f1282ec6cd0c0540762c8848c9967004c0208e67008e393c18b8e9506523acc7f18cb31da6003c013801500221f1404987b50f7648043c480bb034606b4766871b1bde39d4309827d07060f623e2c3171d2a314c62a841f1da2197433193870f8932ce0498041008e393c7338cb9004e0afc65980bb035a13347664cb38c1616e415f8cb29f930c1c1c1838d1f913f8e14c82bf054a3b4c73a861b1c2d3f26a668e749f5718143098e37058e0a541c683191c753e7e1c68f4f867e0c0276fd497090d386630d82c71bde50bc14a4e17871a0a526f7c71b091d32e6007840e8ee71b9c28e46338a122ff2247c61b058e191220fc5b3046a0c5c19182551d2a3a9419f87c50b3e0942206c61908ad01a63128458801f01140208047004e005400980110b32171420685c3001e107c25b8069213648aa034c01100260054013841f096e18cc034848f1eb519ce1e982d4891f12dc2d584b11e06165c2ca8599091e19cc89d8f28891f3d5c1308773046a1ed43b887bb0f023b7c7a7843309ae20c408f848f0a0e0c5c7948cb906523d0265cc58129a11dce14c82a7057a3c4c7a08295071a531a034c01100260054013841f096212dc319806920e241ac8e685970b561dcc82e845708ba32e46edc267202532e62d594b920a6173c21d94d90ee221942f747738c161dcc659c78b10e618ba3b9c0930bca02ec07c81a3286e16042b1845d0dee47e2034c01100260054013841f096e18cc2cb85ab0b2a098465980692336115c22e8773046a1ed43b894d908d246523b9c01305320aec152916921420a541c68317223101a625b8069056243fa034c093096e12c48d38261045a047c013801107fa08d43da87bb101a20c43b787810f1201448ca84310866135c27380690ee601ec08190fe8ee7117402891950126385c70c806b0166160423781a30aba158c28387730b221132034c14100d202ca659c01100260054013841f096e18cc13085ab057e08d43da87bb0f721dc440688310f021e243ea886d096e12c42cb85ab0b2a32cc22b845d29b2165c22b84590ae252e42358ddb231e16042888484996732cc8cc90f902061792659cedf196603e4081943721da1174a6b4cb38b0217948c38431086611bc26b84e70bca37bc8768df105ea0b5c65981a30166024484e829705260f3416a4cb38ac6157437b87730b2218b2319c5992975179604980b6883f166420f8faa890b14144a1876b0ea9107e20f85990b2e)))) (q (q (ReplayFast.packedGroup 6 0x1acc35b87b12849013625c804d006a16c4205880b0f16040421e88030eea159405a81a719fe09843cf8d7f0d661adc0279274809b10f42d8804d01f635fc07fc26119fd002e2c885ed0b9a00d407085b10aca12b42058801101620c43c580ff1be20594621843d03d61234006800b0242048c626864902021df407d8d7f04c233ea3bec7a908c5040601a81a9020202d20f5c0350b6212b420588010ee215cc2ba81eb29b21b7e21a8dc883d710f42b2877d0c921b7c01a85b1095a102c40388750b2214ac34786b30d6e2174430884b10be07ac2bf485f8fe2118a0b2c0ff1be217b42e6803501c216c4256840b100e21d42c8856f0ae605948f08dc9086e1df429592468efb15bc5eb46fb8e7e15bc2b9874d0ef9059601a85b1095a102c403884510ea202c3c58801106215c42ba848d001a046c5fa803f00ce15bc2b98e3b0df633ea07fc5ed0b9a00d407085b1095a102c2c7873f0ade15cc3a680ff1a2a059462a877d8a06381c369416590061dd42d8843d04c217ba07fc5910bda1734256803501c216c4205880110621424246848702ca046c4068093088e35cc309860b10061dd4403884510ea202c3c586050b1e03fc3be8e450d1e1c043cf8c35187630b462886fb071a0b1c00982948f3f16c421e82610be11df6049856f0ae2019c01f86fb0d723034a018a5c8df71a3c37d814f034602ec05a853f056203743cf40ff8b2217b42e684ad006a03842d8840b100220c4284848d0246121c0b2811b101a024c2238807108a21d4405878b0aca1df401f8e450d1e1bec0a781a3016a14fc06e822301fd1df62f685cd01c214242b88c2b087a2f522e6c56f0ae636c471d8dc5245636d4257866f01c216bc2b28c3f1b5a35840958cef045a17342c786131a461df443c87750be2096c69f477d8d1e1c041928d971f3e36022e6c4af0a1219bc2d783fb1a3a20843be88750ef21ebc3478487091a172c2e685cf0df21bec0b2885e9b5b0c646774c3f81c21cfc3a6905d0da638546d6843b1c0e30fa70ac5730aea10d2703c03f04da37ee02c80869bd315cc2ba84351bb9375e9158df48bdb0fe40708e0d1bd213446dc85af0956102c401877510161e2c82e86b11bca024c6eb856f0aea11fc07c80b70bda08cc6824de9806a13446dc4417808e105a6ebc5730aea173c6dfc4351ba9368e2b785710a6214dc6064ca184b632826b9c5092945342e095830699930ab4a3493c110fd31362b8857517e92996089847e81c303846df887d8ea21cfc2b785751d8a11fa3bbc4cd09f910763bb881f29ad0fe62b7857309f9038670a80e1095621f2070c0e10076342a070ce1501c20cbc6854149a5ae1b02070c41d199238540a480e10d0e2994703850907f237a2532ce1525de075c6d1832b1a15107670a81490cde03842dd840b100e21d4347841d19921bdc703856f0ae2133c2ad441d8a121bf45328de8829338542b985710291038670a85730ae203840a4cdfb080a49cc6b9922b0291038670a85bb0816201c43a8801106219bc243848d023e332420e8e07189a038434786b10f29313639f874d06a21b4c3cac4cf257d03867038cc901c215bc2b88795099e306a3cac163043e1d6c981930c883b038470a85bb0816201c33788011062121c246811f1992046c0b18845189a019c01f8795029e068c20e4c4d989a16ec2058801106219bc246811f023603842438163100e21143ca925d0df63324070856f0ae615c42ba92bb0a7e2fa40d18439029e375c008842ea577087c95ac17f0f3649de427857ea4bb21d42dd856f0ae6491e71d868ea457131471b487d897e12cc43e8cc8a453076438f51fb8c1614242224cf7898615c42b984a32576166467b51e18ae615d46104dbb8b2a36ea8cdc5c5261146562e2930ea30f171489dc4cd081d2276156889ca14315cc2b8857508aa114c00f8e5f8b4612a2708c3a907b134ae2b885750156189422d4a659c2e384243ece371bf5052618d8cc881c3038437b887d0ade15c42ad855f034612ac26784cd098233246df8dfb1c2a00e490d811f0291038653287470e7e298c38f856f14be21f40708a630ab2282c10c857114ba062c2558a651c22149c1d58e15099e13349728cc91b7e212c426803910fe1fa4932831b100206dc6b9925524022924a66838d1a55038672f85730ae2297452c84831bf6129471b8d7319920c6c70a40df81be03843b74fab91061b02532cfab10fa15c48508e1523fe133c6df8e3714ca12cc6fd50a19f5621f42678e5f1c6e29642418dfa9f57298c664887d0e3638541968da290fb21f47d5509da6e21c1243ecd0b10fa33241978e149fc715cc2b88c1e90fb21f4703856f0ae2282c52f852d14b9323601d943f081521f6685887d1ae60c6470a487d9fc6074c64683d10dee381c095830723c219b46fd8e15095e342c2de803320ba1ac4347887d1012102c6df909b808e13440aa505d8ade15cc2814fe38e8e1cfc3904fab9c0e15bc7d58a5f1f9314ac5314fab8ae229721fcc5710aea49b4229920508aa385c64686050b3a34ac00c8e1124ee0ab46eb83f90b6e48a49474f4f81c64e12769c5730ae230142958c0a8f2b0c9468541498f2a0522762c66b041e07f42e2944f2612046273ac3d30e45397e2b98a5a9cab08943b186db0a560f04a2393710e0d3936217842d0022) (q (ReplayFast.packedGroup 6 0x106c21f84df1072205aa6ac06525455106a0d944107e1534621c9028a99f130ca0854c9959e532456554cb87260a52a64c41b15a1531e21d905082931d7c0a44fab87e23eac3fb54c3843a512aa60c12f042152ee20d84dea96b05fc0f681b2a9470894a25549783a6054aa2cc207023145be21d843d22dd515e985925b1d89512e3b1932b1d894a9e9538076a87b154c38e543580a2362a066c1d3029e007c066542583b2034aa0fc131095105260a4857ea82f11ac90240bd8f12179205cc6990d81000e05e80030171362e0178d8b00ed4b5e96b857ea827044c72c540f9012136aa06c3e7205d4fe604f80d0a7db006404153d583ea080408c53b596b20ee459c5399825e0c129c2c113007a03429bdc22703b54d4e2359262a69f058c9b5533787822b6298fc05b08614c3e98782b7056a3c02987cef3057240fa981c0e92603089c08c52fb80320a4a961c0a705254afe1718290914b08044524dc387f6370a95bc65728694a3e10f930082f7087c0bd527584424d3a450c5b711411bee01c86faa4e714aca07525d80c24e62923d417282548fe10d93f8a47b08849a9522b8a764c7a2bec3b90af947b6a2592c2994304cc6504d33806634ca61ac5b118690ff61f083fca3c700d420551e184424dea2bdc5670af52afe2df8abe888700b422151a9807652d224fc6a5093d46562629456a03b0f3c8f64f9f84524ed27cec21924793e5e1fb928e91270fdc4494867845e219a762c763235138ee16493ec9c6f15c48f14e17855e0a6c8474e1587be064c1d444db8b62136a6ffd41d04ae09947314ded8a1a11626f4d1fd02ad3786294930a9b9f00fc0aa4dc98ba2174c3aa4dad8a9e36b26dac699067536c604f809b05cd36b62488d99832a14826cbc0410105361619183271ccd0d7e039835f281935963a587450cfe4b626b0c063085d34fe0ff81f703b934be00d816b2879348e2ec84309a3b017c1084cf780ce507467ac26304d2507a670c15503b9333611380e7042132f665e8319062e3f4a65ecf97065e443a653cca7222e0cbc7ce4ca786320c5c7f34ca1840a080c64ed387060d32062ba80eb042131de10e817e98c710042f080d691a323442d44c59842e088410e896c98ab210c4194c5185f20cca626c09f0529311e39e87450e39310e10c81b4987f1d7ca054c3b865e0c6c6704c35886e4bf2616c2c901a130ae0e9809f058a4f1a532c56f0aea2992612c25507012fd6284901d1a3921f6a6c881390261eea0b2c5730aea0592416c56f0aea11fa40ac1d3278d1bee25a840a83d7173c2f18de9105a002c07f86fb03d6010c18c832b102a04ac0a781d31c2a3662416c5cf105a37a240ac5730aea2052416c32f03d5205621a8d648f8f15cc2ba84351b091bee2b985750f8d040607f812b00161d44107833f23b64f542cf86fb071a0b9c1298011029e05540e984d102011bee07f833f27aa04ac005874703fa08141d388150df620b463b81e125f521e613692bc902b0b2440a48758b4616643224815a7da027c021812b067e476c2d3802504720dda0f5c5730aea07aa3d7c09f05251e0e3c188148c6712b43194101905a31da07fc00b01c231643d78ccd01fe0402430c33f060503fe07f919b19610406070887d1962326401d85b3080e200c3ba85b3020232842f747af801631642b8857510ea03843d780ff10fa32c23d7cc99045a21e4669886101c204042d983fb0f5e202443e8cb1157f00ec20348798c16183465e8d2b193921d69368cbc90c315cc2b8866f0ce2330460f8ca690bf07543d8c56f0ae21ea6267855c8f3f075c0a9477d98c634ac64046fb905a465463b46df86ca1ade0bf86b3a63a0fc2347cfe31a9118466f685091bfd183e0d880ba8be3007c0ab40ff81fe10dc65b45ed857e0a94697400b8016385c3a8873f0cd50fe6095814e809b00cc2d982b104b608d2005c00b009a133c1fc45cd83ae1572285c80d29ad136e21e8876888716cc91f44278b6608d2212c61b052908c62648e3683d7173c0b2c43519e9048e1128763256e0fd2090c43708110136026887d196200d407085b1086e101c4018775020239142f540ff8ae615d421e842f00b63092029c22325e901362ba857301fd002e070800b198a32f40268cd3198a32c405781fd040a0774029812119a6331465884b90ae2120426a8bfc824315cc2b88cc1080a49cc07dcca706323262029c101097216bc01a840b100e21d4405878b10021dc404983fb0ae615942b885090a1633042029273194e08c433880fb0d661adc3d9860f0886218441e812109b6137421b8053084904862b785730aea305c2968abe820315cc2ba85cf01ff10d465b40fb8ce21a3c37b87010a6632b405d804f85320f7a026c5730ae215d467b8cc10a12013465b8c0517ea106c5ea404d8ae615d4726400b801613441fc400b8bda038491585cd07ee16c401a800b009a37846f884ad0cde102c400804f0f6608b467d404f8ae615d42e786de809b00d407085b107ee48ac2b985650aea024c07d8e03009a12e421e88931002202c4018771101a1e0c3ba844b0892142c07f804f086a373a027c5cf00a2117c027842681f700d42568d1d1036102a026d22b01f5002e2f685cd01c248ac2c7800b1bc2380c049860f0c22013407dc6fb188d0136915804d02063522027c5f100f2) (ReplayFast.packedGroup 6 0x576e30f87aea61b0f2caed484d84264c34427884d0f364994a91d52302fd576e29c86872b17562c98655d9a88a1b741dd888f0e0d575e2189410a49b00b49268442a483086c9205531aa621feaaeac7590d0a1af2ae9c3650d6d57460b394baa95352a426f46b7843a1adaae7c3532ab52a0626e8a80aabb0d94aae94a28d6f04fc1df86b6ab9b101420084f09503556c54055cb880a19f42d455c9860219fa483c9070b51242e48585a89ed33da4a8055c7807a021a26ec69b02ce1d143a5883b0fc61372827d04f08724122a54c697107252a240bc69b102d571624985048d87126c2ae44dd89ba4f3c24082f70cfd1afe361872b0d7d1b0634b86c093770ba44dd55c3936e0bb459055c1962a0bb44d45581ab0226d2adfc0f7042126ee17889baab5f1d7c34385792b17213c426888310f61af4397929690af562c174865310ae28eaac5ca2910af56fc174958d10ae18f4ad785fd08fa194c3a2873d0e3e1c741d58527171256acac58b8aab7f563442b863d2b5e17f423e87450e7a1c7c38e852707562d54ad58b572b171d1439e874b0da61c7c1a8958aab7b4ff4addc0a3052556bead782e92b2956be32995af0ca62c5a42bc65310ae56ec1748b8cab77215c5ac55b9a7be0ceaadbc52503fe13c21afc16106bd56d6071882982ce20a2ad9c7070f4e06d242bd58d08fa215a3d5c7eb0f5556c617482ef15c156be1778adcab5b220c43d9574ab4b0ba451d4857ab4a0ba442b86531475215ead2865310ae0ba45c455ab86e2530aad4c43b08c955d6343957494230bbc1748a109053106c34d882895c70bbc1748ae295b70bbc1748adaab27140cac98504ab4b563423e95a4ab4f0f04a2b55a594522d5442bc75b043e15fc42b95a38ffa4ffaad0c2eb163d567e3ad936a943f1d649ff83c10d0e287aacec3c12945566e26184f0ab330f1c54155958ca65654566559782761ebc0ed559585d62c5aac9c4912821540e14d8e72a3a7474ca81559180b2020aac6d58d0ca626acac7c2e91379563617886532b0d562e1d59456ab13154499d558785da2c5aac2c2ed163149060379240ab070bb4511558185da2c7a68dcd1b0d7955fe1c68290aafb194423f5367820a4d9c91f557b81622a327cec13f24cd2a4609f81451521310e3af857e958b007c00d80f682fb040c0be4995958a265417782eb13452656562899305d22652562c2f305e22b120bec13f07963e7429c884f109a1e6c932817d03da310a933c3cb24cd55e66538cbd0876540280fc21f0afe2134932813f256a4a3c0f6810303653ff67fe829f1e053da613382591ed1329e6538f699ed2407c837478380a2516c3c18076aa03314ca8055778d0e1d643cc879d10f6221cabac7050e5e1af2783d5751de20a6c783557585620a7c7f75573853e3bd280fc31b065e407aab8c68716e53a4e18c8e92905320a423254c1832e53041d24c81844e3202920c16309be49040c1556f8a720f1ca2b556d86ba02e2ab5c5270a45338600f819119c1137e0b184de9d73412412c8eb8aad305846da5567877a528aab2c75f0fcd20be09f882e9ee34c7463b44df88361a5c26f47e7843e1f9a7b4cca71ee132f665e8f68905f084c417817eaac708dcab0c37b04e9557e1d68b24aabb0efc53b555b877e528aaacc7210756528a821c43d0876410a0b7c16f04a5555e01d840aa54f01449538cd4aaab47f40b9555387320842aa8c69906c21b02aa7d3cb02fd55363ae9360aa971d8c9b546b3843a04fc1df86b3030155260998210943f287c3fa52138d320584909554786a62892aa2c7030dfe4512a03d4070a09550e0cf8197094d55061ba8252aa7f00b4221843b00a24932908c18324221af2a9ece1f1e1a10ec787553b8f3606023cfc4cf0f3d54e600d8082aa6f3d647a384371e9954d634286c2a32310e484b4ecf9d9e45fc21c91909c0b00ec7025533805a00ec736481782ce205aa98c7f108c954be0ec8c46aa5b08dc1bd54f9826653e2a95c217078e49f2a94c0332a52524a001c033000654a63c38234aa4f1b442e34c5398a6393c18b8e94aa4b488c2254185806e08d20c0c18503d20602a91c1ed03692b4e92a8ad2a4cf14e47ce9267037115f63ad857caa431dfc032865b1a45547e525837117b1547626b8502aa37141428184c109e154661508feeaa2f065c8ec55158ec24d82a84d06d1cca10f48255503aa0654229b0c21d26c1414e2668410a0370c6c7ae4f69a0a63da418d901aaa2702840685511aa22412aa87c05709e153c6a879247086e53c4a88c2b91de9543e77b950d85724142a85c43b1ded541e0cf83a88eff0194127407b8efe01eaa6ed50729ba0a847fc843b1fe954267fd829f1e01541e732950585423942a81c2b905423baaa80cc531ccd51063b0821d288153fe10e8faaa87b1d1439e943c9d873b0c76884371d7953f60cf819507b953ee03184e9086553e61c78306a9ef1e6c3f188831b6a05fc18d86bc9bff33dc6ff54f58eb21a1c35e54f38ebe087c2bf4b3386ce0d4c59954d1a04e534472b54f1a0da414421b904aa9df1cf43a586d2819b010c06654ed82c24daaa75d22510fd53a600894e0a9cf160438e54e5899a4da2a71c46f00ca10c2a70c09d03820352a6fc4f500221042a6ed06d298e39929f6c01327d935fe0288d7ea9b7014421c8d8a902f))) (q (ReplayFast.packedGroup 6 0x38c16f52e1886e33525e6cbcd2be21944326864f25c257e2a60c3932bd14b865e681170cbe043caf88b6d0b3657d4a6095df0ea61d44108839325c157e6281826d14fd530616a80c10222042ca6055f786ba231aafac1130cbe0b42af9c4371979249e1ad8926abe32f3403e94f6abdf135428255498ea61d4409795489ceb1d1439e85571ce90a1614280aca5c31d4c3a895ab2bd24b82a8bc19b2a2d57b6136834eabd70b44af4c0a72b5557963a2873d0e3d4d169a282deabbf05c428155d982664762ae8c17106f55306a6091d8ab9f1d841f854c18ea61d143a882cf298256aaae6d5cd157a0ecc55055cdaade0ec45e453dba7b630525e6c65f17990cde0b08336a41f0cfcae540b98d3202e490783389f571d847d555cb8e8a0b141d295aaa9ff1d84a7f55c980c253daae2c36b261956f63a98751241156ae30f8296ab4f004c9a355a5844e032408c55a1803e0c1aacbc5d9085951660fb9458ab2b0d9c1b28a60ab1b09bc80a5581a3ae528a5e6cb6d2b021984ac64aa5875a0efc1e08aa495470eb45e683cb1545563606080c708fa140c58e82752b1a140c1a29411080a2422ac6d1c523d22422ac5c2d105aa0f3414b558582c61adaac0c66108fa1d2c2819585023207dcae686610c9e538c484c5050a061d2c484958109e1561628285030c9e19443a5820727f6242427884052b03130c2e392d8a75f0efcad793af0371362e02884390b6e362aaafc217077e56bc9d781b295130efc1d68a88aabb0efc1e08a98aa6f187422b5503a2fa469421b918ea9ef176c12954f18ea61d44a6ec09d01360842916c7530ea22a1cadd922ca813004400980f6a7f7017c2185397aa063992961c61f05254a0617c93ce9ce7537414d82b3213e426421d8e72a4ef029c10852678432499a80fc6972bb13de60dd80d496db194c26e8b6d2b493d7630e926296db13741748b6c9e6713046b24b6d8ca62e2cac6865316da13741de95aa96db11f45c44b6986e2548a5a2d5a10f2d2cbe24d8d64965b126cae447a78db614cc0c587a696571a1c3af958a96273d741508f72950f187c1484a81907a1fea516c3c3028214c496149a5a9e20ac4a9b45478a8e125ca174909ab8a13c2483c2a11fe12126a0a8f3290530acc14d8f788f8b0d8410f875f0f8a0ef43fb8ec48f8b058434c94f68d37149c26a44dd8f8a565430086510ca61cf4323874b0d3613e426e8b61163e2d1c07184f50da62dac1ba8829166113763e295950c021cf43a586d30f8a565434d86530ca2191c1ba84f509ba288c5158a25144e56d451744dd8c8e194c32895950f8a1a6c42b835106ea241c27a8763044a1d1448489a509ba512c2bf83ab109e2a042ac884889bb1d8c1128a2d09ba49da516d59d16d926965958b1110562cba484c745164e2d1426e87f7109e3b149ff930b07562d2c2938848920f193c328864d0c8e241caef95e5203e56d427a89088d371f14516869b08fa269427e49b1877e4a024d2c4f716a91a6e51686530f8a565430086510e7a1d2c58989af2b020514ae084f70da626c41a88375281208744d2817f0d361e5c41c94bb2b0a5742516c6530f8a5654300873d0e9657a451686d294ff1d2c11e922702e2348cae584f0945b0d441ba864d145a1d1439e8a7f2946569c1d58a87146929fe1a883750c9a28b43b1821f0c9a512c2bf884f0f3629fc0a28c7694ff0eac3a2875102b60584aaf955d044e56f49fd4a2d945a2cb410f87632896573c0b083ab075a0f0453f92b516762da411393970326565aaf4c6530f8a5654300873d0e962c4c4d786d32b2a1f1432983752bd205844d255e9828a0d4410f95e78ec64ad2af2c9030b51578e327824c9213242496c55df91fa4b6258ec5d929c520ae20d857f10564d724d8c9b105da2c72a73c7450e7a197ca7355d1935a57444d855af842e0efc1f849a596220bb44d255a78a6a569aad0c18b0ef51f163e2847d0ca6561eac389aaab0704fc1df92c384264b0c1f8557185da23f258dc525240a0ea24d7cb1b05da26baa91c141043a0f1c29d927d25871fdc3fd879b0f4a548a3d3c1b50f4e4a5a68dc1610d32346a3e2ca2916ae2d543e2836729460eac3a2873d150f197c38f4a8382fe0c4c6da4a79877e236a3f3c3bf075a29e23e2c7e701f2194c54395a10c9a2a0c5b993ff0fea21ec3fb8883078255c41b887610e8a141453a940b0e5e2dac94b8dad0f892a0e3a2876106e208745b98a83078e0fc43fa887b0fe61fa43fd87a50fee1f741ef9571027e0ccc19a82f718864b0c59e4c43878e1b740c493790e0a06cc2dc9528950f0d9c54395832aca2cd2543cb590a0a2a1c32988570e8a56bc9da8c42ab5f1d14aef83ab188505b61a7816d049d2a1eac1955b150d560e1e095aaa5870e8c96183a4964b0ecc5924a77aade29daa55c19b052521363ad813f1099407e47f92d89887087c621884f11061a1c80f8c3f1b5a2d4280fc7c52b5d1f9e3f389aa94eb0dc49ff868729551f9e32995c31626560453a82ed0fcd29d61b3865314ea2c4eac189708fcf1d7c3f38b1094eb194cac0901f14ea2c4caf0c3ab2b552c4e32988572bbe0bb4a5183ad1625577e326874503264fec1d2829305fe577a80fc75f077e407a53ac2ed14e9577e01092d8ab6714ecad9530d8eb20864986484d8a722132aeec043029d) (q (ReplayFast.packedGroup 6 0x16cc3979529071506e62f38693179a2db40ae86412c061944323821d2c2a1adc4c08989130a06e4ae7943d01c61fdc3fd898b0f36220c3f8868b028a0604ad486be8bcf2f34b0185e712f6556c4b645e78d262f34b0185e7131a06e4a6145e7979a580c2f387a796da057435bc6410e8a1cf43b095830a4e1c72359c1b7179a2db42fe82d12b56028c9f694c08d272db40ae8641079e151a2f3ca93131e0efca6144638c7e0b520afd48d0d7d05760af82ed02ba28ea199c2ed140d05f61768a3682bf2f340ae896d12fe0f1c62c897d0eb205f4b0194470d0e1fdc3fa888310f653d4a05872f12f24a5c279853b12ed05761998bcd130e2a5c328864704360dc417687611532237446f8a8f1516037434383c127fe01bc3fb87fb0fea29d4a8a879b11061e4c3f8887b0d261a540ae815f03021afc08284632aea050c2f394bc8a8f2db40db82d48667272c199837105da1d84aae95af08831fdc3fd879b0f4a1acc08194b48667272c0be8bcd04aa26c435b87592bf6580c5b4844107b20ccc45c958509e622ea199c21324fa1fdc3ee8b690eb2193c32685a90d0e04fcac283330f4e0bdc2a384f3165e27b22a3c9eb0a8e27d2220cb6d05321d64109927d0fea21ec3f987e90ff61e943fb87dd13861a1c09f958508820cd42798c431391270e109927d0fee1f743ac87450d0e04fcac2844106661e9c27982f7276627d235bc9cb13622f34afd9603036e2db431f82d104ee1d64109864724fa1fcc3e686b705be26f235bc1f10d6d26c65e695fb2c06272c109817d0ca2193c32688bf138627a43b095cf01c604fcac287f70ff61fcc4fd87dd0f4a1f344f885a909e657f44f9833313620bdc59789fe93e306dc5b686470c7e4d124e5cb8b139527be0b094a493972f34b018bcd13961d740be958513f213cc4f849cb973a2812220c1531f79088e8f2941082fb19445e68b6d0e8a272c0be924b179a19443a28b6d139605f45cc8b9b04362ddc17695f9172a4ffc54a8b8f0ff62da409f87f117261e9c5cb84910c8e11942318419088256da0becbcd0ca21d145b689cb0446089451f8a97173a05f47ce49cb85320954b018b79140225ec3b08a03131a3164afd95cf0d0e561409f8b690fee1fec3f987f513ee1e9c4f787dd0f4a1fa443d89fd06660cd424882f71886272c0cf8b1a96f3580c11295fb0ec60fc43fd885313ca279c5bc898697370bb45cd533180de060291cc4cf0a09386629d933096f31d6491c49839c321f8226fc5530e4106e61df83ad130506de32f81b717022de411486510cc22f3426f81c1047a29fc37c81b8a75f08743b095cf13ce1fdc44186872816277a26fcbcd16da06dc5c0864d0cc208a45bc84df29320b3a26fc7530ea2064c9d784dea677152c99d4e758c8239d29d7d28b14fd2de63308b78972b0bb45cd96231729137e13a961d0402137a5c0cbcd2af92dde06e80db171d2a4e5cc8a0093230f2c3d3478f80de160472441b7932206dcb0d82ed0f1e539c51e478f836e0bb41108991179a1944057847f16ee2a5c5478a8b06ce0374920806f15260414279878f152254ea5bbc2ed04422db4320864d0ca2498c05787450e7a2e043b08367027e2e44aaf8527030e062c0c487230a460f3c5bb4b91827e4eba5c0c22117222e0409f836500de4f32907c13f030126460db8b8b05da0d9c70880af151a1d84aae89912b5d38461768a3a93231fdc3fd879b0f4a52d20dbd615179a2db40db86412c0626444ba873d0e8a1c8c1d580af043a573c3fb87fb0f361e94a5a898693231944a1b46f9868a09d20dcc7530ea253c4adf41b7979a5134a4386511a461984b0180af13ca1d14326926312ea06e410e93252bba095432381b713220274067802704ea46ec70886f893232f3432f9487289a2644a7b46f98eb257ecae787f70fe6220c4ef856b0d2e502c37c885c836f197c3308bcd290e5134a7b86511a46580c05789e512ea4c94aee825504ea26448dd8187013a033c01381b71c23135ca808ca7197a55e43c141b7843a06da4c8c66116da1d1413a84df23760b1470844df84ea0b3c04f920e836f57ecae787f70ff620ec3d281b713be262426f8984837308744c887612bf604fcad7955f0ff6061c0c587a513fe55ac0dc56238d0e1d641108367288e5886a46940aab471a1c35f95a311114be62ed92f896f30dec5bc561f910253d2111c36704460bb4aae944aac3b030cb0e8193038256ac167561d868a030c3a98751241e08440e682ceac3719442bb8bcd08fd58660c983cd0749190e32185a896f309d402c94f692330bb4a5183ad16f122f648c88bcac2f2e2cb0a52f98ea61d44ae492f904a5564601e9590952f0bb454b5615979a27925c5c2ed17152e761768b9cac2704acaee5611a64a5772b07c1cd0455583634386beac1752641ec82ceac1304dc25356078a921c72b02cea5087244c2b01c36506ce25f2b00d3fb09e157fe34c835d1f5529fe01e80828ba317442fe864d0ca229fa9b3c06f26cd57f6343868b13e557ee1e083bf132127c64be898f140a548c4f8491985da2462a5ac213027e52d2925c2ed14792e661768b98947f0bb451f4079a49601e2afcd5f905da5572afcc3bf1319521e0089486a9831d4c3a882d104ea0dec1a294c1042157d60f084cf03b52f3623e8bccab6f1d143a595b6abe3) (ReplayFast.packedGroup 6 0x3974821904e9d2717842184e639cba096c7494e5d9cc6396c21b8e5cabd30c6473b55b796961a1c5a455a9872a4f8a7b3cf6706364062ad3c59d0b2e180aacdd3870605565e00c8250ab134814a908456aaeb0b14069556b8cf219d43aa55698d4a1d5433c84f0a08b12bc822555f8966417aaadc4b9097e3dbaa9dcc030d0e3002a94c5c523e1548607682e6aa1f175c12851dd8eb21b749bc91dd0e0d53c652589cd00da2bc2a71c26d0111530613792daa97b08843b0962107e952d637483a8a96708841f9c3c507e54ce61798221267152ae1d281390de61bb425054a58d3e1a742d4548d87ea07c43fb879b279951b632986438c8250ea31dc63b0c8550f63b592eb27cb1a74369532984424ca408453cd84364f9292cc45108e9406e1b892589ddf3b5418d8eee9fdb406c7f653b3885a565c9d7c5dd0ea94cc61e09330a26f581489b53a58872437a9aec6e70e394d4e25684b923414d1602c802495eb2bd457e5331875a2f02996c52f0906467a995d329020d2cee1de83ad16754c8e1de83c116954c7648180249c6338c486c90f9097e3e2a57acaf515f6588c4cc52d78a5e1a1496952d5a1b210f47424441808e10420f3c1e903ce1102966c5590e494afe3a287390cd54ac63a2873924ba19aa94bc76112db08944b6528d8bf617dc06b47d18fe21f4292ec5f90bfa035a928c2591a6533c602885ad04ce173c21d8cf0a497182c159946ca48306b40d88f80a45f4c8c79051d597da0f1c55551d19e420a9483e51ad825e4972675c22519d5346e8e98d1a96f316fc5bc49f98c5227e28d5c3612ad1464e325935ca2ff187c95f4d2f8d4a34ba699c5b91a6544fe37395888eff17843bf449f8c3a4d4a0b5c16b093d438e1e893a49e633cc479784371e59435685f90b5086e42da84fc05b2a1d176e2ed9520a0ff19bc08f928c9a4711bc6914b85970a0dbc1b68a609887005400d80869313310c4c44d1ba3a2346c8ea82a51e451efe020905284d709ac3df87f6988746b462150798c3a114a502d06d140a3d62621cc431de60a9c7844c43857e310a83ac05b1a453e9e2e2944e9f3b060c7c4d31d07d93d2e02c8b68900b210c4024e75807600d476a4a97896612fc7b64973952e25cc9664e319c623e4425c8f829c6312f425d90de9c5f03a408c4e2995f60dc450a4e1fa05a0a9c8434e11942e0d6c5734a1394262c226daca0f06e22b5a68dd1d1054e4752621c2ad05823fc2503cc43140d32ce0918b0698870ab415f8e50979b176ca718a3c973b42fc85a843d1cf12e6e0398182973312e42054b979c5210dc7174b95887a10e48c94b93897212b47644b8fa0be3dbc25b906a971713343904b85942e0dac5844b819f4a3eb42598fa696f316dc2d8906c96ef16cc2dc85bf22fd2da62ed824e966f43fc25f8f8e965f49442de85bf21bd2c6e58d84bf096a44fa58dd131096e44a254cce8704be394a54bd2cd096e12fc86b4a95802a52ca549ce891523394c1538e68951f2b94a0e4a3fa0fa433c151900e947b28dc7438e7f086e39f251bd0e3087610f486a4a079c3e0a9c70e4a05854a427a501ce311966399243bc2e3258501ee43b802f00f5280615f933493ff3bd421c8ef693fb19f4b0449fb8b7a24224fcc5b7230527de85a90b7087239e24fad0dd21ca10e474446c38d8613f24e4c9e9139127ce807907d054e43ea4f8d1d309b927b683b82a7200927ae80382a720f127a68d5907f054640424e5c2a9235a41fa4e4d07521a20a9c80149c38a5a2ff24d8c9b107860ec459b49b194f60ebc54f498f842e57fa4c6c5052b36140a4c5c3611a35262679f9091054a40fa3a9c7530ea204c425149858d2e3eaa4c1c2791e9d25ee112821d14a11e9e4bd87a693033f742598fc292ff16fc702497d89e2140a4bdc3712bed25e61e183ec92e748bc7c4496da6564962493c4391e952466112876326592426152952891bf4b74a5592b091bb148c25448bd844a087410b8a0c892b141424a8502917309fc0c983cd074d1e9e49388d6892f125c2b146b397162792349c7dd18a117461e992608a8f1d7c96b8c3e88c7187423584528883260c6da43338ea61d4430f82972bd2028c10841ed9b6a07b41c441b78a9a1c720bec6850a6a4b520aec15d1c2205f20aed61706e22e045b6815d02fa0bb473a8651171a2dec5c193ff24821fdc5c3879b09e64cc40a28b8482fb2f344ba865f179a22d40ae8b8116da06dc327864d045258541b8821d066605f423185a9179a569c3b08e750ca21d2ca2383c114ea1fd49d7872f10f613cc697929702aa149caf581dc86672e045b6815d1cea2f344f341b985da2e220bec15d16da0f342a3415d837238440be81b916da0574320869306661104a1e836b04360bb43b08a8b15122a441f8931d266111060dc833306d6086c3b083bf0882573a199cb8b037105f60dc85d1147e0ccc349817d076e0d9c17694a3147917462e8836b0d660eac0dc87a705da528c54a47a78f4e1742359cb6d02ba1d149684463836e2db435984628d6f0f3c16a45d183722db40ae86410ca22f3445e8a930d2624641a891d7047a348c28185d102e224222f3c3cf25a106e65b6815d0c822f3414c82552c061a4c2f381b912da25f44b9943d18b21d841df95cf031225dc3fb87f30d16051c3ee88830fd2557c19a86bd0d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x5a663b294e70cd55a5e2ca859f0bee02eab4ac6a325da05b2b49c679094159deb3b8b06ad230bc44cf4a8596e22dd4ab78a84ad1f5924173568d85e6279ab45c2f313c55a2629d8ab8ad0f0f6416a417d876605f2b42d1b501115a0e7dd903f065e45a27b0cf61065654ea7b0d6831eea0c547b0568386260cb4811544b844a0d94a2556818eaa1454b3c567f8e2a1c3c3aa567d858e0f7ab3dc469081959e6ab584a695bb2b744cd52f1879a4bc2b3bca712ade2c2ab3ac4e109a959ce3888dba850b066c14242198a72086497a56718eca1b4a2eec5dd0d4251eab37c623072a0a5ab36c50f0de959ae28a84d4acd3194483a4c959ece3252b33c6150c2e1d5256ec2ed15b956fe29a8b0aaaa75374adf543f8b7e50fa4dbc2f11599195e32b85a90c360b9a4d0c9a105de26da824c3492aa52de630a861b264d2dde5bb8b79209616b4824543f807650fa619c7b70b1e30caa1fd43f08115996356837c937f0bac17989beacc70b1c9f5566185e60bac4de565f8072101ab2ecacd05e626aab2dcdb101a95966329815cacaf0b5404f82ce997332e420852958c360b2462649cb8ece4bda44fc3ab252a227c4e5488d87562234157930e911b223480882bb1e45595626e866aaca7594cb2a899300e625c2b2ac07100de283ab29cacb135201b45135651a1620c5c7c84c95992a4132a11c50d13f94f3e37883a887730ee417c93d728464f3a76fcedf28b50476014811cac9f18842888458ac9b11a4749564b8bf65292b20c069262e1152b1cc0a508da1152b0fc2512542017417355fba97211a48f88011002631e421855b588d210c2ad6c5c32275555622e94d8aa7f14342534f9386320cac1978f92aa7754ec18b8329221154ee7de83111f41088e1119226a98b004c01e9346a9270984a9f460f8126183a9e0c4b923c54e2e37b83d8a4ef15cc9c552418b3e16643015221a70e0c22706c4ab02a638c2705d227046e0e020ccc1990932147a702c0132a5137d601f95fa9bcb1d740c585332761375e39783889bab0c6c80941ed877207b25c0c28f014649da58dcb1b170136fe2ce85a3060e05b26dcd6392a7536864fe94109adf23340124d4d8c321162694d5550421344e3a184f09a0b4f0405a4cc5a76a0f141d78bc8992b3d9c88683171f8d32261f2876d0ca61d52625c6a3069d076e9cf81da81774b643354031806206ac05d4a658b72344c69940bd817a1eea416c01f0026053a405c39d19411dbe32595b48c7718ec38f4543a4823b640d78f1888a72acc601853917fd0fde26a84fc8237046c682411d820633c208dc11b023a36e402294c5023a36e4983811a823b04746258d6f0b7e32546a68e04823b299408dcc89023636e408e8033192a0fdcad6882d01f2322422986651c15114e7cb8543101637943c58d2b292634a208dc11b18960fdca3995ac87ef322408d8c4b07ee36e4229832f1c19114ea39800a87ef32240198c950b7e08d43dd880923c6047670684bf0966375c662411b991200cc64a822d0ae615c46d08e0d0b7a04746f28d2b1a5202446a682350f6a1eec40484531b720fdc6b784090ede12ac259811b094637d2229c5710aea114c22a85972441047670685bd191204746a6c2591a99047604983fb1b4200cc64a822d046a36fc3da8db90ede047466291f5001536fe64a85bf1ade38126d0c5730aea01446df4d6f8ae615d421e843901c259046ea4c95992a34a414d8d4c992b38341978d6f053233146a682b11912027c0218c949adf36841578d4c823b047c08e8d6eab5b038412d8d4c9adf35bc7f18df4a98b1d4439f95290cd5444e3ae836724fa1fdcad687f49f33047c25b848d8cde12323f6c7ed1f4212cc7cc47ed897e12d488943578b6609842219383298907b61ab82f90d321b740f6961e83cf0d5c17c81e683db1f7c3f481ec8d271a4c3f656498efe03d47495647832a08a42a581de968b2d140bf5645828a087c0bf5643844e03240f056418baa10b2b1ec19d2c79585601e9614ac7f1c1c9b895cea793067c37983a497230d945c84e198a764f2470c563d833200929b9d37307e158ee1008524a6b7067c9ad4c058ad215ac60256398d161a3460a56378dd61bbc2d4563589c232d2b0ec5bb2c3958ce05484588be3004c2f845d38ba61a942d456318ad2159c606562f80824e02b16c0450142033ab12d62519d914feb0181ad1042211429f562b865e340a309c0f90105113601a96031036101a04cc56d0ad20264309844cabfb5814afe915eac53130c622562786563652b12c04d1a79588e15e927aac27074cb0956038ada15a4b01562189924b1aa57c4c9295d457e2b4856722bd587625984092622585e2b4856b0cde121a62ac5690ad619bc257961718aa121ab0dc1d525dd585e2b485670dfa12bc29e561581420092b04c5690ad612cc337887f2622121ab02c56d0ad2182c22244218ada15ac21056038126111aafec80d107d57ee0968024882f134420b55f984a6167c181444b8c16112a03bc02900ed57de1f186a30ea957ae348833ca6b318e49ac54b385e252caa53c61b0c8901a60558068a36b11ec749c0651d2546462fd85f70b51425635086d29ffb3ff4158829b1e25424e00a94a69f2b46d41294f679ece0cbc18c8f94a09f466c8ff81dca08710f48c84e6da126425421d8e6c9cbb) (ReplayFast.packedGroup 6 0x1c8210ac1e909f505f64a9830b03d21004202817d042a152c4a2894b0d0a0eeca0889470b024cb210ac21511cd05f60f48953061625140be89508777254c18581ed124505f636e822502f908560d181e90a92254c01183ff002e101410a85610616252c4a2815125ad0c2e2a48954842b152410a86dd12a908561858403080a0eec10a87430b0214721ddc403080a1ce42c1851c842b15244a981e90802100c20288d327a214942938745042a03ac1d88955128a25043ac86850ada4774383827710f64c9c489864b11aa218ca0888be842b06240f4854912a6008c00e8021002e25544a288b50eb20eec34282151c3235ba469c1a303d215244a9801d00420ffc00b840511a6033c46b8955128a22d429d8685230a4f6496948d7880210140ff84f1040615c429385130eaa191c46ac54912a607a44aa8945128e1d64342856b203d234e23e830a8a93234c2a4830a91a70c2c4a5847d11a607a44a285310f1f24dc45a89450346008c00e8021002e020c6b7815102821e3a469c60f061523460b08361279648fa307c95303d2008c00e8021002e251445a88e726ce155c307893707a624141b3876105e24ca40378d6e919f0c2c464c477128111e623c8940918f07a44a248c18d2e1a648c58946917f1a64491430b8a0a07a64a9830b03d2100420288bf282252c4ab28922917f140c185c30b09e6251a0f4c30b03d21004202895b2822249446a821d06c2058445f87df283522fe3cb817f118224bc09f83ad117d2306460813f11d523062ac83d1118d22c6b2c866a9153156426a4547844a0d9c2a340eb8802100c0754773929615343b946bd844e0324717430ba962058c1b5869703d21d8410e9585117e1af442788a911620e041d588c70b4e008c183830a916307a43b0836b2b0a1a5c0b1821d117e1af442788a90fee0fd41d683bd07561d9cb2c88c1118e2404320866b0bc64f9c90a892b00de22c2463c7672d4123063b388db271e238a35ec36b0f36220c0bf832d0d7922fe10e876106d60ffc20283f10dbe1fec09d885309aa22a629385590aa64c2c475489b8b4e008c18288e121c6247234dc4371f0515ee109821b115107a60f488c1121a25ac46c836b1252169c01183ff080a1d8434d821d11de15ec26a813b0dbe31dc1d583ad0f3624c43fb819307ea590c45f82ed05e6246c47d889b046e0c122bdc21d06d624a4293855512d2515c2bd884f0f36220c0bf832d122923060f4896b11b20dac49483ff080a1d8434d821d077a23bc1f886df0ff604ec42984d50a4e1554985896891133c1cb51483da0e6400415390c08af30f041b38ec483d307a42d3859b0b4a16848db883d11ae231c3ac94f5110215e446a84f311a215ac460885d288a2222460c64b08ee233a2bcc8c729ea221c4298759261a230475f88d30a5615e241ec8c9236e0f049ff87f70f36243c41e88ec921f4ffc3fb88830eba1a1ca059582919346dc3ae869a91131b6c46441e9a36e07a446b875d12b920f675f895912c6259c295945683d31d64343890f1f3e58fc34b940b14ea221c44488cf107a1ff4a2381e92976292ab1fc5a70b3616942d0958311a213ccace88d4ab070f04343875907fe10042028a75043a1a44397963f0a4e135409d86df02b613c44a3490f8eb2231453a86970d32243a4aed3ff0fee1fec3cd88530d3623b44ac8ebf12ce258c295930a8d37008c1ff8017080a068cac1814f0d35256625583ff080a256426a84f3027625740b18c76918f169c2cd85a50b42100420286970d322344a0888c6ad4741cc80082a51e2d20ae325882aa31b0dbcab74ebf8a9e3afa61fc401080a1a5c34c918c820b1e3408248c9880610144644929880210140b18161125124563af8401080a1af461f86991251243e2008405121e504448a56a18dd21c82b4fd00112fe42d2075c0eb08e956ce3ae9328a6cf037406d936692b325642aa88ecaae34d6c2af54b18046007401080171add4ec617880b12761492610287549ae700ec2df94b11ae507660ec9248991b16fc646553ba42e147241bc02d0b7220daa1cc8f7083623d29f0c5bf04694d9e4898f9f1281257e3a1871e925324a4a08895e88c31184aa745498a921dca7c9cf932a75225e0b0889727c12326469935b11914636492941112b5462ea088922a1571d7c2bc48e9a15643e418c900c8ee7100c20287728f4f23a43d388e4a30b3d5c766810321f145ce0a3868d2b65152e2a58ebea2af0eeca1c4f9f8cb6100420180f508e93d260ff81f703bd22be7a482f305d622ba7a4c8ab05da23c275bd173096e3f0a3d3c8c1003a0ffc00b88a9010601bc3d38e471d6e12d47244e47896212b472047a787fe10147238ec709763ad2307c017004211f430780af08ee008c00e8401080a22d44a0893701ba08847a4894709ee50446b789230f4e4d9a7a4cebf12960ffc20084050906106c8c4916b0972463275fc19527a1183e23b822908fa00748e481e323863e7c94d93d90c1e252c4aa8937125a14bc1d983ff0802453c8ac84391d59183e2008403080a1bdcab893931296250449b84f1128e120c20d915723123d248c591851d7e00a4160858d2722183aab8c0210b4a197c3328641052a0b9cb4f9571115a0ba4457569f87fe100451e8936aae30bc4ab85273844a0ecc939569d81ea46cab4dd3ef24a9)) (q (ReplayFast.packedGroup 6 0x32c1eb440380820212200c3c115790ffe85290d28777005c37686f1232105f62a192a882f705c4356951a81d731641f6402380463a9c21d9150804710e421b8eae804316ec204401d8876449a00bc40301d6169c2cd85a507fe1684200817b077624dca58801d0c020874202806700de397400b88ff115a058423e890b29461d8c19492b4802f24dc00b801d07fe03ac1dd8601080210140338e5d0b4e05ec01183050042169451e829b238a55e40be8653029e0a54871845e880b05ec49194b1043a00742d3817b00460c1420184050f361fdca23857b077a183a2bdd4b1043a10143cb87df02c2100c9b0872b0679007600e8685002e15ea36bcc952be6329a342c17b003a168412989370776100407586010b4e05ec0118305002e3e7c34280e92b4a053cabc4685880224dc2d3817b00460c14075801708fe13e40aa95788af7020c23e89512962019c0bd84030ec6528ca76928f027e15ec1d6889a8c1f29e41d6890d21c624022c1c76b25ed117e075876b0b36169498a440588064e721ddc01d02f61684128417b81d61004202941102f60dd42c186d108be019c20183ff080211f427e83bb118623dc47988f902c639743b194c306524aea1ddc40108be019c23e83ff25ce194c1dd8a3d04b239721ddc403127a559c1dd445f8c1e230c22f88ca8b0703ac0bd8375002e0074043858301d605ec20084052822100c19f868509f224f4465893b0ec64d3a342c023002e0554a80458381d605ec1ba801d002e021c36c88c301d605ec10e840106ea005c00e808707fe1b4472e8a3d1d861014a0884030b060cbca5181810f2e1e6c41c87f707e21cac36b86850db223dc0b194ba8db30ffc20080eb0da228f4761833f1cc51b5e7cf847b115d1a164ab88f508fa0bcc45b460f8c1e22cc03688f28c1f01cc03788aa8b070ffc2008e5d06563b0a105c76312d905ee2c18401080a50440bd92e71f3e082a22fc071114d082e96284030802082c22f88c3115623cca1c868488bf100c20082f31176229c45b860f1165082e962840307fe10044fb8e79116623cc03688ca82f7160c36b840101d61014a0885a70046007400b808702f6312c973865308fa4c8427e83bb04160e6418343bb81d2100c011801d0042005c98e893d2b4a4d34472892b2ade0ec449f94570a5a1dca105c0eb25ce03a4990865318961dac35183e30b4e008c105811903fa1d541cd8306841710041ff840313ee03ac97380e90ca611ec3b586a3080a50441f1845f04161d543e384391871082e3a38115042105ee00b801d010e100423d80eb0ed61a8c202941107c600840ad820b040e516423e817b0ca64c843aa8349202a069616295a882f705ec46188f711ea23cc47888f9043a1d8c415417b802e007404384030db2569445e83bb119624e449d893d122223943b194a3256a038c0d2817a8777100c1ff840113ee0eec17580732a96245a36cc40307fe100447e890305d627da307c0730c1d1b5e2c1840108f61014a088403003a0ffc00b80870dae27dc17788c3287211f481488f9055e530a36bc40311e60bbc11990008d0b01bc74d460f88363a6a2c1c0eb0d460d722bdc4032a96528c1e089288a97180413a45319d3610dc7504479887210f4899445f88060ffc20091271d32409c12c943888070d9446643bb91860bac462435d8ed618043694215a12a13f20f4ca07140506d63ff9363253d05fe3a2872082fb0ffc20090431cd9054621e90968283062c9be40eb81d605fc47340eb82fa24b401181e92962005c0d18151036a087c4a9875f01d60ffc2008403080a4d6c4a2855d028214dc7ee8fc309fe12cca08898b124506d6075895082ff08540be892d21c603ac0f485a70046100420283ba81d7008c00e8021002e35bc22f8401080a0d74a08821502fa254c0f4892d128a218c49186e908c215a434c816106c2239c10981410a62062c0bf954f0f2e1e643ef9265067606d417b83ab25ba0e940ff84f10e9603ac4a080e3122609fc3b08a2d1209117e200840506ba504410a895303d2117c2ab894510c6248c45a857b11ce15a40b0836126ce05045a2445f926e007400b808308be08540be81e900460ffc4968945116a1184037815108f2391c0a08e4888f3008c00b81510f4d117e1ae8401080a504410a817d12a607a4011801d0042005c496894510c6248c6b7816106c21184473845f0a6211e43c744618dd21da41e885570e41117e4318569003a005c01180211ade07a44a284010806101447381510316084c0a08fd508c23f2a1aec8c906ba07a42c1894486bb24dc1ae841b128d0d7610a81e9080210142c09189128a218c298847d0c1d08564aa8215118e14bc431421587820d7446389530d0a08542a588cf0dae117c3ac856d08021014383888f1182217236bc4010b02463a10ac8c712a61a143ac821502fa100c202892f187e4d6c4b086db0e0e225444183672ba90d7636d8862842b1004202835d282215dc10a45e78db21b5c42c435d92a6231c2f385352156213c44189230d320d74aea45e78bce231c0be895308061014498935b12ca14a4855884f11060d9c48a45e792a6179c463486382fa100c202892d26b6252a2c1c583237d179e34289548b0705f4201840526b624b22a5c4030b0246621ddc3bb0609152637485e68777504427d430b8e86) (q (ReplayFast.packedGroup 6 0x4a741df8d2b1b3a062e2848d9a828715bc0a18b8901b215c460680df0a4e07f41028575079a590c0f089e324da0bb41198d488287037c3a38205117209fc94e8d72827b087452f41018ade15c4606818d0dc215d45fb820f0aca1fa442e838b0c9609dc98c8b8881b33f8c2b78101178a149c3a3873f01b2304c390856f01be3f8c0808bc501b2304c8508571181a0f4c09e869e81b30eb42b78571181a0634370857517ee15cc60387510aca297c0b1821d27fe1fec3f981f3292a1fa406c8b888203037c3a38205074a0f3c1e68d7281bf15c42b98143183e037c2b78d6f181a2d542ba818b24da184408082b30d1e08ce2848d448287037c2b785711ade30345aa85270e8e1cfc2ba871d0a5208cc0a1926d031508ce06f873f0e8e149c38e85292142050a0c5c18b046634ac2f68d11055a3362119c611057e04020c5cc9118be321415385090ef9040667d850919fd037e2b885751bde037c2948101028715bc2b88d6f027a3032080cd6f0ade15c42ba8def01be35cc2948143160e15cc29381fd040a307c08089c303b904062b785730a0604ec3a6835d0c02040209ec13d01f613140c585091be20c646b4418b9c060c646b541438ade15c46b78c0d16aa08cc09eccfb0a1233fc7f184c501f5037e2b78d6f14be1d1c39f85270e420eac37b856f0ae235bc606894f129a15d45fb8b550ae6301c2b2816303162ae41e88bc5043a0d94370818d0f562e244178143027a2acc0a282f70a8a495441f87ef01be07ca417c56f0ae230340c686e1043a15cc60381630ea2159463b954f12da1e5a0c5c5730ade35bc60381630ae2303409f818b1b460d944174da38cca002a3d5c0e30f564dba6b7c5711ade368c6e1c36514b9368e6b795950a4e35bc1a887470e7e1d3438e86650da535be2b88da32ace35ba6d1c5270e8e1cfcaac4c0f93ce14ac4f045298ade15c42948c0d182614bc5ff45299b4614d42948c0e9b47300c2958bfc94bb3f2452e4d738ade15c455bc52d182630342998ab88a5b14b455e852b156d14b62968539181d35be5a9852b16b130ee701832f19fd03ee55980fb19a52ace61d8d79062e34524e1d19b09a91a7e2b8869f156614dc4e14ab3956e14a45594d658022517268ec5af0b66345234fc56f157215bc6d18bfe8d3b1a7c34e874b122e50ea682c4a70dc61c82644c411081e004491b41058436041261fc0dd0c960bb416d4c2d8a2259aa383c68d0a761c1a1b5c36b2b452f8610e876124252b8617682f315c12f7e08f84b509152eee26193128e630b6c398936e9747058c36f4b919dda3c5418c8f24968b430c800831921452bde72993dd1ced29e67c88f7d06323d7a53ac38307a9151e3438546945b01bca80406380c63472503c0b105e249d2501c8fd03b9262e49581dc8c4b02ac312829292db1fa406c496ba916116431087228d271a4c9eb4969a0820c6c80b496781e600924b2c3a904220b8498249638a562bda4b0c0cb018623aa4aec09f185902f61588103005a02f4928495b8bf60eec4acc9390341255e1cb83d892ab24e41cf81a092a71b9c38f49518c9657c24a5c09d1ef1251ea77866a928b3a4c111410581ba058c03785a7020917d60a2836502c63dc41f645f3808e04b426581548b1717d42c585f28caf17649d74017802e195a4a0c0172d2d24fe00b964a927b005c6fa493b802e585231dc0170c7524e600b96368ba7005c2e940bb802e02ea49bc0172c79076e00b81da9263005c9a2492f802e4ac2496c017274524ae00b939e9253005c92e4925802e4a32491c0172879247600b94a49237005c8c84917802e4d6248ac0172751244e00b95169223005c9d3490f802e5762486c0171e65242e00b8d64920f005c9e24905802e50b2481c017256d240600b925691ff005c9d548fd802e4ee247dc01726ad23e600b92ea91ef005c96c48f5802e4b2a393c0170e4d23ce00b927e91e3005c93c48ef802e49a206bc01701ad23b600b91e6914b005c45248eb802e47a2473c01723b1009600b80248b53005c2d4460f878e54ac9b8860e8e171fdc3f987e30fd21c2a46bc8d723992396902964120f25482471ced7065e3c4a470ceef1e05236e37e858c91b30ac41598f4691af0ac41598f5a91ab00d4682840891a737547ff415982b20f62467c21d1f3923361bf88851111232e1019248919312b46b941d9807a0762463c3cf26fd23161d58f6091870f1c6f241b78dce06da460c0dd267122be3b088ae917f0b8c45548a7813e229a447c493111d22ee01d93e0916f16ec9e048b58ade32220d2c09f034922ce00b92e8915f0dc4ac248ad843a2e42455c61f2459229eae595da91370dc4a7f484d8796213244ac2612499223e2cf95d68f0710ec3c147598eb254d2431c3712a2908be1178dc290b30d8491f483986b651023ffc7612ad91dee2db862a89b33c141518eec88cf15b441394450ef6136423347c7806a51a23d3c75d29651e6606e93288f1f13e41c04773920e40fa39acef3053e3fc2386c29b05623c22385cdd706751b663b093288d0b08a42aa81dc8c1f1c34394870a8b4f106c413883908ca1cd4a5d45a58bae09c495e45a189c2107a2cdc0a126a115ee6988113243e015c02a88a28a872fb4555853317d1117e2df85b1201d0ee65f08bbb17ca2f7c1dc8ba2880b07e410081dd03be) (ReplayFast.packedGroup 6 0x98c1328e5901fe40f267dd02505360acc1589083224638ec79548d399f6234a6a2cd451e0216b477f4d458b6616e47ac4d3986460c9c8094d2ba026472c87f4d299dfa41a48064d1f91d613c268ec7110ea9345649c851c921f029c4874d11825e05ca4e0c2eb138133fe168839305a933ee197965093d727ac8724cf5a01a41ec15390f690e321244384cef8b72000a438d4152181211e423887099d316e42de8fe899cb50bc6e54cd9825e07f2669c0330bc93336305952499833f54197905492b71d44182485b803600642fb895a9033206442d8f4d054a426242dc2a7057e3c3222dc62108b5146628c88ca84d709ac1fa481f9272148a2c9c3e1077608120f9c5b50c160fec284866f10b6164c40f877903e532de194832b1f2132c61fe83de90333bdc82882ad1fe91e8640c87a0995b05e4131807a995705a409c48a58a9e229264ec76b0c024bda292c01f033a485c2924c999c2a0e8a649d4f324b6406a648c2270e8d25a67c989691ec9113e22786ef2c7611d2642c5c5002d31f65c0825904b63b42639c38d23c931b62df95568cfb018402e81fc824316bc25f8120826f04dc33e94be98bf19bc5ef4c3b8b764bf261cc5db2d1e1dfa3bec77d17eb06ec0fe498193022fd47f084b91f812fd625684af1f8d26064c08fe49747029c0fe4b81a02643f41308e8a88ab115c22a86210a412ace08a873e95330b8cad54a7583fa24ac1184a5da1f6437421e84371d1241d48724a4f9e423c6c21e84371c4241d478e49658cd20812005c00b12c9018e00580628caf002c32b4a038016280a2bdc00b0af5270e005959a92db002caa9494f8016599a4a6c00b2d012406005967891fb002cb3f48f580164122478c00b1a51228e00593ba9123002c906485f80162e0242ec00b244120de0059568905f002c64e47ef801653723d8c00b2ad51eae00593b28f53002c7ca4795801657da3bec00b1bd11dde0058ccc8eab002c6e443fd80160ff2242c00b09091d4600593868e9b002c9f9474780164ff239fc00b120104c600581308e4f002c47e46fb80164e22366c00b25151a7e00588a28cb3002c44845ed801623d22f5c00b257115d600591ec8ae7002c393457180161b322b7c00b11e115960059218886b002c929423180164822108c00b23f90816005875483fb002c10841eb86a233d46ff8a9882cb002cab5941e82af002c0dd9208801b002c0318430800b003400280b68237186c16382910c4a4cca07fc05904e24d02070c6d1298103661ba85028017002c06c811b0f3e055c06c811b040a059407f8d15193212dc82e86b10da2038468e81eb19de133465c41eb83d630d421b88030eea17aa07fc15704620cbc0fe80fe8463036408d856f0ae61ddc0ab81fd01c208c412d8d5684631594070816519a608c49678c3510061dd421b81eb1c8a19620b2c5730aea059421a8cb7065e37722b2cdc5065e32c207dc2bf12fd002e2b28d151b520ca407d8d7919a604ac0ab80d90236133c8d8879519261b44005456582ae036408d856f0ae615c4674832f195a1594674832f195a036408d800b2c3631ca2b8c0d902360cac1968c990ae2002c42f8c5e8ae30cac1968c9902ae036408d856f0ae6159636884cf09fd08c606c811b090208c410244d38b621bea0abc5651b26055c6be832b19c9055e2b28d9301f6356c06c811b19ca0cbc655812b03ae15c46c084d3008e055a2b8c5650e7e363c34f8d1f01b2046c6c98ce5065e32ac0eb85710ae603ec6ad8c1f1b1212cc2f68c6d05a229d494445ed8aca339407d8d5b1b260cbc655812b01b217b408d473f8aca036408d8d9319ca0cbc63e8caa8d3f15946c98ce5065e32ac07d8d5b071a342c2cf8d2b1b0e036408d81d702561a7c3a88d3907aa0b141638c6d1b1e02f461c803f00b209c448393428d3f15946c980fb1ab6036408d8ce5065e32ac005812b18da17b626791b0841f007c14a40fb81f60c4418a8d1481f70bdc10785ed01f51a3e008936c841f083c6744611899e373a2b2c0d9023615bc2b885650c2234541908ce903ae1ea2308c565064a0c746d485ed81b2046c0eb87b08acb159468a832719311596191832519a514a6406883117e912365278a510a562952233c2b304b220da225c36306ca28521c5c03f029d083e1078da9062235e2119ce5f08b5083e18c832b1ab908162b8857301f6307c61d8cc083fb15bc2b986d10a0507ce225800d0919062e2d880390815050e9b29556820308745d140df8da20e0206cc0df01b21d1c080873f0a4e190439140d98202036429381fd040a15c42968ed303be04ec52e821f02c6579c2b88dc301b1040606f81f307a603642b88dc301b2037c0f983d3075615c4a618a5c81b315bc0a18bc501b2062c080820f1821062e2b7813c81b307cc2b78143178a0eb406c8571181a149c0fe82050aea07846ce926d0315083e0f9856f0ae230340a18bc5031a03642ba8bf70ae6301c06f8751041e0f4c609875d28862ec41c582e71712038c32585290a12119c11945298ade1d4410782e717121d346a482eb160e0dd41ae438b8ade0f4c60983ad0ae230340c686e104ee0e2c3f4823394be1fcc9ff41f381be149c3a3873f1ae6190438e4101875a15cc2b78c070d2e0d9c3b095cf02021fca0a1c56f01b215c460680df040a050c6b98ab9079e)))) (q (q (ReplayFast.packedGroup 6 0x3cda686cf410b6633544348809065e3b742098f370076102419284b31e4e3cac09b8f3a8ae319146868f2b0ae20cfc7934403855e0ac479e82650ca60f946cd8767080608ec47c8c638ea23c9a201c63d0ece099432982b1055e0f942018e251baa10ec79c841f0bc2318c93b88f89bab096c4cc4dc98256256a6cdc2af05623cf415082650c360a646c08f371b3608dc2b886449b8b4e0c2c54d9b84b60ac41578403133210f47124d818b8a1912201c25b05620abc02c968508063ce479b843713330bc44cc4d7d865e3eba6b7cd6f087a459c1978fb89adf38fc1978eb29a1b0c947a04ce780863e4a4ddc25b04b23aba386c91d0add15c62cc8f411e4e0cbc8ed8edc85430a6c1578265262e1c34749908d0542199470b42a1a336422c14ec03b04b6173c21b8da484cb26ec6b78265053235f498782a1053a0adc7fd8d0d0ae10a866b78d7d261e26ec132829919ce40fc15085711fe135f633289ba9ae701149fc49bb877a35bc6b9930f053240fc1508ff10f5e165c81e8d7d1cb226ec07c9309206600bc67891b5206926ee6b78d73261e0a6481f82a11fe21ebc2cb8d7d1376368c6cd4d7d9ade35cc9878d7d053a0adc7fd8113053236026c5c6cd010535f66b78d73261e044c6b78d73261e0a6481f82a11b023fc26bcc29d056e3fea6b9cd7d1ade35cc71d919b1b1635e407c8dc5053a3fe472885b104ce10f4017847b1d264a9c7fa4dc59afa35bc6b98e3b2336362c6bc80f9207a39646d185b104ce00bc6e1c47b1d264a9c81a4d7d9ae6044c6bc4d739af235bc14c8d870e6a4fac0098dc32a5235f415a8e1d1dea099c21e847b1d2635cc77b4d7d9b8635f41744dc3853235bc39a93eb04ca09b4a024da989d210ba6d2c5b11bed1cd639a829d056a3baa6bcc9bb1ade0a646bc8e3b2336362c6ce8da3053a3fe421e8e509b4740f421e8e589b3b4fb49c24d799ade0a646c38d791afa0a7415a8eeb1c3a4fac21e80131b1f54a477a4d7d9ade0a647798e59053e10f47f890331c0a4faa6bccd6f053235f46b782991de60a7c6bc8ff09b1740cc14e8ff29b0f40f415a8efe9afb0a7415a8d791dd535ce2d88cd5281e21a26b7c26505320abc14d82b3056235bc6b990911b4a3cfc2b8d5db0f5e165c3118571298135ce3328d6f855e0acc6be91651ade35cc0898eb105320a6c84887af0b2e4c248a9843d005a16cca1080f908f63a4c953915c9afb0a6c1578d6f1c76423c8cd908b1ae6044c735843d0b66096ca9980f908f63a4c953908c9ae735bc159829b055e0a646b9909122ca1ebc04f85972612454c14c89bb087a4e147584d7385360abc71d919b211e422c4dd8437087a4234735805b1ae535be6b782af05620acc79f82990e1a4fac00995291e6e3cf412d847b1afa389421e8d870b9e3a4c79c4d7d855e1c3414c82b305623cfc9f5801304ca09b46be4d878b66361c2f74d6f855e0ac41598f3f05321c349f580132a523cdc79e89bb087a35ba6c3c86910122afa6b7d3ed1c49357631a824f1aaf1d1ca004cfb849e177c1fe8dba98df0cfca47426599f609946b78d5701f231bc6ae8e591b0e38ec81f8d8f260e40cc23d8e931b1640d26c7cd6f0532361c3d7859718de33ec6c78d9ba61240ca6c3cc6f1ade33ec14c930f27d6004ca9490331b0e363e6378cfb1aba396481e82751b3535766ab8113053235bc637930f27d6186c0098019014e0a446ae8d6f053231bc98793eb014e028c0098cfb19ce355c81e81172a5207f48198d8f05d30ba45bd4d8f886e363c81a4c6f9aae03e46b78cfb04ca0acc6378d9d1c763ac46d1930722a616fc23d8e9329b645726d1cd6f053236743d7859719f60acc6378e3b1d6209d48b28adb087a4c248a94d9d85620acc6b78cfb05323cfc6c38cfb056231bc1598f3f053235bc9f580132a523cdc71282751e7a366e21e8ada98df355c08982b1056635bc67d82991e7e4fac30d80130032029c1488c6f1abb021c32e8d5c98df0a646b782b319f60ac479f93eb0026355c1328f3d0b6631bc23d8e931e72335443488092a522afc79b4c6f99f6355c14c8d6f27d6004c0518f3d014e31bc08b952903fa3cdc21b8f391b1f1784a7d4d7dad0a2b6c79c84372a523cda6abc2991ade33ec6be8d5704ea363c6c3930f013e0a3c3d78e5913764c1c3349033086a10e46c9cd892069363e14c8d8705660ac479f8eb10532027c14787af1b0e26ec983866922a610d421c915d1b13139c20f4d878bae4fac30d85c10032029c14885a922021bb41d24d7d853235bc6c082991afa35bc6bc930e9afb0a646b78d7d1b0300f49fc4d7d853233ec6b782b305623cfc6bcd3ed27d50c9e19390409adf33ec6b78d791fe20a8481f8d811afa35e467d8ff1053e044c7794d7d9af233ec7f882a1207e35bc6be8d818cca09d26becd7919f63fc414f95911de535e66bc82b319f60a6c33290909af333ec3868d6f04ea01640898d7394fe1c326b7ccfb1ade3fc4150903f0cca33ec14f8ef3054240fc6ab903d15b6466c819843d282535be67d829b0566424433282b319f60a6c848870d1aae423c56d919b211610f40898e6a9ad717ac1294d698fde034267dc3e719f535762fc85c10cc61bec2d44d5b822609d26abc299132933ee67d82af053a0adc15a8fef205e38ec7784d4982560092132ccfb04ae) (q (ReplayFast.packedGroup 6 0x45bc75d84371d8105467368a7302a239ba539c437087239c24d8c6450dc616a24ccc91d0da5008e0118d9b22991cfe4a788fd0c89134e054840c896b53bca1d42b7a876475a013c767004e19aa157c3eb0ea20d2c4a785a885430bc4ac742658142115c06a859d24d602061f581fd11da1ea2015c7650e3d000614c800114e61cfc0158d73054209941f282e1055e134c4cc82b7207e40cc01c89b10bae020472c8439206a1684a7d964d1d2640e481b845d096a21fc400880d23f640ec3b980d293630a8414c800114e61cfc0158d73056e40cc4cc95911b450ade4cc8a73053209941f2800100561cfc17082af05c635cc15082b7209626c40408e650872414420f84e70cd208143118c4d190b0e6c46249b1854229cc14c80010e7e00ac6b989992b2254224ccc02b05e22732189c2ef133100ae000811304ca03a4539873f013e0a841f28299236a00ac18982b71cb2321481a9307087240ca189c1131cca339c82893070872412a015ca73053209941f2800101d21cfc34f84d3236a11f408980f905420c4c72c903f206a00ac678903d260e40cc2db8cad29462f5a189ca73053209941f2800101d21cfc34f84d3236a0b8c08a811301f2027c15082b71cca41440158d6f0bae19a46bc8313018a224c4d886e90e3d0c4e1f280d51afa006c03082430e8e217418990209afb094449588ed03f935e6137940c9adf41b413392a70b564c245bb4c858226396408a903d1b4610ec8199035008a3212673c1131cca04548369509087601148288c8581aa107c032892c98b7006c4984b8bab4e0a5254bc4f5083d29ce000826505321994539803d02264e149fc809b263129ce000919b0542099414c86531b620ef472c9033207a368c01785b104ce2a5c06880d300862e2c5394bdf840207e40ef4b8b8542099c000919b206616c414c8265005e2a5c06986531b6203440218f650cce0f9494a81932082316c25f8021063611fc400901708ba1dc41cd94d91b26081254bc0f91b8529ce98b9319040207e4a1b81de91ff1d0c39c86d291270f141e18aae8ee7073c0e181fc8e7f0a846bc87728e6b0ff4927855a8d3f0454673466d81d20f94062819321c61d1c47f867d11d63442269c2a11ee60adc7b242af813e1a7c9e340278e961cf43698b6c80030a84987800101f246d43328d87055e3bdc78185af09a63874133843b254e009c0178d8e89a70a841578ef309a60a841578f031de6381c1968ed4856b1ac41c042af85424c3c3328d87000246d407c82b5206a41042d782af2a523e9c0138e5904ce121e21d92a6855f0a8498786651b0e00048da82b5206a173c8198035086e0bbc6d2412187860f14539400185424c3c33282af056a0a8498787350c360a6477f80011c3a048421e848682430a849878735055e0ad430d82990242121e77a95291b02004c21285c50dd2199c5c5840e82430a8415782b51dfe16c4132930f0e6a000470e826707ca0b8c3338f03090e3bdc0908cd4890f51fc20f8e931df2135c23b85a11df619bc25988931002200c418877517be121c2c58ed50a121ac491c8efc824321a409088090f62224c2598efa824300bc43288690ee22024a2d88930242135c25584b31daa4acc77d400185420abc15a8eff261e00047d38ef5086e3bdc02d93d91daa538c18f8ef080030a8415782b51dfe4c3c7d38ef50b6219b477b82ef19aa2194434877110123c0c39f845d000204846178ed48e7f0a8415782b5261e19b47818eff1f4e3bd42d88ef705de33544348809185e50dc76a955b186919b615082af056a5a1413684d387ce3bc2157c2a1261e199415782a1261e40f42699035087610dc39f8e5889a70a8481e82af0e6a099417182e1261e186c1f2829900ca178420f84d709a6368c81985c51b02321406b866724ed134e150930f0e7e0a8498787350c362a5c2d4866d27b251f47b2903909a64c445ef4a9785424c3c2e2904120664f64a3e8f6520722a5c83f921a855f0a84987866505423bcc1578e5902062732157c2a1261e0abc39fcfa720650abe150903d0e6a3bcc17782af206a173c01a8da4855f00d42d8947f1d2640dc22e8093080e200440684490b1e3692040c03d04e20202150c73f05660abc14d82a1212209941588f3f05320b841f281152d06339e0218ab3129619f239fc2b3055e0a8414c82b11e7e0a6c848826505c20f9406996830d3f027c34f81c700c21cfa201c17303f90a86332840323360a6413283e50542100c17082af013e4e144dd8ce722a245546b78023229a46d42f094fb0d3e35f26b7c09f270a3a9c01685b31ade03e48da92a7229935be9fc80431af9339e15082af0532100c04f938519ce008c6cd91b51add366e8ad843d1d5135be9fc80431add339e14c82a10806027c333929504ca194c30d83e51b3619141fe85df0b521d448718ce69b37366c14c82a10806027c94a8dd50732064c673cce701a93756201811504ca166415082e1252a0f9433e81fd15663e4c47a93989b3716641508265055e0a64201809f270a26ec84993f90086266411b83051f25316e1148c5a9a1b0bc44e74c63a24a0cbc7d149b7936e266a201c2650ca60a8430d82b1055e0f9420185c10cc6175c63185a88ae3501414a44038542186c15882af05323cf412d8403236a3ce42b8863d1a1a10ec21b8e25289e) (ReplayFast.packedGroup 6 0x3a8635382049c0f1d0c1c8834e9a1b0f94173805d1c052e5e02e82509407006450149b7942e04fc53849a59c0e249e6868b97087a249a3e2c4f700c610ba2c5c0c51af90ae64d282b90566162a344c017136e02241708017136e1a2497b876b0f8a39943b3876d07ca000414c81170a0605c475081fc9ccb0dfc4428848936f005c73289b69daf158c2af84c126b526de14c89b69d430e4c1eb49b785de26da732c7c50d124bdc3b38001053203a498083de8f8b0a64000868925ee1d9c750809f270a1f147329575039a1a2497b876d0ed60f9417095df03f9399614c8017270a0f9407491b5022a07f41a288ed1bfe01145398af08f8b005c34492f70ed60dfc14c80010ece3a843b68e651bfe1f14b484e65802e4bdc3b5888506fe1db41f28001075646d408a867d04a237fc2ca930914e6398ea518af89c4f140c1c68e0a9c2f3bdc1024e0785620ae492394c701152bee3b287948d13000476b87110e2e186c00b82990d12109400c8e648d13005c0008ed70e2e1c4414c863d0c360f9432982050d4e39d41c08eef1be20e341e88e7507ca194c10286a723ae005c1c08e271cea005c14c83e50ca6081407c80e9236a3c742f58e170022500434795291cc6381c8d78afb0d123c1a796ca952bb93c761f28de49def1ab42814ed785de3b5a777c5751bfd3b5e00b8299000237c41ef83d7072a36ec76b80171c4d3b5e32983e501d2089c0fe867d04a20d34769c667040939d632983e50ed6247410247c585320bc44b789a10f8a265a732c3e50ca618f46f24e2785e2266a70bd2bd022e0d340fe4e038bd609426f2c2050bd61a9c128458b8b163bd2686cf431e8a10ec7134ca7868e081262dc34503f930d6ab98ff281db3bdc14f8ff4802f03b497b80170eda248e9908879a62e11fa146ce65234d03b600b8237047630d443c8299051a4c64076800107ae248c9c291d7111130d614682370476000414c83d70c6e3bacab04bef897626025d4c981097e4b4a52ad53d05363814a858e1c92fb50dc0ee428d802e08ec98c82010ca60f941468767296a4bdc3a888f8851b0a3400b82372632080497b8739075207943b6873b0ca650ec10393171d2625f2146c01714aa0a6498c805d01da07e41009321262e0f94000828d07bd29560008299002e08dc99093170ca60f9413a837b0ed61b246e18435249e0e443768d811c8a50dc23f84f909ee34342508a55019a3ff434682f113b1295664a92af13020c5c3f6428b8c2e076637685a8802f07643b392f70c7a186c32983e500021c4410286a705323bbc14591cf047608e400b9277084a004c04181171c2d0a2e00081d90ece4bdc38d8711053237c4777828b14061d9c97b863d289e18f430d87670ca60f94102891d0d4e08ec17088f924ee3c747014a038022316a3a6cbed0e9a2fba354d2770d5216a23a6ca552aca2ea2146ca7f01060054a1b8a0283b3000414c83d7072a0e4c145828d071a0f7c0ec8eef0ca6095411d8237047221e453f8083007e0104434874d095619142d58c350d620d742ee8408986b3bbc11c8a7f010600fc342804105c208ec00085031b5a01a423f8ed7236521a615b88488e9b020c00a8a7f00020a641ef83e50e9a08a42c08a028e9b194c1f284848b173bdc21b8efe83b33bbc3298237047621e40ec943b022639ba0ecc0e900020a641ef8eef044e01fc1eb828d0516379420f83e50ca624c4098874d072a0e3423e82550c8a3b4c2d584850a0612ac26a86b103b2102636b8ca7192a32f42c588691012102461a8e74842b08542824f2b9286135427185029e4f10f421d916b22e212bc8b64f1d8b12140a78ac39507ad3b5e32983e5090a168476b84d49e2727944ba883913893c260f68bea9e0f540465392a719793bbe14c800104ea08dc1bd823b0ca60f94a1d861b1dd60f5c1ca8dc29dd7194c1f2863d0e193b5e1f281d103fa11fca7d91b29da717142474ed18a6a4bd2767c67f0262124c0b94ec18b1216042798e029d7f14042c484eb03f93aee3d884d49d6714b4a2b4eb18de216a2757c7b102624aaa754c71904093a861c981c107b53a6e74d84bb097a44c274dd12b097e4512725c4b91f51390e32b84309c8339047e28e4b08723f3a720ce41087a10dc7214e419c8210ec7df46ab87aa0f7c38b895b29691a9e35586a70b512c4e27184eb03fa0e4c1ee81a12532153428e482990522c4a738d09301a205cc3f746218c42081266ccde50a05243e4878cd891b32364a884e6fa3ae2122736d3171d2639ca735c495027129ce72e82b314e5399625f84bd22f5398e72f82b11e61397e813902d086e40a2722d3171d263912723c7111b85391672e829b02a138be64a9501087a329a712c61b0b51386693b85029c2f0f941708df1084a07f470ac01f02e5381e79a82b1206138167fc829f1dfd238e14d82b111c5380e0fe850111e205cc09884d49bef13ac2814de587ca0a544758de49beb1d340e481bd080537c61c98de9814e10926f2c39303f937760fe84eb02e5375e3888717040937561bd8dc38d921b3c1024da587c222426d1c67b0de9366e1778af09b27099c6d24d8fa44e140a6c3c1612ba535e674b911b087244726b7ce231e5a10e47974d61814603da678c1ff1226217a482c8e7120a02b2673c1cf0452140cb3a8504995b23ac6b04a739d9e))) (q (ReplayFast.packedGroup 6 0x1b3452a46f19cde005c2e0829b0cba198c14c800107d634742fb86f10c6e1c32378c5c10cba0f6c32286f1112134762e095a70c0634743224e6f8532500414d8a11002e29543d7945f2bb616742cb8669086a1b143014a55ab8e20a24fcca5517ad16fe2dd85bf13f241c2728c4e908e90ea61d486ed1d6135fe0508474992b32f464a95011afe375665e8c95087254026b1c5d70f510f7621a83dc962710d41eb494b8086252a4ffd47113fd2b6e0d2889093ff0694aed889090533944785817910510a6e00b860100020a6c4ff847d0a062a561f581c1017e0314475897c93ff005c33280170c0211f428180170c020a645b6847d0a0a0a6c54a85fd0bf200041ea83e10cd211ec08a810d13fe10d43a18df70ba6189c4be819f24d910d61f0820503b310d40ec49ff834a027c5898204934b189c2e9429b802e1804332829b046e09bc737429b802e0a6c33482990c022db40fd80010cca474c471820508fa140c356837b1cdd236646c84391e7a236421c89ff05663d3215cd12f1d4610e489a429b84e2005a076c665002f0a6400b829b132a03b408989a481db0a644d2829b280a005c07691d30526165cb428adb289e0ae242bd3eb1be251bc07281fc81db0a6c00b89a52d0a0004a02966301da2b6a352c68f27b1126e3b386a504090ba69138d628537005c15089a502260a6414d8b6d134a01fc00082e90ece19ac38d87112a52215c1f5847d0cd601fca94810f040a126c79581290715215e14c8b6d0ece11f44d2810f000219ac388871b07d6081424d81bd1e550ba614c801705d2474c4d28e01022e33c400088e3053611f4281810f03fa05c45b68dd5134a043c08b8e010532474c00b8cf103fa05c414d8e6e85d30a6414d8b6d134a005c00082e911c64fac6f8946f01ca11f4333849b840a045c6fb81fc85d30a6400083df0cce089c23d829905362db44d2807f00fa0004087847d0a060fac48888ef03fa02b46fb8def249e0f5a14dc9a502260a6c79b86c906ea1dac4d2807d002e000414c8f7911c60ba4700943b248a5a6408b810f0cb2215c4558a87258623dc784957f003e3b3c2ae890b093605ca174c299002e269403f876b1e6e1b2414d8f7908f6000431e93eb0c6e51bc9bb801f23e255fc72183d1029e1b5c1744f79934a005c00091d30e220fac102966901da0ba214dcf370d920dd43b589a500fa005c000829907ae0f7c1138f0902260a6a784c43507c2238c149838d2b76081400f874710ae3c2214dc9a50532000479b83d707c20f7c113847b23a6064c36483750ed601fc087865f1baa493c1c88def120a084414d4e438ed601f472140eda3a626947d380ec9e6f1dac4d2807d002e30d2786c0591ad5381648881dc986b4bb436986a304a527c609884a891c7188c70248e1825e256a158c6f32a0d03b64f88c35086e03b214fc94f0de90a6e7fe88e311c20a7c7f640ed81da0a6c1588f0c9e6b1d9c3354f0b9e16422414d902e9e170acca8c4e71839a39c2784c17309ca242a70ac0191c293bbe8f880111ad51a9632b84330d4a23e24c8c13f132139b66dd86170c8a1ea41cbc39729fa4a0a61acc3505360ac47854e05872a0a42539c7b12555269600b89a5054127c6702829b05623c3a4d2c9a514e64c04a2c89f108fa089c23d801700020a648e995bb1156167433593fb0e761dac656d3d528b239b2539c017134a089c4f880bf018a00040e08e0112fa3bbc23d829915b629cc6568f349ddf09d437c92f928d539ce5de8f09174929565d08a4b2aca2f624f8c2990002269423d89f103f6199c9ea94590eee390c00b930101ca598c7398a5515b539ce00b8001134a27c49ea81fb28b21ddc333847d044e11ec14c82751d2639cc12996731e6139ce1ba83471cdb140ca8d850509e232c62628f3893e3269423d8001017e03140e089f123360fac4be8a73802e2b6c6568a7293e300044d281c1018a005c05f822705320fac086897d01021be479b8dba934b005c0008299196239b47b888570c9a39cc4f88293002600648f88d23134a2b6a739c29900023dc400b95db2802348c7398ada9cdb32c432f847d0cce005c00083ab05320f7c1ea95b10e2218f431b83fd123a1a9c1bc8eef1426528a4a3c76b128d390e7219673086107ee0fd820d023132c600082991ef239b41ea829900023dc4326801723a64bec6584e6d8cce197c13a83eb00020a641ef87110c7a18dc73685eb1efb1c341bd4f7985320004a008cb107a93dc63358f618ece0f7a658c01700020a6413a8cb1068e0dd41ef8b6d07f932c612994f70bbe32c27acc59526113d1e03184329e8b19f41254f43834a0e4c7984f3f92fa1fbc0d04f3d8562543279cc22703b93cde1f587110e2e53847984e6d80020a647364f359e6a39ca539c0171cba29cc14d8e3b02a13cd63d780451e67165c8f84e6d8e221c5c7364f318bd61ea2754d49d060939b61f5834706ea2db41024e51a72e0acca824e458e263aa2042cd0703f202124bec115021a07f2344cd0727aa4c041138085ab7616743d440178002005c72286892642280c042803d23a6394401f931903f2080498b829912fa0f7a728c7671e621c442ba4e458d12005c99083130d1239b498b8e931c8a466c52aca5505620a7c70280ed08763942736c6891cd93cc632983e51e5f18dc3b3863d0e22) (q (ReplayFast.packedGroup 6 0x11f432f81171f4e043c721896506a20dd472383d707be1d1c47082b11bde0b0c6fa86d7062525963b5860118691026485829928de013c300865f081209d41ba8e4707be1a269818688881309b420444ed8d4205ca204c299121637c4087946f022e07f47d3804f08f6390c03e847d0ed618043588255000213b410a8237212a2cbc2558d1111e2102234dcf8d0d363e12485c04f0ed6180414c8d1b28764bdc32792c30032242caa082749217013c300943b1a3611f430f82990ed64bdc543957f2586004c05d847b0032007c90292bf022e22fc361837507be05cc27a81551c0a156c2728fcc8d87180425a40bba57e1dac92283d129de414ca9380bb1216243436148dd97d62e944c78aaa90f32ec46038b890ede2fda15bc3eb26420434157866704ca1c4473642afa57e099439e87671ee20f5c3a391ad193109961f58d6b29d23cc2040cbd516f62f5c6758bb8809f0abc15b9321053211f40868115009e199c32f82651b7602041ef426587d621e2027c26508f63a4c157811508fa0adc99082990a06237454a804e8a8714b42a148dd8ece19ac41e94f729d24be241ec17b188d0a8600089ec84cb17e42fe82af056e4c8414c866508f611f408681150cc219a428182650542020605f81c1018a0202132c3eb040a174c35686271ad6004413247c9800220f2157c7c9055e199c23e847b0cca07ec32f82750a0a21e42818e9327aa0a641bd83df02f632c4a0848798e2217ac46e418190f223640c094032aee304a46cca63149207b4521487994c23044acf8c14855f09b415742e98002345c9fb8c64855f043c08b87c90cbe199c23e847b00fa0adc99082991d260fac3e5823f0a060ba40b886ad106e504415781fd040a23e4a03891325051f2e1f582532ce635aa3e4c2b71a350bbe000907321820ab478b42c380fe01f448880ad11dd0ade1d58001053209dc15b862928de37c443c80af1c760694161847d046e1f243e587e310a62364177826f06a2466c000865308fa199c4be91b5040a056c51e95eb14822e94a798ba691b338ec074809f0c360a6403f811119b121e615b829905de21e4a9688d891bb386447c48d98cce197c30d946f11c656ec102930106f659f431e86a690f309b4177486980723d7a42bc4ab09090bbe177827510ae03a411b8653056e0a646f8946f0002199c08b81fd23ae23845a2485780fa0adc14c84ed91c651bc333865f022e35ac102834d10ad0bbe33282b7856e54b4177811304ea0adc11b85fd05de044c12a800123ae430480085b91cf203e498491b5216a27dca1a90b685df0adc11b837b056e08dc8eb8870856f0a6415b82ef1c0213b4a2f8113022a04341c981fd10931be41bd44ed85de11f4a198e01056e0a6423d88e30a060dec0b88829071a57b4749951b195a13b2414c2910de319641eb42ef84de0ade15b8d5b05dd0c4e1058bd685df0adc23e8e01053209d4438810f022e33c40fe850302e2475a15bc2b72b2a21c215bc2990bf217f43348d072bb6517c1c98435022a25f41a68f4285671a9c1a7428f82c251d4a0d40ed8da2312a000c0ed0001022e05394ca802f0a542eb959680031bc41f2801700020a64329808b0bf617dc3b586c50ade2c4a045c08b051e0e02045c2b7002e0acc36886f107ca0acc14c8017051e022c00082ef0ca602246d8881515b620a2178d6650a050ace14783810002022c00b828f01120a645b689951b6220541778829034a569c9208313189a0e4c1c682b3244e140c280930708ee160426a90932b122372159c28f05de022c00b85e300020eac14c8885056601bc03989a1132e0874aff42ef85e2022c177896e8de30a64147808b13291b1e1c683030b46313215bd59510910a3e00b826f051d0a6e300837a851f0a3c00b829b053218045b68849046e0ada147c29b0532022c147876d002e18045b68db101a208dc0698001002207040e690930d8e0adc78546c787ca06941708ddd04090ace72b82b31d450a3e00b826f053608dc1478299002e18045b68868851f0a3c00b86010536022c43c80010382022cb07829916da0f9400b81a505c207f46fb896489db49141ef43dd89da0812150c5fd0bf21d0c49483dc8537022c150428f8532034c045c0170cca28443b58017051e175c32993210536000414c808b257a5014ad4879481170a3c50891b505320a6c00b876b0bf6194c07483e50de2000498083db0d8e1a8ca87808b1092004457291f111b1284600b828f08fa4c84378829b00020a64ad38a111cca5014713829494ab382c2814a118de2005c2eb829b0c06170c04591b511b2366a147c0170cca284400b86f10cc2474c14d801700020a644718a55280a36941474a5580020a6447186f1002e07ec4484a1188fa0a6c5088ae32b62578400049ff844e070406287771af9125e24b855e8de31bc414d83810de21b4400b46f18de203a41f2829b002e00044ff8227017e070406285d70cfa35f24ffc6f105360a6400b800107ca4c8432981a5013e175ca0082510cd208143ca834d2b4e532c4be43db8bee164c2b783da8de30a6400086f103a63cb2378c6f1002e170414d865d0cc6000414c83eb1a3a17dc4ff870d0c8927fe14c8001002e0a6c3318d1d0cba185c44846f18536000437881c1044e284414c8017053600041f58a550f5e27fcad34a559052) (ReplayFast.packedGroup 6 0x157c27c85608977038c44b439794de285457e884d15f1099674f914104c240aa090c121053202ec1328dbb0f061dac25d804f0002265c23d919b072e1b4c35186a1085a28f45478af0872f0a6405d826502420fac32f87830ed6013c3648dbb040a0adc1cb863512f9265e08981208e4f2b9487a4121853209940908727053202ec1328dbb009e0464073899688071b342014727853202ec1328dbb0f061dac25d804f08f611f432f8fa7022e5014621931f05d22a1c10286d306a22e9c1ef83d703260e4439386d6974f00041894a87809e1e0c3b587430d4615d2132ca87017618f43c187110c6e39d43b582990cbe045457d8264950f02ec31e86370f061dac25d865f05d2391c4cc48cd83d650723c1c47d053202ec46685c5056e1e0c32f80bb07c6199c70b48cd950e233425d804f16db07ac597c38128392a1e46684bb009e0eac000847b150e2c4e7498a3c95cb3a1421d90e08f07013c44288cd097603e423e837f000242fc8008e79005a507428184d70f06477c85b4ae397422f6441c8a4a95b7194c7a548c9a16a42e485e90a3217623248004a919e4a263e80982a52101233608980bb0cbe045c08780bb0cce0ba40279405119a16542cb898f15224c849a14a918532022cad481fd069a0812466c0bb009e199c23e82e905320adc1028a91091e140c35688cc952318dc35385749423401486f8319214d27fe1f081fc8977199405d428d89760a324f5d083204a0a9c89149e9854e0afc78749a182f6140a03dc893032601ea4acc43512b120a684482a322450a46311829087b70f8c2d486a70ea205b2150c6230409048611383de8177013c23d847d02421dac15083db01764c84414866b0c9e043408a811307c6000414c8a11139227a44f989a113d610ec5438cf71aba2da431a83d5003227fa543c91915f127b61058af89053346c05dc3db02421dac14c80bb013e4bdc961866a81770f6c090876b009e0a6497b866b2586004c00c808701750f6e09082a10d460f8c00082990cc220a468d89c907b602fc06281c111da25f2414c2a102421dac3308795009e0a6431183bb189a0a4414a82430026021c41482c2854304843b5804f054222ae97b95e30cd50a8602788ab05320454089812108f6000498385f7152227244f68a8705421b4457287c8952742cc80082bd21810f6e2fd876b07b52a4614c8121115619844c449a19342348a543d2a3134353a400649898d8a1daca3885931122188c62648ab9a3626844c480bb82421dac23e82990586516497b866b0c9a22ac9618a872afe089c00980bb07bd262602781210ed6250414c82c3152626245484a959dfe0ab47fc4a93ab2e56a2548c661112129560318da903f9284e7998292934304843b58941131f013c95e4989800231946a882bf19b5227e1f181710d5a07f43d7c39f04091bc65eb8bdb154e14e49648bd68d3f10f47444571a19e39ec21e90c4890f2f643438bda855f227c4c4412182424c843d7898f021a045423e847b009e295400089c905320aba090c7af131e15c4027800101f246d44d0838128660a648da809f1c02043408a804f000203e424381eb0de21a7c5098a91024203144768746952350cc3b383fd25ee4b0a509c09f009e0a64a2f8c4d048a090c32c858b02411bc604f8e0128661bc41c9897d11da21dc0628f708de31bc462649a186f2121c0f58a12890f40048608e79216e42fca0e85b9090d1ebe4c7847d08f6013c3d789a114ab27b400089c90a060e040b89227128a0e3c4be47af809e569c086811508fa0a64a3887af189a2a4447ac8f514a92a462eb950f0c62355a508c001152527d680190cf1cf6098434f42a1800227ac4fa82a108722a424f6c0011a2e35441538cda934322141bf87c8931f15c4027829903f64f54a2c82c31a36263c2ce861f2b4e3dc49808777132f03a4127498f8ae211f402785030532346c1618381105221c41c6922723ad20a61ea9303052115c608b810f022611f402782c31a3615c41f0839303fa0e044c788708ae3044c68d82c3009e0a642b894331c020f5c4e58828931f577c4424571ab4e15c2336d2950c3638ec04f86450cda596a4b7c23f081122363b3871e80f70f141d78bc0809f0ef403d888d009e03e412a8001236a1a7a485cf81065e434a34fd003219e39ec86385b3090f00b4243407b84de223413a8665111a242c13a930708f63a4c000825501f2013c4e4829907d6043434f83bd00f5259672990070872401203dd003216643448638e7b218a3e042dc8179087201ea485c88d009e03e412a8001058611ec3328e93077a400c78c90cf218e39ec2d98029090d2236089826d009e1aac00091b90d8d215e8079007086e4012363d003064a434a26cc0011a2e0a8c66d42a980021b1c26c82bb05523faa26cc00109b10ba614c946f05d11b1e00093f48d5700048598f1705764002204c6370c7a035c75042c3800222348018f19057e434215bc7110c2e1912027c04f0c021aac1f5827506ea0a64161840901f20954000847b08fa043408a865f23363a4c15b81a50d3e1b1c42b8b2f19291aae08982c288131dac3008113257e4bdc13a811506ea0992161c04f0ed6180414c890b08124c8417482c328b24f5413a865f06ea1f2c00d87770d550b0e03e840905d24c84485804f0ed61804000829908f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d5c5aa8a29169a2cfc3af94a929462d440bdc3ab02f61c92111c47d023207ac3b3801707c6013c3358409048a0dca07fc47d04aa2b6c23d811904aa005c0f594050ece088c33595a701fe4c8477b83fd0529088e12a8e930c7a18dc35383fd0a060e0411141eb88fa013c08c836f03d6194c41541eb84aa07ac08c95a708fa005c1f18395021a04541cf932111ea31321cac11908fa0e54027839f01d24c042fa439f809e0464426439583d6046400b83e304aa013c07f932108fa19a408994052b4e37ec77b8295007e08142fa839f072a4dea426c47d06e72d5c514837310572d5c5aa8b1705d64a5a2facb5716aa2d648c68a7c86bf140c28284c5282107ae08c825503d6013c1b78b2e83d711f40f5943304aa11ec7498119009e0d7c1d58505184e15d653e83c716b10d7e1b785f483d70954a028119021e045c00b86671b764d0c9908b79052a227c2814121872220ba08cc1190cc2005c35183e30242196408c85f70bf61c32090c1190bee17ec00b86a30ed60f8c027847d0cc21e540f5843502424c840748623189a246ca2c93010ea2312c1a889888243005c08c86610ed609542fb86a30bf610d41f19341003604820f5c0170ed6046433087950bee17ec3518255280a10d407f93e326410486368882f02d9046600b876b04aa013c0f5811925ee19acb2a92bf08fa1c7ca77924507560d4429384d902423d2c7458e53067e57a208cc01703d61a8c1f1865904aa013c31e847b08fa197c57d88fd07fa1c4437186e711fe1c341af8e9310c20d1412282490aea20ac2098119018b089c062482b85d655e458a411985d62a240118b14818b031408691c2818b04640fe80c5125515d659f8a3d267e13d4415435f87c6501462181170226043c02c884d0342316a0f5c0170ed6095402780f908f60d7c2ba92f70cd6595432781eb283a3a4c127833f068a289400880e7082228c426888c513e915d61af847d08f6005c351876b07c6013c32f894f1b021e5447f8e93068a28cc0748a310aea089c0f583e91cba008c1958c7c8aeb03a408c8db10ae928ce027801708fa0d7c3b586a307c6253c6c0865f0f2a23fc19f81eb1b760954127801100360354113814f1c5e0fa206ac0e70032004443a867d0232035414fc195053d28c61ef8c9107ad289651e8b3e86bf005c12a9405022e043c1af85758ed60f8c990865325ee1e54212839f18b623fa1afc76b04aa3d2c9a18dbb0cd5009e36b8b42802f09540278a2506be2c4423e80270bc61994ad3857505d628cc99080170dd222341d594a3146115d6512820b14de2cc45b88be1168d009e588847d04aa0dfc1af8767009e289465682eb004e28cc990941d280a15d43748424995b082c85f8b710bd22d1a5f0c07317c12c461af804f144a11f466f8b110cc232b41758a33124a0f944484cad9a6e319649288909623337c1af87671622009c5d3c63d0c6e2662588c47d009e28941058b54946728945888763163d0d7e1af804f144a11f44c4cb5514fa55bc5ac43e9946613621afc47d009e0fa4517825506fe0d7c1d58227144a2e9c1758b11264203a45fb850513124b6c8da825528665074613c2270226280c95295f503c607fca8d49898b2a165cacb86310e8e0a521f4c47d0ed60d7c0278a2504aa2e9c26e83e905d62c4499080e917ee250497b92bd13124c025fbcdbb17ed2c4658f8b1114462c5403994ec97ef089c99080e92b2e18c43a38424974f2894514820b167e08745988b7300e605849af435f88fa013c1af8a2586da0d645124a31809e28c45b8883916610d7e5d3804f1d8a1fdc3cd8a2906be2cfa5d3ca3116622dcc0b0875d26c201cc5a3435f86be2ca253dc3bf14f52cf61d68b3c964b24944464ae58dd22232415c82b06da0874039820b163e2d845b580e30f2d2a1e39a929a905720ac5184a6f841628c2529c15b02c21d1c5928b348e471d143914a3fab322dca517c7610eba2dd214fc2031196064c14f479782c61e5a415c2250ec628bc511882b144d28ce5a583c714f520ae4158a2a8f2f060c2d38796942b309c91849a5a9462dc21f7c76107dd224e3a189a48e0b140c356898c86df0dbc1b68a328cdb0fac2f545f59452530c5aa44d9a9462d1a151c77f282104860918a3100e62b5205dc21d0be902063ae870526e24ffa03dc36d06de294a027c0bb0cca224c54380bb00f618f431b8767142a0484027829908fa197c08a80812642313433686e900223c72040c65f23361d9c0008e3b147e13641518a6f0bbe17ac1fe86e7010129be3b3840904990a8e0008a6f05462a3e83b843d1cd129be802843d1ca5224e05d8665150e29ba2c5c70d25bd01ee05d8665142a02ec027800105322a1c8cd8a8f28de38ec04f80e914de04548da8dbb147a224c03d867d0b1529be0908a6e951f2a1c090804f01f24c8400083bd0efe27d2543c113142b0ef450a80bb02421994537c00101f246d44fa4a15942a02ec31e876702420aa430d804f0532197c02c8a6f0dd23c7467d4a6fa80a109250ac0bb0cca02ec09082a90c360ba4027829908fa199c32f8117021e36eca028295257a227c2818795073e23fc31a81fc932f0bfc1bb489795fa2be429c8a6e909b07840f1803f12551e0e49b851e875f0ebc1e18aa0874f30b4a45419d874e065c4ad83a2833706740cd86f48ac3) (ReplayFast.packedGroup 6 0x10d412088fb032e25f48d683a081cf0fac08a810d046215dc426851307d2039c296851909a90fa635883e9043d144e289855e909b0fac08a810d046225f433e88eb02e60fa42fa94568ebf1f4c00b82d506f6005c3e9876b0d9211ec32f868903f64f546e1884d044a22049a686ed249e1d7c29692e510961f3444391db074209dc44fc3c12aba0efc4a88ac0910f3214166421f843e3ab2440c84d154a1d7a426c65f0d124f54364876b002e1f4c2bb86bd044e5694afa8a8701ca338a41ecaa528ad04c603f88e711d604c427847ffa6420b1c97b47d387561d7a3ced3d525f11d7e1a894a28d1309b41bb45f58a4e14b40cc80e68ac32a7c55781ed153514de5ed8bb90afa2a9a25ac0a7052d114e9698ba91d6d039e2bb80e688070e6c16643e993862312111c01728b20ccc168421fa2c240ec1ab915883b704c448040e788a614d429b8abc818b031418940d58ac23aea062caf105d62dea00bc04f03b6262406a81db018a1d9c00b80e707c611f43308ef702f724a410240e783b6035400b85e3018a013c23e8665145224a410e888d07562694a5195ff1661005e06a85e303b6031400b804f141e2b5c3b080e7158e11ec23e8665159e2b2c7498ad52952528c0bd8ad081cf013c00b8a0f03b62b5c10e80d50bc605843ff95ff110e22043ce87df150503560ed80c50ece03542fa847d01ce19ac11e8d23107a140a073c65f0edd03560ed80c50ece088c23e80d507ca194c97b823b06e6140a06ac1db018a013c23e821f0ece523c1f580d5257e3c3407340d583b60314111847d01aa140c1f587670cbe0dcc2ef824107fa1f2cafc901486e718f43b388f901ae49da111c1db002e013c23e83e883b7013c00b80d5018a2b3408cc601096a1d9c5d340c5818a005c027811903b62ccc11b8db483b7031400b804f080603140ed85e3023211f43299321002e013c2d28a2907d208e428183730446213454241db818a005c02781db080708dc56641db82320314074847d002e013c28283e904721a240ed84028d13035413a437381d20f9411386891b6224b20edc21d145e019c08b811300fe0dcc0ed892b16e22cc4afa83ab1071100e0278a2887d3283c56b8ad52aca2b1a10fca27147e2d1a08cc017009e246c08c80c50ed6194c06a88ff0f2a0d94027954682330464062876b08fa194c16b80d5002e013c07c866b236a2de46c088ff212a1e5410f83e921aa397c17a87d30f6e22ec2ba83df2235087e0628b791b020f948da80e908fa4c8406a804f044e2fdc11c827500ce2444201821f11e2243c36b40c588fa013c4698989009e2d540278a29043a234c06285f50bfa175c33486610bc6528c3af81490d2210d49da41db913e528a062c8d3009e28a44b781db009e234c23e8a3314622d54027801708f611f4566823d1d260faca51820b075659549da8575237a26841a480c483b7013c469847d14520fac00b8113022e043c566896f03b528c606a8017009e2b345188274947f2d24ab28b269463013c00b847d11a62ccc56683eb146128ce469847d01aa013c51982750be928ce6dd83eb26862624518c10f0226045c0ed4989945225be1b88b5683b7076c5aa48d3802e013c469891b8c022b32469c0d50bea234c25a48f5822e043c0fe48d38bea1dac06a8dbb11a608f461a48d384a6016413a489f94a64daa10fca2716962c9c5a3875d06b653b208cc6010be9035644f821f01aa1d9c2fa826f04da11ec749847d06a2013cb2a837b068a23d408c489f843e03542fa865f06f61dbe3b383eb12dd1aa63548204843f03543b385f504de087c11d92f716f23baa10fc04f08fa17d413780d50ece0dd4136847b1d260fac10f8b1f168e2d84598876f16d6227c95f96551ad6537c51e489f87d61a845a3865f07fa391c27a8b3d267e008a10fc04f0bea09bc06a876706a2087cb2a820a843f013c2fa80d507d6197c31e8637123a1c3447e83fd1c8e0904514821f0bea09b41f58351009e528c9ba87e7109e03143cd815b27423d2206ac5f501aa08dc1bd85f5047203a4329932105ae09bc136847b1d260fac00b804f01f250ec59f8b791b02191451e8e5d0b560bd43e987b7046a06148d48ab31c8103562fa826f04da11ec749847d06a2013c06a889f068a0cfc59f8b5529460eac46988f52caa15d48de93b491eb1c1451e48d381aa17d444f847b08fa08fc1a3833f04da3a4c1f5801701f2199c43a894f0b5236042d585030a0a504425584c51929227e06a837a81cf50cc33596552b92263451e40d58bea09bc136847b1d260fac027876b06ea2cfc06a92bf2caa35ac51e801100361044777859909a252fcabc40d5809e17d459f83751b76094c03085f501ce28c400895290cbe1dac137826d08f63a4c1f5804f00461b2406a82270ae915e63b5894082bf1a1c0af8578909b087ca798149109e1a64441960d166920ae09d88d283b71d7c3b08a2900fe01f40339403251e056c09d81fd1462076c4898937276a3aca3d7c3c122251d7e5ba83c1134917d600b804f15990e7eaa4830086e70dcc0b08b3114ee2cd21b9c1830f361fdc517954b147e0fc2111cb71166228fc41c41eb8cce1ebc94a411984162d1a07fc3910605005e12a811901fe005c3308b6c802f11f423d811903d6005c02782230bc619941b943958cfa093a1b9ce9306de)) (q (ReplayFast.packedGroup 6 0x24b20cdc5f90bfa19847499307186e140c4758669106e16a4a41819b24da067c1ec419b912625643134181802e031c06085fd0bf218e41649321122e23ac2e98493291e13c2098c8e7002e04c40c04149829221e20c0c2d50756560433f41318cca03a611180b31ab603a447391d711ce005c16a83ab294619fa087c8d914c103a611180b311ce005c31f810f264203a4140890304ea01fc498847b1a5e140a087c2230166356c11180b304ea088c47385030166043c08b866708f625bc00b863f289e01f431c948f04a60fac2cf85df0bd604c400f819b060a07f40ad901523ae01fc033862907560b1c4828def0de630b409d818092df1414473c2230166005c455c69d06b918c61a98365148116962fd85f70d8a0fac184c6610add088e455822306124a8400b80c90c821d9c1f2932126360b1408a950f0bae18c400d89531e7d0c264558017044611ec2d2866111ce49044b788c70d7a5354a8792db0036170c184868f1baa27e24b7d2a1115525461e7829691cf1694455866103f6319411145a58b4a22ae00b82230c821d9c45545edaa364912111c22311ce543c00d85ed002e4c84162931b0ca60f940598669125b217480a4927a04a42cc12c8e96923704cc0fe491187d6224244bc89728ae2be22f6c5ed002e088c33288e726361af4b4348e7a542088a452c62305a1221e00b8283264117962f29391246522061ac8a428bdb169411143e9a9462c1a111c2230226005c06480af0166233458389b71616499c5384223802e0fa416a8223002e0f341f49433110e02cc3ce888087d30fa405986670cbe005c31f8639044617b416683e10a061aa41cd90148bdb0fa444380b3119a005c2f68222910f005c111931b28911e763b586d28bdb0f342f645138ed6247421a42238166005c11188870192229444288cd0a261e72469c3c11615221e46988a5044602cc00b82d5119a0eac44348d3802e18e445282230166233444383ab154a0b34ad286bd01ca0a5a452c22323be016495e92a50b2a167ca2783030dae12ea443c88529461e72440c0b3119a17b243ccc11255a528a36ec53917b51adeae68aa28bdb2214b3b4223802e1dac1f4866b25ee193411180c92c15088e3b5866b25ee005c16a82d107b256ac11394050445144e55294a287d302cc00b863f0c72039e3b58998816711f400b80b30a92518c00b80b307d2031c23d80e706f61d9c32094331c024bdc95f871d20a6171c28985ec87d3005c059864128c61adc00b80b30c821d9c33592f707d1144e38f871d07a6144c27a88d2816711f405944bb97b22ee45ed81ed174102cea31887906ee02cc36e810d022a044c23d8017018e030406480e7059e0dec74992bf1c021daca1d92f71e6256f454c8187033e0e6425d48798dba11ec059811306ee005c74982c52642043408a92bf1c02031c06480e706f61daca1d83d91e6256f40cf838f030e12eeabc84ba8f3b2ba45878b0d03da2bba36ed463002e02cc31c863f0dba197c333811301ce0324165930908f63a4c3ce8881117a21e4281488187d6031c06086a911d60a2c4be8241032e23ea43cc0b3002e0b2c16480e7019218fc984811308f63a4c3ce87c307d6197c31483511b861b540a8868900451e76551802317ad1b7692180b30cbe044c00b863f26120b2499082cb0c5203240738351117a0df43ce83e10f86370c36a81510d121b720a8d1d502a11e765518bd70dbb523c01140b388fa02ca2b0c561155902ce07380b318262ec452f8ab90eba361a344c3c1077e2b0a059c0b3002e0b54059837706f6089c07383510c5209b40fd93d50cbe07846e185270daa297c609821d0782221a059c0b30d1211ec1bb80e706a2005c07c86dd06f60f64300943b26360f6412a82d1240a0e3474994f71dae0044347879d09ea2294440479da35e13f4255879d23e216acabc8f068f3b2ddc64a46dd802e02cc3448377044e1af41bd879d287502ce344847b03f60eac0738351002e18a431f86650cbe123c333932106f61b246e186d501660f6492783910dba13d40a9933f1c5e239a36ec8bd10f205465f68543110d02ce34481fb0cbe005c1bb847b0cca3a4c1bd8dc30c7e123c99086390c524f541d5825501ce0d4402780f90346089c1e687a90b3e1d7c99f86dd124e054472e8a3d0066024405987890f7622ec11a804d0b7a4602487c3eb11452436113898a8dbb2fb45f18bbd12f61b74346884c91cf2fb45288be32a462aaa3ffc7ff002d234e43c8bd69103220450648a598262ae4a918bfe910f1d749b9488194d248ac53344bb917a2aac8ea8a51174a2f745bf85430ada12ea426c75d213a49f23afc017079a569437a88a50a9e05348f5467f9762297c41c8c10873f39cc5f6429b927219fa073c3770536005c07386410ebe031c064876708f615dca1992bf1c0219ac08681150cb2193c1bd871f079e311c1cf90532a4e16a448685128ebf005c073864106ee0dec32186530a920fa2289c4fd0aba34bc59643e985a2087ead5801929ed039e1bb875f01ce044c00b80c7018203243e9810d022a0deca1d849f2b7a18043b592f728761ac42bb8017009e0b3cad591b525f23b5c0cf83990a5a231410f40e786f6005c3af82c9264218fc06380c101921f4c1bb8351009e1dac30086c9022646d41f5847b1a02197c9848dc301ce) (q (ReplayFast.packedGroup 6 0x7ee5668b5513560bcc1054181acc22b720adc32906563eb20a8c0f703f904c680290dd057e3c6a085c0011ebe3e3c15f8ed881db0dbc6da40e59f06401418b90a6818326fc06040d5a1be40141978f82818b429c18c9004818326741768ade8167285c5848b03115e29c200bc47d002d021e5848687161501fe708836d1101013e5ed8bd9154e292c5ea82131321005e00b804f00fe02cc0c086a3018219041f186590ed6031497b92bf0cd6193c38f83cf010e05b41a883ab08f61c74749824f0022414c0fd408780b2531404340c5830217ec2fb80c1009e1a8c1f183088183005c06280ed009e060435180b300fe0f8c07c815b08f6197c06a80c9018e0304165919b050e0d44476897d1d26039455282eb0046225a072c04f0302005c31f8639032e042c28940d583021dac02780c50cbe1e5423d815b002e18e4076807f27aa3a4c06a859f048a0544072875f05fe4cfc09840e582b6005c0a895a501ca089c02781810d46035412293d5018a197c3b58ce32bea2a1a17fc04f030202cc0ad94590fa6312a0a8c04f030202cc0ad945908f63a4c625835101da01fc07c815105fe59dc34482ea85ff05440c080b3009e056ca2c8c4b117a1a8c06a824508f60d449ea876b018a197ca5186b7249e0e84296827725ca212c3e6889e82a30604059804f02b6516462588bd0d460354122847b1d260d443b580c50cbe1e5436a862901da01fc1d583d9249e3acc0a8957923fe04c206ac47b009e06040ad94591d264f543b580c50cbe1e5400b863f00fe0f8c48b8939106e13f417f824f0022006c3bb91f1029e035217fc18101da013c3b580c5002e18fc32f8795127218e4289847b01663a4c625835102b601fc07c86bd0ffe0bfc55182eb2ced0bfe296883c82b7056c1a8807f016603b40628059002e021c01f863f289e46d446294a30dae2f5a0adc04f030203b4351879c818b03b4027818101661dac03f801708f64bdc335864f0d4605b47498f4b16d20174ad2868f06a255e406240ed8cca060402786a30166005c07680c701821b4414340ed81da056c03f801728b2019c16a83ab05fa528c52f954d18250bf61b28363142d03b60c0804f016603b2175c9f513763964133903c8513198433488ca850f23b41a74181816601fc02783811b1d03a629b8bd68167060407480b30ed6013c1f186a3002e032408680c1018e23b408a81fd026623ec143866b067e53ba143c76b0cc2216c10241fba94604c60988b06830303a4059876b03f619ac326801725ee250403f8181044507ee02780b30d461dac07483e303f5088e1688149052d07ee4a080170cc217ec1028751114a16a2098cbd717120bac51e411189622fbc8bb40b388f6013c0fd80b3002e030406388ed07c60d2c4be86610cd20442059c04f00fe04c40749433002e07ec06080c711da0f8c4be813311f6090c11180b3059d088e09983991b7e12d2059c1fb0262005c063804f018223b41f1897d071e02ca0fdc0e9009e005c09881490165060600c824e82930b441c682d48217092447d40e9809e0f8c00b863901d21dac0a480c1018e23b431f86a7030103a600b814905924c84027863f0c7201fc1c0810b01d1060632f897d0223202c102410b8cba198c2eb83da81d3005c02783e30292030406388ed00fe0e0407480c90c82233414340e98222042c02c80e903f9052623d8017009e05243328639030218fc353879c8303088c00b863f009e18e4353864107c6199c32f8751040a245c0c0824503f50a1e5c296768447005c0a4863f009e18e4353864107c6088c1ec82ff072223dc7694223879a02ca0fdc40323ca1bd42928ce282930cfc0274131870201fe23d804f00fe0dd40988017047a3a4c0a488fa830310346f7801f242d04c6098804f00fe0dd400b847b047e08f40fd8916826301fc1369459026211ec027807f06ea3a4c0c087050b8d060623d807f009e08f411f83750446005c027807f06ea04c4a19847b047e08f474982d505a206049ea83e30cb20a1c1ec85051342053479c41818302088e2d481fb8a06223c2824181851200940a4c503092a5042098c26f00fd02ce4a2850280ff013c03f8017047e245c31f86390d4e0f8c333865f0ea20d746c7407f80fe013c0988601016504c600b80c7018223b41f1943312fa08f41a780e9826623ea059c04f002e01fc2819227047a23ec17e847b128901fe36180b300fe01f40278503002e489c168847b122a2512059c54b009e11ec28186ad047e251413a86610bfa19a421a404f8166088c47380e9002e1904098814923ae0fac3b3847b1d26140c0cd80c701921bdc12a804f022a043411882750bc624a42fe8661111a1aa41d586050302534415c85b90c5a21cc3de88bb030a3e920cdd30704e9052609880b30446005c07486410ece239c12a804f03f651648eb81490bc617f43308929040a140c44684e70d520eac1e98605110e06046b5801123e235bc15c8a6529a10606a5188dc82931d9c3359433257e2c742f641318226088c03e801701d219043b388e723ae04c42f189290cc20b541f5820507560f3c1e986910cfe22f40a44131a5ee53dc33540e991ce475c473822301d2140c00b81310182031c05988eb0a0a060498380c90bfa17e461b847b0cd21984086897d1d2620dc2d4890304a6006c0cd82c5050e) (ReplayFast.packedGroup 6 0x139427181da9a5f0d0c1c882049a57403464690d89a3b0f841804d17991a436a4abc3d907c2255a688c26d0bd524ee992893a9a0f09b4b424cfb89d2140a67bd0e7274a3a2a534ca691e3533d676b8aa499e31b0c1bb4ceb805a01d266fcb93291d336e215850292af07f44ab820487370e6c0114cd9a5aa43d2664c4f327a532c6361837a93d7071c4f54cad80d211d264ac33f1921324e63e906f1bb6399a648cf690e0d316e62d8f8a990b2f140f68c1298f3479426a4c658b0204421eec7b107b9318e133825b1cb5316e72481031dc9310e80190d311020cbc25581531f0130de0a988c4985b435c86f84af21b1309e98b80692d390c461ff83111ffe0c548094bf7aa5a0e025f7c375291d2f8680290db04c239f24f8c14d13e120de5a588c482df0fac2cf816f106d2f760798252977b030c0658024976f0cfca4f4127abba5844094812712f92ea680190cf1cf6431c22180511acd2e960818f0297474acc634859f103d2e56809897f21bd054633e834502a12e4e98b8e929713094c1ba824e96f30dd43d448b391660b9a5bbd00d21ea09847424a21814a103250ec43d1ccd0e761a08343073a232c0fe43cb94e20f2c585424b8efe092caf1805d08e9286e5108a1b0a5628724b3c0ef12cd05fe39e817e86171cec185439b87360cac72e4b7589ee0e025b6c1cb037e07f25a5c01328c919e638786792cd90f76b10850f07ba2cf21d8caa707622ee2597d033220a0c648aa439d83fa0e744964b1f8dce5a4a577caef163d0c46188832b1d2a098488b4aef95de2cba59ec7b125652cd6756914f087a4582540ca8128612cb69a98b2c966329c429d8b0a965f41148264b2da2ea12bc8c04b1fa0d6557c8234b1da34a45e4259919c96232e4c75a84af1d7929365268af300da273a586c73b16190e8e3e189fd07460e8433c9542961f065428f4b0d8e861d2c3544aef897212b48324aeb8e861d2c3a786a895d31864b19413382660c1256fd03b1eca06b477946f191f61bc2317c8af0ac5101e0e38d6884d3101c317425d84ba09a4833439b9d862e548b8843b2301083e311839b041e217256ec36706a62eda56dcb072b7e2c0256bc01908492b46b448c12959f430485a900101f63c5a006c47100192b1e01c802f1c7d1c7e06b871e95870004ae04ac1a9d6163255ec0a317451676095882e8a6310b4217859d296d11e627b842e803b007423c8530905312e437e882895670004ac34aaf925249124a6c4e312992aa64e682ed16f52a8e21e8d92953f1dac54dc017153355f43354a93877a4cda544c42b09f92a1e06980d1003239c2542d54522961c048a149b7873626da541d3c90ab529e653880b1133529de3b58593105d29d630e925e8303005c0c04a6f89ea3aec9e94a699e4210f47104a67813635fa414c82910fd299600b899a94a7005c4e64a4183a64d4251fce9b1f4a392c7d642a1a8e20a84626401da25a007474c4489806a1222519ce1f228d101e912840694631ba41ea4a2f899e158a4f5c14b0376018c0124829a44a1dea155c829055627aa506ca57232628ea503d42f07b127fe3f780ce93f33a944fac32f1c7927ce3d884a08ce3194c33849f18296241a4e4c011086526fe99a82348343006c0d046fb95d61bec94c49bb9c42003c74149b78c461bd24d2c66d072926460ea80d29303005c23f497b8baa3d1a48acff71df60ab483146c7a3721b1c48a41db83b607f24b7c5d72c3d068600c81a10cf925a67448e53057e3882155c2ab057a3fba414c829205d0fce00083f292b34d0400d8dbe861f0c3c7ff494198c64092496c12f060d246e0008a92922b46e4859490b8abe27c426a4905875a0f045e448fb97b60f1c55348e782462f5a45ec8bd0865238647090468283058c0a048e1a2fa0c6488548dd8782300a46cd3ef2691235e46b832b0622443246bd04d062a4062462c8c512d110061df8400917b4a1432b48af83a207140fe48a5839a07040fe482b90563d7a097c12f1235114e1a28a748223114c4c084bd0221227e6f685a32a7d076e28c81da912f0ddc42d484b9f0a212c8734133826604bc4ff830291270e0442dc85b05d5223e30e8458910f12548394881a00650fc8624621949a04fc554461d8c3a188243cc60d1fd5216e69c8f5f064a3e42425c32f200d20f6804832f1f0d20ae19690129017089c47e475f8ebe403a3ffc7951c051f4e48590028f3304b41c5477782920c1a1b4cacd06d228a23afcf8d065e43f2383c82b14f11c16ac9837e8dbf11a463c931e8d870f8c75046278506189a35bd31725325a7225ac19309691a265ab8a2919262d52174c2e91bae0aa233fd11d224210dc88d407b80f638a2338c243120d1956802862d865e437a313c2450b5117b600a92c0845f19c411745eb802e02222e9c75d0f31171e000965c8b271dac2c9457591ae34aa29bc00119e90f0e1e18a068a5b0f2c3834141842e0502292c00113e509ce13980de8a270ef42ba44dd8c6e3baa104c20911c102161708084894f0004b2a4495806a3322249c00113910bd600082f481ff19ec07f444f8caa113a23ec2c71be111ee28684c70b2e116400f8599094d05062b4814087330f2c8b9438f843a1b7a0cbc197295506d617681b486df0f0c9d84309857e299217fc55126b90bae7bf9001065e430a113c00109b9)))) (q (q (ReplayFast.packedGroup 6 0xe7633281ff0aae0fac2c481d307020dec1ce86f889bf11cc1c787690aae0dec0b88b110a0111ce2ab838f0ed211cc26f8b118e3a1e3c13792be89bf11cc27c838f09be1e3c349c23f06f5137e23984f9071e197c204837a88e70e3c6ac93d91696137c349855723fe44fc23986e50dc60a549638b111a362cfc51489ab1c662d3a588c6e30e8a1d0c2ab87110cca470c17482e711f217845888a2488e735645a586930aae0fac2c487690e421c740de842503fa11cc07b865f0c6e18f47978e7506f511ce98b84731ad5137e0e98d1d080e1d2426f469387c2101c948438f871e1da432f86370c7a1a4c095895b07c61b0c374859c8d271da41c786930cbe18f431b901507561c4436191d7168a00045948e4b16ad1a4e1c786650d25253e1f5894e8d270e3c3b48ba6871f1da42ab838f0d2623fc38e4693871e1da42ab89250e390bbe0e983d1075604ec3b485572b2a0bbc2798692871f44fc09d8e270756074c1c784f32b2a1a4e438868b96ae2d4475c8a28871f074c1e887690aae0bbe1d5813b169656541c782ef2b521c721c7d59516ae28a45a98b39169e1d84345821d0ad20634370869307e20e3ca568b290fe607c434893c29d833a4ca084ebf8066520473442e5ab520b941024ebd84aa17ac4664eb982c61d841c74eb7a12607721cec6cd27b20772099c39d02653ad60008b3e89db1e542764eb387ca1d9c102823b01ad3ac60b083552c893ab60b193cc9d53087434b837129212e6e0b18b9a9d47086c037876106e2523499445a781ba49c42d3878c9d430f349a3407d80fa17aa086c10d02ae25f274fc4c502a504f6112813c9d3713f468fc6a11a3d3a4685a8c8d20013a3e13885ea9cff42d480090bd218612e46464e77a1be323480947238e7a1c8a739c0172af939c62ea95b49cdf12b46364e6d840a0d0c4e14e69806608d203cc02d00f1399630d86510d5239849f595bb0032126c23a4e61883e5a7272fc7b10d5212a2726c5811301392e41c8a289c9321649ef91aa951b2a3417689869a275a7423a820103f2081c6898f309c8f42b473b82611ffd390eb2994c91cfd38b6763800f1c593906acb842496232b0c58889ae9c733bb471082611e412c465888f2704bd092e8ef824b129a13c2719c06f162138be20f8474966f2cdc86e4ca78cb6329a714d0df1d1610f487e469f8d3e43726b5c205068e35aa713c5570e49387e0e981269c37256c4624e19925a231270bccc90a0138462ca85991d5122fe47188bf040938161a386c906f5380e64484f31c9927f627989fc9c032d3c5a9852f16b137ee2c08e3096772cec3194de9947a2f424dbc751136e0812470c8e11f05318ea2b8b5497c328f41894b4380022d0a541d0e3150528062dc8a011a65232e1618de90551195e32b843287d32e141f4451b98c62f82054c4750152146c4654be3a9462f8a6dad1051d1e10e48834da19b42489a53dcd6304e918ce86590cd218a18cc8644a6b96aa0ebca2b4a31901a11122dfc5bf23052506842902b054e450a1dac3b5128229aa132c71d14621c9212ec25d04c9146e28d8458940b2bac27849e9883e309a3a0c741277d23867c6843d1c7120661de8a7a8a2f348c51e4233940a238421e8db4826b04d4054851704650566a17815883d327a40f4843b10312a562d985af0b5a41c2377d42f25320a54377851c940b419c8d28319222927a65028a9513d228126fbc4350b3937d62a781e29be3048c4f14c6398c63ae222fc45f200a16cc86d4ddda3a2403a6b7c0012b8515ce2b982a8965f38e46b78e8a91af235c5974da5961e4a0a68ed0931b49256e68e895a935f00044d7440781a6010c203445588aa147a405c973101604426edc4b9095a43ca536cb9726310f2606d80e31359063e0c784d4876b0f241da8a6c9b7f00043834bdd97ba11d20dcc1b913c536d67308ecd06323a4260bc5670ad615b460b4da98a72279a5b4c65316d1369602181549b3719b41294c0f981e278a24bc14b063d0a6e2af84970535364e87784b321f135861708d60965b38fc7dc82611ec92c761f087c3074208040b2425f965a2c7212ec25d1d96097c7304d8f9a164052098c001026110261f1840883d7197c0f541578406055a6c3d3f102b524eea43893a89bf1da426f41218e72048233cc6170cf10fce3ae83f2810b080404242e58c3e0b9232ec4f91d81162e32e858a92d73afc4a1400b87c2002a204c767081107ae10181ea83e712bc0f9477d80861df20abc1f502ad2556050896a814f029c4aa415f86ce057a090c745024102061e08080954700bc5514ba3974616649594d7f82b6476c80a42bb80020aea4a0c3b7159106465a581912be9237e0a6814b0049063e0ef818f032a12a23f3d1c122610ebe1d787e68ae7186c46f9376864f309c9e486b68577404c86982bb1e490b9617295ba86430c547ff431f87d615ca18ed03112fe44c20adc15b063a0c7c1938f64863f0c8418f8f7482b725040ad9031065a3d8a575c73b15d50c76191831d064a3ef2588cb11250d0f7626483dc9afb14244f040ad832202b26b7c32f1ca535a670e8e1b065e38ca6b3d57107b1357617193409ab70dd417194f68497477cb4e824a9aaf53e40ee435786ae43d25d1cc69032a2e8a6a8c239120d0d5e742900d06ae438269cc90704a534de00a953883b7) (q (ReplayFast.packedGroup 6 0x1940d280f91b2d0b7e81190b100ee445c12d85b30002443445d87b90f6e21b43ba923325c24444b26910e834b01dc88b90b10bb644640d28e9500b2408c6bb85eb04da440c16f8e131e510b7e12d85b3000200cc026890910560c243dd87b90d761ad430386090f121f5439b80b705ea1f3c04782de8bb7069474a85db1f4e44322edc1a51d2a01dc88b90b12046016412d85b3000222ec4bf87bb086e1e24404910f0bc259340c58d310bb5069603b91172162000481184430f761e240d2843d1466443488883e72232466c6698f2887cf408c03b91172162000422187b910da492a0d2c077002e408c88b90b10002110c3dc87d504b605e617a82d7155101de7478e95034a3ca4858902304b205e43eb8077221a170c08191f3082600447d08323220609bc9a082d705e905e603b910d0b8642c40d28f291d1e3a54081902304b21e041f3910f00a233ac8fa8fa102f225ea1f3c78900ee443485881a51e523a3c74a81030002408cafd83e680ef42c40d28f291d1e3a54081902304b2000445d87bb0f021e242ed8077221e0194738407780a210e403b45db9e52408c1f3ccd32221069656e90b1034a408c12c8001260e25fc88641a587ce35d452a910f1d26196c905826f0efe477cb2485db05ce22940d282c51ec2329a32dca55221e01942eb84331d260f9c85880011aea440c913948f19be196c0d282c5244e22445994a558872295256ece8f1d292956983910c87cf563488490b107ce037c8814a33887a10ec88695fb221d28762d982611ba2110a4e4c5b3194606124bdc0e12205257e36892de9283143403447ed887a16b40008aa30b1e09a20c5cfa10316597c3f6843728fa443a420d19b1e51055e34780550022055c0e386cc905734cc18487b70b1e357a006c1cd001a2292402c6a90cad1f4e63e851b143a41ba32cc7d3196e20aa2abc67d2a1d15160008acc829b19040a644a98bd6118675e8b9d2d3d0b4eaf28f3485234b340ffc08b0a09073e39d895e83870eb49eb410d802e022c23f864107a60b541e992d1021a0fac0e781c30186194432083d30dd21b94b2781ff03fa11d44b0897a83ff03d4a4d410d87a604320b6c1511e8905360a683d32bc905363b383d3029a19ac49492d0829b0f4c0458f35100a15640a68b2525b505362fd8504811707fc2ab87690e3a022c082c925257d022e045838103fe155c3b4892f0e39022e2ab81ff0ed21c7495f808b0aae005c0ff87690e3a24a4044408b8aae16240a6801708c207fc39283d30ed21c7437184a9148a041469f834f01160a448eb92bf12521f244ca96531cf104162ab8589029a005c23081ff0e4a0f4c3b4871d0dc612a432c84770e9229143738c470116068c0578d6503820b4c4b6820714aa27249b49309260e011425584f30b2a16ac543816d04aa56543b4871d052215dc37b81051466250465e95790a8a33543ba88409393332448081111392358c56e801d17a127260b88e16937f01bc4cd4887a5b619aa045c1ff0aae022c402c3d30e491eb62dc89be820b2cfc5a689ab16a204145144659802a006c849898a895312a484983068953355c0f1408b8ca6005c0ff814d0b121da42ab87250e3a0f44371808b060e328475b408b83fe1eb42ab872507a20f94522865901161da438e892f029a11dc37386e31d26194c1f280170b120b9c3358201040e25bc0ee82d3069e424c5ba8cc9095204443838dd516851eb60ff85570ed21c7449786530cd61dee2e192da8e83103c208859513911c8e4e68bd3297a2f62390d579167d022e0a685890aae0f4c626808a88fb0eb45e1445b86f608f41c0439d919a09d457842d38b1200f40898d8a84073a4c00e408b811607720ffc2030e220f4c23b85890ed2155c00b865f0c6e18f433286c303fe466c827933f289e380c100847d09e613e498c837b23ae09d44668889132a390a0ffc3eb0c7a080c388865f0ed218dc0ff913f029a16242ab8dd70d5224741ce81dd04020594169439d84061c443b486370cbe18f400b86a91bae24741e981ff227e05348498e5f05a722a42804203829a16242ab81df0402080c0c985890ed21c843718e1883ff05342c485570c32471c0ee847724c505360ff82d30c3205342c484771442115c009890e85ff0fac35442d3a3fe005c0ff82d30ed201a493085d107a24a62169c1ff0ed2155c1ce82ff1c6e116c3a093930e4629d48e182d305ce2aca22dc2ff1c6e07fc3b4855707a6089c559871d262e0b9c052845a85ff05343b4855705fe4b1c371871c85ff1da417f44df900a102a24ad3910f8d0e760a6813b0ed2155c2bb86f70e4a1c740e986e70dc64b1c1ce8473985a376c6c9439d83460e742a28845100e21bc239849521be437444e9076892b3e5c45b90fe88e73c6c7828f230c1a1dea1cec1a321b243dc83d84950f590bbe8608f17110e42d20a6c14b0aae07fc2628e37073a1da426f871d0e92291423983d3037a053427c84f30b1258e444781fd003205cc22982ee89bf07fc2628e3708ee37ba239c5890aae1c9457481e0873b522c0e98724871f34dc6e741ff83fe0f4c2ab810d8c821c9205fc043017e0dec1f188ed021907fe00b838f0b120fac23981ff040e0e7427c84f71ab20d14478439d88e6081c0ff8557071e0fac2c484df073a07840218d1d01a2359427984531c29) (ReplayFast.packedGroup 6 0x12f47b64179846e35fa013cdbf004d03ee88085a9047e0c1205ecaeb0fad02de3b0876317d5023e2fa8ad0811b0b544a882d0810311a4726407788d24c7a03ac1132b21017e0498d33199a182c15f8ebf0a662802003c5b3101a21ac9194003800e393c0408fe91f22000402f8ee90052040c0018fe70b5a04747e986fb1f8e57ec2f28fda8007001c7278f9100be3ba40818029000202047f480031f8e00147bd8f7504b203ec05e84391fb651fc7e940058b6e2852001c0071c9e3e4402f8ee9020600a400080811fd233447ba825919d249443da87bb0f721f643c087890faa21b417a82d72b5a3f9423389090006001405b858d0b2218147bd81a703520024046808f052e0a4c03a8383029201dc17d89ef27fd017e7ba805f1f8e062c7ed93071f22000400381791c9d062e0038e4f1f220964000808119d200b411a87b910da48cc7f441799fce2874afd8fd280bf001c7278f9104b200040408ce9005a08d43dc886d1fd2005c66792331fb605e421e84391fce3f4c2ea8e7128fe53ec02f8d65290e229416741799f220004003818b1c9d02067c8808104aa001c727826704c63f9c7d6811b8bae257a040c6651eea3f9c7c88001000e393c22187bb1012020477484db23363f1a040c0071c9e3e44081801701020a643328fe71eea28742218fd30f761ee43c487d5023610f47e395fb19a63f6a08dc10302f102067ba80071c9e19947f38629002e3e4400082270206013450e89930f723f4c13a87d50bc2019417a82d717de35bc1298c6f12e210244dc88c50102287c1eb86d50db6149c64c811b1365001e02c800690571c8c4f34007800e3f4c42080410fcf005c04140079d1e3f9c7ba85b31f220004003888b1dd23f1c02687b910da3e9c3f38fe8800f3e44b42800110563dd47478fe72cd2222c7e3919b1fd250ec35495fb13023f6c22e924b10d621cc40687bd000e109a445c017111620acb428f751d1e22447f486671f22000464684ab04da107c7499095115311dc28248919eea0c24306860b1ef651fc7ed482b9d1e3f9c4158f74911729fc77448419eea3f1c7478fe7053a3e42415c25b1f211fb612a85ea8fcf57ec9198fda861b0c3403b47218c3214346f68463003e199c48046a98eda22c22a9c0d31e310f866dd88750c8a389430c8cdf262e2f721aeca7f289a015402b8772833b0faca43805d00c21dca0c7c19d0c7a513c332865f0ede09d48f8801500260044209818f0ece256c1ae823b09ba0dea1aec7670c824fac3e5948f05521c820cec2e90e36067431b863d06ba154c387865f099e1d9c36191d70a061aa46bd8d91065a32a20cec65f05d215642a9870f0e36149c0c7863d0c6e1d9c32080170d8611fc0ac87e707c206743128e648fcf4ddc1a882a914d51f5e48e850285d3197c1f587d7031e18f431b876f1efa1904332876704da19b42ef85e104761c44374937705d228941cd8641002e2b0a3ebc65f0fae1c44374876f1b0d1f5e32f87670cca005c13a866d07d623e46178eba86bb24741ae47839e9e2f3a2bdd0fd1e4a439c8098e8b131e28720c7c3eb0cbe190400b80d30ab218f431b87670af616a40c785df1bad063e3c180170ece190406985590af6466c06686370ab2077c5ef808b11520c2c0c784e1015211fa3c1d19b0c82005c06680d30ab2424c3b381cd0f064b8c5374783802e190406981f90c6e18f43b3919b019a022c28186a9074e339c23a847e8e470bb45c646b7840207e40ee468b91be141232ec3eb1d75161e30085048af7466c0668eba8683078c53e42ab840e0d3c5cb40cd87d61f9c04e809b0032010ca8987d709a20aac2bd858709e6162432e809f07d6033404e87ef06820e8409d80d301163314345458785561f9c02195130fae161c281457b8086544c3eb87e70af6140c155858781a60fac0e395d10fdd15ee1f582ab019a1f9c04e809b0086544c26784c500321e0c04f87d70af6134427985870b1219743f7834107421adc069808b198a22f4011866509251ade000835101a6022c5ed8bd90d0e1c8a155c0cd01a60fac3f3809f0086544c3eb857b099e0aac3328ebd04ea151436342aba59a565435b82ab16b11f9e02180d08faf13d427c83eb080e260410386511c5d1f3e3e787e722891f3e3e7913d096644aa3e7d1c1095e44a239bd309147907560ea87248be3133c2f846fb805e1fb235dc53519191ade5429125223e1bf489146b587d623d233ac0011a523c7c15f90f68cc713449db465b844249f2311c0452a250b9605182e48c270f045ed46079de2388c12c8f168bb70c6474641338ea204ca2b7c60d246a35c2159c62329f615bc49c89b705650f9670a8abc86871cec1a1895a875b4eb4445419f877e0eb4550415987ca18dc31e865f1d662c3420f8667262e27a473086b70476067c37d83d111f21c6c33a81588acb185c4d843e78cc617042b28755127e180a16fd50f15ae25ba0d2c4bf1875062e12c897e81f31314959407780ee445c81185b32162096c16f910d000222ec3db877525c2443c2f087bb1012069407c83e7185e062a1f3c077222e408c858825b05be443400088bb0f76202426d8e9485bf0b7c88c81a521623e9c74a810310810b7e16f902300ee445c858800107ce443c50e8e950082016430981a487cf0b7cafd91110bb60f9c74a45db85be))) (q (ReplayFast.packedGroup 6 0x5ec0dc959d10550a7600b82e905da2acc2f1829d06d61524415429d802e0ba417685e3053a0dac415429d8302178c00b8ab3020205740bd810d0d22067c14e43358c8250cc0bd42ed82021aca174ca3b05da25d214ec89b0d6505ee1f586410ece05ec33541018302095414e80171566040454682ed05d2278c265897513ce0d943ae93ff0fee1fd43ee887b09f2277429d868d0a5a22b430783350c120c22174c01702022a341df829d05da512c4ba4101802e2acc0c0829d05da0ba44f184cb09f225d44f389dd0eba0f040a2810109ee277a174c01712ea15dc2338365002e56744f342a786ea09d214ec1810a660a741b28a3a853b005c4de822100022c5c14e81b908ee28ec5c1806f01ba1e5c27b8b86853b15dcace87231ce6190a133c5f90cca1d9c263425b858605f41a0425788d214c2116c3eb017a1cfa0f9d13904ae4162047c2f31399014e11d828a805b00b47dc80531f5e4c1c0168fb900a63ebc76e808f28e638fa047cf65009a3eec04792511f01023e0298faf005a3ee42e1808f22763eda047c04d1f763d9415f87b910da01347dd88db000500b67b2804d1f76178c0478b2d04b63edc0168edd00be07cc7d9402d84b63edc7b2808f1c7e00b42f18b2d009a3eec2dc80531f5e08b421387b50f721dc443693090b2e000c37e92071f6657ec93195551f6108b67b280531f5e005c026822d1f75096e2f1808f165a3d940268fbb03e63ecc305825b06123b7212dc05329ca3eba116c299054e35cc7bb41f3811e38fc7b280531f5e005c0268fbb2bf63ec450e8299057e188c76e408f80a63ebc00180411eca01347dd90531f6e1c9437e808f1dba0afc16a8b58811f3d94116804d1f76014c7d7944f0006023c7d885cf0082414c7db93b709863ed40f98fb30b2e178c23d408f80a63ebc00b962e80a73d940298f8080ef16dc3e0886680a7099c7dc80531c7e01347dd800104b60a7445d8fb10f72178403b886d011d099e0298e8f1c7d039e2ff91d680a7014c7b240d795ca2e2a029c04d1f763e04000825911761ee443687b50ee2035c3b48fb301ce3edc0298c8c81cf3e041138001009a160404089811f62117421c805108462b2c26b943b0a05035e02682991f020b3c12c88bb0f76202406b8fb108722afa06bc8bb0f7221b40268fbb28fe023e3b48fb280a712e4001404d80a63e040008017009a38fc3328fb90a562cfa026cfa71f5e01340298f8100022cfc33289091f7210dc7d880030102260433285270002318c55983510d7239846c48b5709ea1072029c08f07d6099c06b8fa71f5e013429386290bc610dc7d8858100b659a400180170cce190431c863f100a1b541748fa301ce1ae46088c1500a62792174c26701ae3e9c7d784371a0e3ec2133c0d71f4e3ebc00b82e881af3e040008e3f0cca3ee4133852b0942035c7d7452b809a10f48c38fae8943461c026c04d011f19947dc404d811e3e9c250919b1dba3e040008e3f020657ec7d98f6519a61e1c02644a1a3363b747c080011f623e9c71f810329263d9224dc0171355023e7c080011f5e005c047866508ee3ee4174843d086e38fc7d896851842095427088b11ec90ba67c08001139a0bcc06bc97f1ec9023e7d78f810cca3ee40478fb1053a3d92047c0d7130211743328fb90c823ebc7db8f8108d23ecc0478e3f087a136c5518bd717b620042c7852b1461023e1f580d7130211c423486670cbe18fc31c8641002e3ebc7db968500b6095440282e9127210ac24d84a1095612b40478a731f6912867c08001191a3d9224dca7f03c50ba612a8641002e3edc7c08001156e303c0f182c926323d9439186bb0371035e1f58faf1f6e3e040008227127e250c3328fb916aa260421e84371c7e3ec4234968500b614e424d82e90c7a1d0c37180d70dce2d3c405842b094114e66dd8b5928fa14ac29c8b53161e29f24a1ceb51f0124fe7c08001167e3ebc484c66508ee3ee421b8e931f6121ce1f58872875b09fc1d08201075923e61f5804513fd107627080810b0223fcb388fd087f70fec049841c91eb13d41bd44958b6e0ab424a8d7082cb08040ca81648583095416048bd80021962458cfaf1f6e3ed42568c8c858353c4038807312e900c6160860b012649ec9c88030913f2bcc17989ce9123085ca44488b85e6271a38fc2770f850cd609f83bf0669131e2fe871e88f7497c9db84c3022658b495f8d98882b11ec26384150026005444f487382260d72420c11302ad158e2b1855d0a0a250c3b28e4512a5055e0ab93d887cf1b9c1f385908efb0fac3be42e5a43a372202fc5b900bd083610682e482af0fac0ab47698b6e48ca2d8c5b125c1101e1f58406841f1ce410745918ed216421a1c74b06851f661ba85ea843f0b8c10f40ef81de49623a4c05d1ac104863a481208faf005c4ae47d5838e0fac5fa445396f209d21f1c3e308a51e066ad827482a30f8c0a8476392b24a822c5c5c10b151d3e3a7896a8df7071c67345f5808627aa2f2c94d14e50d865f7827484d316dc134428f86c20a3a0b7d48f02dd049e1f58126841f1d1410745918dce581a299c0171551132e30086412d31119e3208466896336b44e94467821a0bee3b38a9a85eb4afc92242938086074c4ff4263808e132c97f41a994f22b320d3c9fd183d062e5c7818b1eea12c4832418b895e) (q (ReplayFast.packedGroup 6 0x40c489b8c8d28aa2c6a00ec00b0a9604040a686bd001602e411484f308ee03fc34292f1032a241411b84bb04ea3c4c2f1801d00de043a07fc3eb020202e43b684f3083e155411486530016066c0658ebb1aa208dc11d86af272a22d41d580ff1baa2b8a05cc1010172248c1f581010016066c32980cb1aa208e406182e104ea17f4281890311de1bec0b540b98202053435e800b017209d433291f3046e0b4400a827f097624141808f13145a043a05cc1011246002c13a83eb02020a04170800b0ca619942fe82d50092240c28188eb115e19a432e408f811611fa043c15908fd007600e89c513ca271c4f095ff0dc2079a00ec01d17f230245d9881717b1007611095ff06ce26145d6400b8016260400b801d011e002cb4585c703021ac45c28087002e5a342f4815e810f040498b827f002e5a2c233819f2945007600581810d620fa400b85c70016040432988d3118e119c0cf400b88ee17ac1f5810103021ac404380b90eda194c00e866b0ef653544428017011e002c1c1815d0b2a29b40d394d1031a44dc12c885d0bb5069e0c086b101720de20aec10103021ac43b68653110e007605c8087002e171c0c086b10c7e0074a2791f10022543c1bc8dfe803b005c0c086b101722214043808f0bd619948ef8379003902e62f5815d002e171c05c8641010e023c0c086b1170a19943e98e931b721e3c00e415d87d6040432980170b8e02e43b6863f010e023c005838303021ac4a27841323e200544178e9325b655e205cc101002e02e43b686530cd653540c086b1010e023c5c2815d002a47cc1c0818d87d617b4a68874904b244dc2c4832f042238f20aec10103021ac400583830eda194c3358b8502ba569cac494d5002e021c04785c70ce206344a2877b03021ac42f592410002181c02482b929a2096474e8e991c9a03e430587cf0911063608086530eda061e06f866a82bb0fac08080170b8e02e4140865303021ac43b6866b2b4e5624a6a924100160e0c04380010bd64c1c162815d170a061c0c6819f264a3a9ca108eab1cb238fc563882f0c1609a418b8db4831b0fac080876d0ca619ac0869647120a1bd44938e591cda314a0c3d35101be04344828e9682bb005c16040b987d6005c080931903f2081c2e381810d620b3c16882930bd6021c5c280b905823a944fa8e5681730ad40c0400b810e005c08085c70eda194c0c086b1111609fc9a58187040207e410388e50172091400586ed122e0b3c1c08e068173040432980170b8e222c13f81810d62000444280b914da25bc2e4808f06f217a48a481f3205a421c2de822e817306043588885002e023c3b082f30bd202e44e24087802e04042e3876d0ca60604358899b15e208840ae8aed118e09fc5858187160a1b6c0c6888515ce25bc97b8629010e0eb417b8e49142d021e58583ab010d06361f581010ca6005c2e3934b040e07e4100827f17262bc43b6824500161d0c3768435122e19ac2e182d1059e17ac14983911ba9002e12288b50696002a0c3c6f30562493c1a58d0c82bb0604358815d160a061c0c695a703722c2c1d981a683730fac1f341a7831a178c00b899b0442060458581a72b9e1fdc4418759160213cc4c28b02834f1ac45c2418d802e04042e3876d0ca64bdc31f86390d86091449c4087810e21320c3c017133604042e3876d03022b9c0c392f70c8207b45854187870608842f195ff0766067c0868b0a82bb005c4cd8aff01ba15b45788181031a061c573815d142d061e00b899b020208842e3876d0302061c97b86290c821ebc58541878202141c57f81810d6253545788017133603741108a17170a01bc3cb8b032822069c70541818202061c2f181b9002e194c3b585fb0bee06044cd8af1044208643518795053a164c49c8aff15da2c142b680dd031a285c03782ed09ee2c0c0b187a1087d0bb60c381b90202086414e8980843308640c0875d002e266c1108187037217dc2fd81010b8e29b413b828304fe39d4576893907662c149a487e90fe601fc1f841818432061c0dc80170bee17ec08085c705e61d740c08a6d138a09dc141827f06b239d44e38939076627849a487e90fe60fc410e89748303061c0dc86d1002e0bcc0dc81870202194c2fd85f70ed61e5449c821904860a7495182e903020fac4ed89cd13be106c4f0876b0202194c4ee89f30a5e120c726918885d313d46d0429d87d617ec2fb876b0ca61e5449c86a3262e309c36882b28433005c10c89e705e62c2a123c13f0365086600b81b9030e04042e386530bf617dc4928e7515f60a0c5364187830e06e6584801705e627920c3c1b9002e04042e3829d13362c2c2c186290c7e18e473a86d50442061c10c8981160e4c5c2478281059209fc57683b324e63b445828b011bea24e412388de84330a744cd847715fe03741108af109ee285c581806f05fa1e5a0c3c29d1616171c080875d133608842c186390c7e39d436a8af10c5229c41e38219160e11dc27c8b01267e2cc41f58b0116160e643468581030e540c2c487c4853b0bcc4f3897506c60f0410e808f24fa1fdc3fd879b10a62e6c9ba89df09ee5a2a0dcc1b9002e1d9c33586410b8d06e63298100830313e44c0415d84362342080c01705d20a7410e801705da2acc08086290c821ebc4154101802e0bb41b88ab3030204040ae94330d52) (ReplayFast.packedGroup 6 0xf921aec3eb06b900361f5800c88f70fac55e416d87d605b2233c3eb0aad114e1f58e1e887f0fac45f441d87d6195a099c3eb0265092e1f5824a880b0fac68943f187d635aa1f4c3eb136d0f9e1f58a7a87bb0fac40543c787d634ba1cac3eb07290ef61f58df6876f0fac79743b387d62a1a0edc3eb03b50eb61f589fe87530fac2fa439987d62cf21c4c3eb07b90e1e1f5862e86e70fac5b6437187d617921b5c3eb08a50d9e1f58a7686b70fac2ce435987d629ba1aac3eb14e90d4e1f58772841f0fac107434187d6269219ec3eb12150cee1f58a7286730fac49641a187d6068219bc3eb111d04be1f5812e866b0fac457433187d6229218ec3eb0c390c5e1f587fe862b0fac1b942f987d6375a176c3eb0b150ae61f58e44856b0fac7a3429d87d625f214bc3eb1e610a4e1f5870c84d30fac33e406387d6018a118c3eb12d908be1f5890084330fac47e421787d623c2109c3eb10bd08461f5885c840b0fac41741fd87d61fba0fcc3eb0f6107ce1f587aa83db0fac3d441e787d61d520ecc3eb0909070e1f5875083730fac36641b387d608c20d3c3eb0421067e1f5820483370fac0fe40878ca6005c3218087193905ee1f58eae82c30fac6f2415d801642cc1de84a8827f0c94001413d840e5802087c3eb157a0a5a080c21b265d03de1f58d5901ee228a00ec74303b1002e1f5801d00020574594813d06a2089c0058101002e26ac11d8221021e1dac64e84dd145218a45ac81610eba0f04a2387f70fea1f8c43d9427067a0cdc5a886910e5e0be41028709167213d43798e00827b002c0808237021e000400e8a2900162ca4300879d0d422d4409e8001003a005c4d5821b08ee2d3459f835b273504f6087801d0016180408c879d0d22000451480171356086c5ac8b2902c22d543ad857f109e1f8c1aa833c821f0074000800b0202043c000801d145205845ab869906e21d8400b89ab04362cfc0378e4910c60c54908410f846e2ca207ec013003e354200ec0e900160404329801d00a7043419a401d8202002c11b801d0eda04f408080e90e7222e43ab805323ae005c48280fd07e21fec42994291e2500761f581010ca603a4087801d1406014c8eb801700160954000813f25ee06547d393d9010608ec48b87b1163624140bd9319058e4094646911a82f703d47268404827f002c074810f04e20072087c05306f503fe613898081fb30446428bb080a703fc1a880fd00160574080801728da014c482810f043a0fc493e872b176a2f240b082f92b7204fa087c9750cb6298a07fc8ab001503f61f587f70fc6002c08080fd01fe005c329876b193a1a74a36805312ea08143148a63120a292411086d5109a4a043468a5b09ea296207fc3eb02f603f4087821d02c21fdc3cd800b0202194c3b58c9d0d3a014c1028629120a1b544268c77063603fa0bdc0fd021e1fdc3cd813f802e279c91f8bda821f1fcc3f480e90202022c1e9901d0c821d942e892cd021e2f140e18c0c821f1fdc3cd810f1d622ff2087c7f30fd21fec4298de108fa4f5c5e140fd8ff6214c0ae80e9148603f45da808b07a619043b28bb10ba24b345d78de1175503f63ae87fb10a61fdc3cd815d002e27145d08ead28522eb427b8bb081d3005c0058101046e03f429381010ca6002c09f876d021e03a41bd817b01d204fc23b91d70336067c0d38e9315c60f6433f41a782f603a409f847703361994a6a968723ae067ca2683d91af212ea0bdc00b01d204fc0d9819b02f6069a0d9c5fd0c7e1aa20d3d44f261209d4332968682f703a41bd413f81d203f4293819b033e040400581a70ca61d9c087c641066a24a438e40fd8016040411b819b01d203f45058a43149204fc08740fd81d2475c07e81b30eda04040cd819f18b200043b095cf0fee1fcc3fa88830fd221ec0bd81b91072178c5cf8a9d176a4bdc314915683731d84aa886bf11362e7c54e8921123e2ed434186810d2a455c2b7937882f704040058653066a05ec2f186911f5503f60cd80e9178e2aec530815d01fa2eca0d9c19b033e03a400581010366304411b91d728ad06ce0cd819f001604040d98a5f107208dc5d841b38336067c07495952945069e8eb8c5927b6573c78987f70ff61e6c429942b14be2ec442c8bd68337002c080827f047608dc329934b04024c5c4c0876d032a4bdc2fe82d107524c944ad41958c7218fc329827f2696080411d85a9086a19dc1d440e98202002c074805387d6014a074c3eb02ba1dac08086531386002ca3683d9193a180412a8001118a105c352815311ae12ac27c84f5191a03a420f8e5c831b0dec0c0c3eb1b85014e329876b193a1a74102863f00a504fe0c0821706a606241db813f05f206540c687f2832b0edc07e95cf14c104fe17c87e10fbe1fac3f983890e520fc207ec2f9076e06240058255042604fc0b083550e16066c3f081950fd603f4399838883370cec39595ae832b0be41db81890fca1f843d287db0fd606cc628833113f60e1a0c6c7e907121cbc19c41818c82040464e800a82bf153c27e415d801608dc08040ff8fee1f8c19b40b98d1a000a00ec00b0202194c00e80b9047227c205cc101029a002c12a80010a9609d4989823723ae36e418e91371152535200ec101029a002c00e854b04ea4c4c11b91d70202002c11c827504aa00046dc831d2262))))) (q (q (q (ReplayFast.packedGroup 6 0x139229cc56b26264edc65c8df90aae3112272c56d0ad611dc5f944b7980a01a4b1884e51a4a12dc44e884722bd13962798cb8896f16046f9449190221de4422961722be12746f9832f290a32fa242cc030922302a223c44717fd096609a853100c6096421044478ad215ac2b38c0709223032131c4c129a509662b694d7104221148af87792c2e159c1318df304b2340a131c581099a2ffa12cc56d29ae20943c58033057e0cbca3c8cc30346098a09ac4ab0a62018c2da83890ada096425b8135088e14e42728581130215a42b3846b1826303471b84848a7315b424784e59b5e47e40008d3c888f12dc09a853100c616d42b680352c1212fc23e848f088e32ec8fc8001193d11f60058d46888f12dc09a8581130212aca3b84e109ca111c3cc803f039606fc23e81b90105111e031848f0a6216d42b68447000247e46208dc70a7233e2223c56d1a86155466e4135826a111a25bc68d0a610966298868d095604d4298806323fe096425b858f9a060cbc66144b78b6a47fc2b6913b0b024c4c20a90530f7e166400a92ab09c212dc15f832f0b1d12de2b38d0919e630a421d8bd684b314c425591ff04b212dc2c9c32f19f9155ea2d8dcc84b332e465f4135895614c425c84af097a04d46d991ff197d04d603185310dfa16d42b6813504b247fc65a8c972bf6155a2c7d1f9197509661c4856b0ace36ac65784e118d2301c2c88c0a826b04d46578ced0dfa00cc15f8d3d28c230f492888130ada15ac02882590852163c3d641358ada47fc98993b7192e331c09a8c228aaf32ec2aac2bf23f104d643e844280c70e240318dc10a6247fc09a8cca89a7332c226c531026b0cbc68740638a6216ec1c4844d1bb2134c6fe84e100c637ac2c584ab097251dc704406389c211a42178c17026a162403144d3871211346ec85310b7612cc2c596171bd61de40408807116e3822226c3890aaa383c22684390aad11361c485551c1e00d429885bb089a58746f58dfd09a6382445b88010ee2108c2abce8f189d134e2b4856709a5155601a85310b760e242b48567086e0084226961d097237ac6fe8e0909a716042868be8893b33e4681841519f9110e15f8442891f15a42b3850d0b023032241cd21013236ba222c4cf03f20e64b1084e30a1e067a1c4c483071210860058d3c8713108429885bb088a162c25c8389088f002c6a543898a6216ec21084450b1612cc226849d0ad6159c1c48cbf0b02301c33284e1198e10dc65a43898a6216ec21084450b1612cc22686670016199432f8d4f1a8e0e2421b8d40888b19942aa8531091e108424e8c57088a12e464385810966320c09685671916184460e843d088e2d1a222c567088a321c2c084cf16ce111e0008c66888b15b42b4856b0ace134c40088070ee220344188845088e1114b0b853d0012163c64186f70852155c63d44d398da3172210c42109a5155e43a9194893b108424e84d38016350a24ec5310aaa1084241853f093a2084b01449d8a7e134c2d7849d027615a43bc8f991b66155c41280991a420cb46ca8c731ecd155e3de85af093a589229fc00b18cd134e26986651915134e269853f0cca379a269c4bf09a514fe26985bb0b15134e3328dbc893b12fc2c54483882e120c0058c9e890714c42aa8421267e12ac2b48567230e120c1978cf90a7e340a241c32f18b9108624785550a62199426984210b8a52e46338d4f19ba34f46a08033086e0084b0e84ab0972351c2418d4a88431864332864518ce353c2c98c31084234f420b8556884300a400b86651a9e15a42b58567087a4a4cb0e808b1a8e2fa45f38491093a10822c9c0170cce197c30c856b0ace3e9c9f68d3d1a9a103436f86e708ee350417f843717cd134e24786190b260004298856b0ace18f42698b6b16e61a345b384f50d0e2dc2269c017091e18642c985c5000215b42b584770b0216244d68b4116ba134c22b8a21033613cc9f68a2b09ca38cc5ad4593844e00042b6856b0ace191433385930dce0bfc5ae847716d5164e2b685690ace2d7c23b8b6e8b17580c40d91e28aff0bfc2b7c5111272143c2f08404891f002c24744218cbe199c1b8425789c2095a010c437004248ec210448f8a6233741978c9f065634ec18c8d350c7e04ac09086390cbe199c2474563897212fc66145558aaa14c400b800b1a3215bc0698d650ac6022c23b8a7f1b76466c6808c31086234f46a18d41013220d4211456f859633741958d3a8ac715a42b38c0d0016155400b80d30a62158c69d866725c61f0c6624563802e034c0e98557993e0cbc66e45558a6215543eb8cdd00860cbc64f4555800238ec94a82c9002e15b42b480d30cce155c23b8d010aaa2d7a2abc193044e00042b685690ad6159c5b08b6b16de03d4379924f1b5a1a843a745558de64cea2a5d4d723ee1da2211c56d0ad6014421c84228a73000401d856d0ad609640288439046a204c211453180163552297cdd50a651016a0884048a5b078c8e492c7140914ae03f8c4b170903fe2a680fe88ab147c2368454893f1d1424f933a8a0f002c42d44dd8ea62b1425144c784424caa25dc76d0cd5060e037821b109e21443cd8791030607c408044a1a62e3932247c6c312b5122602c8d9687d7417c0d68f6c82cb0fac0b2448587d6158a159c3eb0565120e1f5872088fb0fac64043e587d6) (q (ReplayFast.packedGroup 6 0x4d404781a506c214bc383408f802e03c432f8db1011d09ce0998706811f3594069824f0efe36ec533808e84c723fc3b58275062d06960e19093034a09661ba895a834b1b4c3518304826b033468e40f1802e18fc31c82cb0ed6197c3328999026a260427c80f11a6e1f641c78e1a81e31dac1648665026a260427b8e4d0596107c27c85891a02197c320919b04b236c498c820101e20e6c0d2827308aa002c31941a584024cc447d83a1034a2f7a12cc76b0c7e199409a898109ee3934165841f09f216248cd865f0c820a6412c825504c61cdc139847317ca0f044404273873212940bd8bdf186d09663b5863f0c7219944cc8135130213dc72682cb083e13e42c48d010cbe466c1bb833f04c6096461b8ba317be05ea131c39b0a65096639b825788e62f4209ac66505924c5c09a8d8306c21dfa09ac2c908ba005c31f86650cbe0b2c3208a67026a08040798a7f00160a6439b8ba9266223ec32c83a1034b032c6a441358cbe117431f86390ed619944cc891d0596190414c847506aa493c0058d110e6e4cc45d4400d8382003204cc4e10a01018e11492fe809728f45eb403981de338a010c04b0a7e008403180210a6253949b484c30072164c2988135013258aa09ac3890899026662a85308073026401093690986539401c9307071214c42b4856b1996331c65f8cc30cde57f476f8cbb2bf632d204cc02126d2130ca728039071214c42b485670132308c6658cbf1986044cb0b86fd2bfa20cc0d28cba813300849b494e50132044c09a802126d2130ca7283890a6215a42b38cfd1a1e340cb0b86fd2bfa20cc67c81a5908658b40d18540826b0cbc298409980420e242989629189e31546244039a3fe00860258531026a0084255803918ea36dc25e8caf19da0caca4b8d94807300842558135009614c425c8563190e340c19594971b3d00860108017026a14c401c802f070a06941448257070602641c485310b36074c1958da684af04d401c8021005e0e1400b81a505120e2429882731c11026629885bb0816201c4228801101a0e242b48567070614f46f587010132369c6158d2c834b04d401c8021005e14c41318415034a20c41d19617071214c412b83830016354a12bc3891c1237cc12c82571bc5105601c8021005e14c42dd880108150e8e1c485311ba60e0c6ec4289871214c468183831a1d098e1c4853119860e0c66540398a620e246e081351b6e57f46d7804b18ea005c01c859b03a60e8a01cc2630a61008600b813500960e24298802118ea37046db8c3d0dfa00e4afe8daf12760a24131c263195d0a262b48567034606ec0e38541037220fc40688310512585c49e8db28073008461e81351b6e012c63a80170a6212f42578caf007236ca010c017026a14c420a8021097212cc2b18c491be600e69ec879900ae01543ea4021882a005c09a83890a62008470480391986340c01d827384b2378c2cd81d30656367a01cc1352c5614c2010c415071214c421080390706313c1c4853100720e0c00b80211c1e09cc6c683231a1d008601e853100720e0c1c4802127023762210c017082a108464b8c2f185110861c4853100760e0c6658841189d105629881350096321c25c8385007631721d1d62719d90e0e2dd8382834b10e4211923b03490e1629885bb00960e246478c870707137c8af42898142027c2414135826a1082131c32f19d904d609a961b026a0e1443983a30102098c61184391969098e1448581071214c425f8263070610e4627960918890e0e04083890a623764b048382874704d44398289070a160429883a3082a310465d8439097e371c21496091bbd10a62b585670982138460c4415851215ac2b3960504b25824603881d097e203c6118cbf084658d21d1c38909a50e162c0856717ad0e0e2c083890a6232d46e68dd9097e098c12c8dc6851300bc01c8c22826b012c63a813518ae012c1c48c8f007214c425f825918fe160413196091905098e2b485670982143460d4259ac0a206c43f413580960e246478c5d04c6320c2c0825918fe182cb02880d10d604d212cc4c90a1a173412c42638076012c1c48c8f2c1214c212cc04b18e213242b485670a1a2504a1194af08c631841d18c6b03f20e142c28bca826b012c1c48c8f0a62588c3cf8c7080c712ac9b4404b8a62018c02580352c1211f409a804b0a62018c2da858b0ace0964131848f19761324a694263806a16d42058807108a457c40092010b16378c131832b0632367c6b691e518e60e0ca668d2684b314c40318135009600d42da840b065e201c422915f04b2098e2478d0284b300d42da840b100e21148af858b0ace098c6f1404b8096108412c813500c614c420a85f30512325c661915f108a21bc195889d063200b464d8c7319490a2629882590842012c2f98289090210a4197849c885304d403183890a6215ac2b386fd22be2114437832f113a335c03484850b22111a20ac4810a4e521420a849d065e32ea025c42104b204d403185310096377cb0b88331086457c6f19485051332ec1978cf88097108412c813500c614c42b585672bf6124425b853909ca26042288c071302113c29c804b2c2e20cc421915f099a13442c7404b9b9a012c6fc85c30bae2bac49c84cd05121482025c56d0ad6173ca2d8429188a012c02089371b2e23ac35a44e589e6) (ReplayFast.packedGroup 6 0x17f4a6081ff014217c413141ff802e290204fc6010bfa53043328017053207fc438891b0f92027c40a41ff8c02547a0fdc00112d107ae0de81c904d21a2a0f3c00b04b5078643881d580163a420e5c0f111cd06fe2dd8b98834f162411541918cda093a0bfc97f202105861a585df04a2006c108415b81b6131a0acc46f085905360098ce082333d7c7c782bd0059016613a80591b35008601087a28147008444c408793123a4201bc03710d2401201bc03b006e3e0a029c14d010e028c08c80530ab207fa029c053010e028c0b0815b0ece056413a805902fe1f2c32f83b682ff05fc0f1415b82b6028a0c3d59510e239fa0b0c0870146005c0ac815d985e09d20acc665155d014e3298053014605640adc92f2489056604380a30232022c0c7823b062a13fa029c0a30ca6014c0ad80a3011626040ac819082b7194c15c81d10e261c641e985510116260498b8c2713d213bc0ae408782c2056c043863d0c6e061c353837a810f028c043826f2865021e0b083d107a6021c05181a7044e194c5db8706834f0ae45578f3482c3028c0b0819184ce0b4a0b0c161010e078c38a870f0ab2056c045863d0c6e069a0b0c15b010e028c045876702c218f431b818f032205fc38881a78cbe0bfc27d417f82c2028c0c793bd0c82005c849876706162f7c0bf92e312aa34141fe82a107ba4c644d78b3a8323058400b86411aca18dc31e876701161544387925f0cbe0bfc361847f1cc2366a0b0c767014605845578929245105863b382d32a5e19aa0adc15b0c821d94043808b02c2089c31e8637004e247411682f903c505860b0815b0d92021c01381e3030f197c17c416182b6021c38d865882b71b444e580a306ea056caf28c4703a2071497c415ba876028a043c08703aa19cc051826d010e0754045815b02c24b340158b4b0dd21b9414a82af03d50586051808702b6075c623943a82b7021c14880870146075c557808b0146021c0ea83d103920decab183450426346c09240878146005c045815b02c207240de87170e22066c0c380870cca2122043c375010e0a5a0c3c05727b10586051815b02c20dec1a2823f06e605fc20441618146005c320815b06ea061c31e8160830f0c2c3508559039606fc6ac821682c31d94971808b129e04d40c780871ab213f4a47825329ee167c10c852c82b7005c32082070146022c20387671ce611fc0ac80f30ede0fc43e5870f2385028e0a680a306d2005c04581fa814705840a6815b0322069c1e881c9037a1c5c38882f90146066c2758187084a0d341f2418785ce0d02051c1a707a206440ad81610e2e0d6c0e98187029a081c051852b1111028e0518424834f05840a6815b002e07840d38207080e0aa430d82e12b7507860dd81931195069e0ad814d002e069c02181c7019a243a0d3c18702b606440b086ab034e072c185807f170a59c44798afa834f022c0f081a7033657d43878715043213ac6ac84ed09fd06460a6815b002e079c0bf899103960aa40c8887683cf058430a87450e7a1d2c0c3814d02b60f440e9917f11122e14b3881e705d9061e0c3808b1ce5061e0b0814d02b60ddc1c086a30eca2bec17c86e906b6102401382450ae505860ad821503ae311c0b08767030d0a2600b9652842b05841c0820d820a00aa0b0c15b02c257940e78767033e1b8c3748d8e82c31d9c0b0814d06d2005c0a6815b03aa0f440eb8a4502c2311c1ad871d041a06f40e4808b0346311c5228289040e0d3c16f84d123ea085216fc00b08ce12a2144c1a705ce426c4ca82ef218642f425c90b4841b075c0e49299041a56a40d38013271a0da484d8263801623220b0c15b03aa0bf4438415d87a211ec1708425066a1c720adc15b00020574383833f10b505760ad8001112d056e0ad83d1029a005c0ae8995044e1d9c0b084a70e220edc17c8d0d0bbe39020b0c14d02ba005c113815b07a20eac045816104c60414488426384c603b4a514263936a0bcc56a4161876e0b7a0aec7070116005c0a6815b07560f4417b91e51c6e0584449822104c61fcc3f4815d10b61b441bb87ed1929098e1f693e906c62b520b0c9b5134e26ccb4d93e882bb2b4c564415b917a0534131836902b6196400b82270ece466c31b863d004e35941c0816102b9056e0a6826303c61c3c38a8659044e18dc31e8cf102b5098e966808b05a62c94282416191e605820f5c00b14522d540edc365041507560e981d4834b0004548417b88e2066a092c00b0d1103c65eb86dd154d023e5f689d515562d1c3ae83c303de0dba042ca671301009e01380f1002e023c06880430cbe19946b28d9d04c606048498085024a3242042c5450e0e048432c402781e2005c04780d10086197c3328d652336367413190930ed60dd44ad8027010a337c0bd858109ee13e419d81112af22f420bdc98101ea1f2c4624027802e03c46ce919b0cca197c6b2826306ea023c06880430302424c069876b02f611dc0d284fd004e0d4cb278e50804f03c400b808f01a2010c3b590930cbe19946b2919b1b3a098c1ba895b01a61b240c0817b08ee069401381cd118906961d384f51c5d009e00b90930cbe256c33284fd03b604440d284e9004d06960cd84f103d6337a0bdc6171c9a34044c084f70b12022c27c81730e8e05ec6d28644811f005c32f866501e2466c6ce876b1b62))) (q (ReplayFast.packedGroup 6 0x2c23b85a7156107fe48e8218826b2b844e0899e80af00d42db87bb0f721e24404886d0f8e21fc29d94a080ab160472694770ade156a00ec01d00aa384c00782a704950156013801d001e005c00d9487287619447ae8053042e04d409f805700aa26041ae84f90b12127c0ff93b70e8e07920ffc4f9093e128a0f2c00b120a18ca09ac01d001e009c64e80171aca521ca1d864f049a1944326801b0032004409a82cf0e9208f4030819d063e56ac25a88a70e8e38440f28229261207fa126c1cd03820daa125c027193a53dca1d413fa90e015c09f422f977a05cc11583ac842b0f0457e401d804e08543b594330da6085401385830af2005c00e948717110076013876b042a19ac328801d093e260200ec01d0bd6009c10a82170196030c3b5866b0ca2160c09a8017153213e42c4936901ee137463280c11bd1085633085fb0bee0074013876b0da2244436281051272085416784530a0d085616283e92029007600b8d65004e1dac00e86d116d219aa00ec0171aca2da43b580270cd6005c849876b0bee17ec33089110d8a0eec00e8367042a0aac98c42178ed6005c27b8a98803b1d0c00e82a0842b09343b183da83ff347c1fb41bf801e09d20bdc761098d056e00b8641028504d609a815b038e06ec20f8e9309d205ea0adc127026b2a5c013801702b6006c9928d2328761dac00d8135033e0054495857900a619aca7d85fb28aa24e409c83e91871056e032876b1a4604d40cf815b001e17dc2fd92a30da2514ca7d824b056630e20adc76b00ca348c013866a826b1d0c350841c8233015423a409996fe056c4ea4063833e24e419b400f8232199400b800f0002018c33a8537201a43dc87c82bd219a30ac1978f8a80c717e433285fd001e018c33486610132000414c8017026a1c1c42d9093068610d41024135802e04d204cc0010aea0cbc18c810b013242bc15f8b9081330b941a583bc80c7003c00082990cca046403182710bfa17e47299011202600bc41486050c1618342d490091fd6189432980ab0cd207e43779640801f19941388063001e026400581319ca64044809802f11b648940df4099801e0464005900c801f04c412a806311761ee443687bb1012003c138860103fe323446d897f1cde002c2558cf7013243ca0ffc11903fe002c87c41ff84aa018c45d87b910da04c4646868d0b1904c633281190262002c87b413184aa018c45d87bb101200ec0df81ff0cca018c08c85fd0c0217e412a90ff0006596464684ab095a14148d1876d026107fe12a80630232003c332828d1919018e00580628287014c069406380c6003c32a4131825a04c2031c00f0016018c7c14119801e07fc26781190286002c7c14143842a003c08c800b0c5904660ff84ab04aa085400b8665099e050c64682990002042ca128118828708540ff84cf0956003c3328255002e050c0008c8c828716fc0a188bb065e0a6432c94250ae908562c08665001e07fc26084cf095618040058037200a40447af9013201621fc40088312a3a317a108c0cb009107fe2c0858683ab14a43c2947882630dc419d822f103e138c28c41039f1e43fc1979010801f47d413885fd0cca17e412a801723e64c1c5dd95ad155e07fc00781030262075400589e721e61bf487841d5802e085c0ea8d15042a35f4108905b065e3f6210bc2d11a3626aa10ac0030aea06b410a800b21fd075600b920500d211dc49c81d4842b002c677901282630954332827123ea47cc9838bbb03fe003c08186610cd256b455791af0bfa17e409882171eb504c609882151e0108b67718efb065e3d5210bc665155e4c1c1168215802e084637e89e682630cbc0858130801f35a4007800b1d05040e0ff86610cd24c1c8fa8271235e17f433285f904aa0844001810b042a3d7c0818ed4842b16f411a87b910da04c408188db1f1d04c677386fd0f5a0c6430281311db508460ff86610cd21994ad68aaf260e47d42fe85f904aa084410a8217045b002c7924217820643fc184860502621c1a10acba520250846197821100163bb2109c95b078e0812108c10320221bf45ed806f14c507fe5dd95ad23e64c1c1388e2d0cca005c55791f50c0207fc00589e513ce1a1c87c41ffa30a316c1978efd020640320eacc0f1b32261c6d489e2827b13c4238813c827f01541984131838616a2050c323027d027ea08837a810f08dc06580c3047a23b4495823080c718042fe94c104e2005c05080630086033428285010cc2162404f894b21264fe445983e680c7002c30080870a0a11dc749876d0bfa5304280806323ea09c42fc89f70cc2475c3568da11272067a043c0a100c647d430085fd298209c433285e3099e002c255825503aa021c0fd81310cea15d4411832520222594414964d0c164022043c4ab04aa021a0eac8711d2102868fa86010bfa530412a8299014207fc28284ab03a907fe050806323ea18042fe94c104e211dc749813b801627da050c6012b29027e021823d02e2489c0fe8d4880c71804a8f91f50c0217f4a60866504aa018c0058ace80c7027c30085fd2982199400b80a100c6595c167813b092e4d4209dc043002e1414280847711d61d249a882290ef9018e021813b002e289c4d48b49019a086c14785050a022c9c23b823d02e2489c7608d4900c607f2050c04303a647bcb0991f50c02) (q (ReplayFast.packedGroup 6 0x7240cd409fa9e20b044df8a168127170c20980930a0d02763b281b681371b2c36280628127170c070408585aa079a03ac6d100d7003c1c0404d979e292c0ed8bd5139a2f4c5ed80dd028100c603a91ff00624c1c0268275010a01ac02988cd002e4da42798af5142e266c03780a0810b00c4983804d119a09d4035936909e602ca026d4e5002e4c1c8cd93690986013495f851d1b3258b2026c007260e00c48cd93090b2e497c4a394331ce6260423a820713190116ac988848063005c9b484d10986011404280d12336033c04993070062539402680072612166404d81c1039a0f341348861004a32ac125850281370b3c5ef92bf1ce626046cc8cac810b024c9838031009a011400c801f010a07dc04d809d0766027c2038658813f00641138db11eb2094a04ec045045d026e98380310126026c04281f7003e013419f822b21360cc44624093800e4da426184f5013d0136022806b20a60132042c1fd0df23852035c4f926d101360188045260e013499280cf290e027404d936909e6047c37c8172809b01349b49307006207340e0826903a6011426193090b2a01ac37c8237067e0cc409c8967046101ae0e681c12ac607b2026c2a1045201148ff81df08b624aa018d3690f1e4da4261919b29ca01149838007006201340678a990e7a0212026d3090b2e16548cd81cd03824afc6cc898124be5a741ca4031a33653948ff9307000e0a847a4943315321dac4c6400d833e0e44102400780624c242ca94fb233647fc00382fd08e200340d3804c801b0034026c06b009a0cac1968f7280d741c4001832922d10136148802c8063001c018804d099a32e499f800b21e1013604985c523e20044026806b0e2e1c4420e84e71a460be2035c41f012617148f88011016a01ac8ff810b08560bf2085c431122e19440e1810380161c1a05ac667012501ae02680930b8a47c400882b710ea36ec47b843309ce199c0cf404da3fe02d4081810b23fe024c05a810303c60134197806b1e81040e0f1810315be076a081c1031daa06c40ed40b583c602d477e903b1ede06ac0ed410b86520cac0014103835e076a049d1ff000e002c081406b835a076a018c4e109861d02003c00b000e58bc3df805b0082198c3148d83121a076c0858007289e17ac9db962f05da13a435a8913022e18a4331859709e613d46c1812505a2043c11b8d1123ae09e2003c62900d64da42078411197232242209313235e1654008845d08661384049818b00620b0c0038f3b1ea638ac37f95fb04c21eb43058f50800f11049b48cb90062322422e8093000e57ec00590e8831701ac9b48cb92626322422e840f0b2a1044008843309c2024c27394fb0026165c2d584410c5208b477d95fb08e211bc82a81d503160fac82f81db0dfa47e46018299122a0f4414a422d80d64da465c93131912117420785950822004421984e101261104afd822d000e33020eac58105720e1a003c2bf29ae001c1978fde812741948d08f551d92110cafd87b50a16465a018cefb20ca3db481c95fb00624152035c09300d6002c809406b899a024c12e84d11ede01ac196903a80d70bf4238806b26121654a7d81d484bb57ec03593090b2a53ec12e82fd001a11c40d3425d898601ac049825d261216ac26882fd08ba0bbc7b5832d206d0976005900a812701ac984859529f60bf4238809303ab00340d3c1a703ea005c47c41a7a9f6003408fc29d034e066a049c4d10126000c005832921a502d604980030652458a049c32b065e00b2035c2df09a246bc15e84cd098612acafd82fd08ba097417982f70006047c0d681db161e0bfc049850903aa14a44a48bd5057e1e141fd8e6700d602d217fc00b21d90bde00585b505de20f2179c6291a8a0bcc77c82ef1e050bce0058f250c523514177832f05e50bbe37e860b05fe47ea12ec25d1dca3d5c1978efc84bb09747b7906b20ae047c33794d710421de424584d7083d097612e8ecd23324694a6b9223088509761778d33065e0c6412a825d24de3e6a177c7b5101a535c17742df899a134426182df1fba467c197905e85bf130c26882df2bf641548cb832f1fa90b7e26184d1057a0b7c11680930c1618a454a82f720ca1bf417e845d08920bfe406886b0c550bf6701898085ef002c02f82611d050bceafd8ee085df0bbc19795fb1fad0bbeafd90568217042c2ba8675035a0cbc77642eda89e1654a3d42e580162dda16fd0611fbe0cbc8d042bd8b8617548f982a7002213d4a2942b3864a0c32153c00f0c050a8602280d3019e466cb2b4291865e40fa0d0c1a104a10a362dc82bf1d7d09e61468279065e002c800428f83c6076a146c00b218509e60058f7e84e312ac13881108403005c949855281530cac190403b840202a2017c035005e00ec70e40a184f202844fc42799cae361471a4147828a051c5044271a8aa138400d833b0d9613ea133d4fb0019098eaca815d82ba0d4410c876b27c90576131801706a208640ae82fd0f3a1a8c13a8d371f4e177418286d70c6105761a8821905fa005c0ae426384320d444a3421b801628f210cc00f05f906260c482790e61058e0b1821b00de169a0edc017130e2a9c0ed8a0b00163a8a0edca0b0432002c0ed424f8016082a10ccabb1572282c00b8987154e01bc10d84f7156a058c10c424d924a244210cc017130e) (ReplayFast.packedGroup 6 0x2b2a0d8c21d150252220d5d62f1319065e050868e82fb1ba40154157a55612940cb40bf99ca01a2021c043017e007428040cd817e010c0138500817f005c24b80cc8087010c0ab84f5017e03320abc01700863472064c00b018728f412b404380864e34061804309ee071c0dd896102fa066a061c0c3019213d41d4835f06f503260648157038e06ec4b0819b0186010c28286d11a3e59241ba836105c2337a0bec37b271a0e04356823f0279059611c80248287005c0a14161ab6e2e52054c0a92149015e1568056827f1cec0b0403583ea0592002c035000901f603e813e82b317640ac416f8b3e0a6a0b3c151050d057664a88cc8293002c659413180161bc208cc00b062500060008ddc800b0ab4002400d92b60d2c00640eb848a245a058c0b114be002c105815d0162297c0058a612b2a4a5a058c131016229843b0876d0292005c4ba82210016117406e80eb018a044c1a894890ff61fcc3f887cd14961b642638067015e059c51492f70232283413b841903d1059e0a4801725ee0b4413b811881d7292c00b897501ba11740588a610ec2002c07580672b2a4ca2075c14900162c4a058c01708ee295c0b3816f016225d406e8a4b0016285c04f88c126521e34396882708ca106c07540b1802e25d423b8a5701ba292c0b3822106ea290c0588a63288e1fdc41d935501d713dc52d40b1802e25d4110800b0116076c1df80eb0ff61e4c08380b1099628a20b7c4771496059c0a4800b022613dc1018c2121a9059e0a4835109ee296c089876d002e25d4110800b149611dc52b816f0e861a8c0f98a4302ce28dc2d3416f82920d443ce41498016052452f8219041505260a4800f002e027c50b85e312ea0884005816f14c61d7410c826a82df539c1264149801e2e1400b89750442002c53094890ff61e4c50b801712ea292c460813188ee295a08cc975147630fc52b4113a3fe141a07dc95b2af103160498fa70b8a002c0188007082e44ec20791f10986004c4dd80fb1302044c98b8c270dde0b1c06241139f4e171420791f10016130c01889bb002e027c7d384170b8a47c400586670cbe005400881bf07e21d0c08982590e0d044e0498fa70b8a103c20b91f10016130c01889bb01f6199c32f8007131a1be4104870681f7199c32f80170016162423b84f9013e06fcab1940904e503160be828e813b0f5c02983d480c700044c1404f82265132023d3cf0562116201fc299001600fc02380430232018c02782d50f3e02746128e0d1cee03ec8dd80c481f734ac646813081a339f46468e52813b0464027806317ee0522027c063023200fc02180150026004431f8017009e0e041bd80752ac608fc07d81bd0392054423b81ea809f0464320863f00c6013c0a9406ba026437c5c0897e809f002c01f80470026004426284cf013a13cc0358477081a10bc51e804f08020344a1783d907fd027626784c506a2002c01f80470026140c4c086650396336451e8ab72cf610ac68a40638232002c01f80470026027432086d100c64bbc0a98e9f09f205bc7148cd9147a070455b967b0632034457b8a11087a42b20b7c3510395018e08c809d008e1b44005803f0026004446f806309ee11dc206842f147a51dc009801111be002c0238ba304ad018e009801111be00fc02180470232027436883510532002c031816f07560b1c3cf83cd035630e45f041ab8d620d441b08bb7147a15ec1ab8a1109722f8a0b7c06309fa1b4431c863f123a1dac32082cd19c606ac1ba878106c205bc92787350a5906ae00b81ab15061cd44cb88f68357027c73e8e8b1cf63a1425c88dc80c718e431f891d0ed619043298e7500aa260498b80f5058e09fc0d583770c4e091403141ab920608ec031c1f90dd6018c0f241498232010c16a83510016011c009801111be06f40eb81b0813b052408c804305aa0b44005803f008e005400980110f3e1b3c36886c9036e59bc0d5819f0c3e145cac58153013a13e40c541b782321b4436792f68293046402182d1008e004c029814905064bbca938c470526091411d837682930b541e782d12cde56ac0c0411983a6070c02181b7002a004c0a483010eee08dc08c41c3807e070c0e688cc83a7002c0d641c3839a002c01f804703a6070c5ce41d38086011c00581b708962b3a0e6c043036e0b440088d5d008606dc0058015039a49043bb81ac839b002c00a86cb0d8a1b1c00681ac836f1994023803f00160a6423081b7008e002c01f81c383820c9471441c1a00a394c21e900e836f00fc1ce41b185a209dc1e683ab1d4259bc6e585a30a46033c5e18a5917fa087446c83ec835b2d14159830f202506ae3bb81198b46088a04ec1530f3e131404e8a06822f15841cf8117023103ee1668ce30c36064c14580fb0749069e3a18e0706b60d3a017c46b00c500a601791a91cb600a477a41998ed611dc54c418b8a66150c474418384ca0f7a0b9c00b1cf1051e02981da82831d941ac41398eb6002c24d8365030650a2092c00f0d51047e8c381e28233291c5e095c5177d045e2bb857d0e99043e0878a1b00de2be44b18afc821f01b4038848c810b00c43df8fa723fe0212085c00b219d038616a822704b5016e02d811881a30664a9d40cf895638c49638472816b051c31040b380a64c8a030c00f0bae018412883492416002c5a240a1837a)))) (q (q (ReplayFast.packedGroup 6 0xbc0628210804b0fc48f88967004a02b4b2684510dea4a1432e825317122682017d317079a11dc3288053007e075c0de81c907e200bc0a588df12ce02b41f18451250a34e2017c15516965144487845508e21bd4942816b01b2094a011c023005e000411c823d002a014c6dd88750cce197c4c0822903da381414f4023803200bc000803504724fac11e806500ba006c00a805310ea52fc00783510ca211dc1f084750b2e17148e38047013a3314154802309b100be000863f007601941bd876b0d3a197c017803b002218fc8f8837b009a006c4c084f902aa37ec0ea404d8cbe000401d80650c7e0dec34e876b009a00be079802e809b0044000800f006a019400c801b02ca14cc01d837b0ed6260427c815501f500be00c800108ea0904017403b847a000200ac04d0c8218fc000800f002a104c01d803f002e08ac0d9898101ea11c40a7812d0252054c41683f90d4a133c22a818b01d228f201dc001009a18fc31c8015007e11dc00b815309f216241fc882d029e0dec09486a7046e059a00ac001011e005427c952d00750056000826d06a2046402689810cbe199c04786410c7e005c000800f014e1a7427a81810456005406180910de60cf42af8ab708e203a43934091809a1904000800f07b2024200ac001014e0dd432f8667001e54a4003801501f5029e04780d103d20dea01dc03b08ee197c33380170b12029c0998ac5067e256a053c65f0cce013431c863f196200ec2c4808f09e61604333804d0c82197c000800f04da029c8cd82cb0592135406081ca814f00ec2c0808f017e135405380152a5102fe0008667009a197c0fc80c8814f00041368743007616240478581001e11dc333804d0c82197c31f801709aa54a4009940906f6054411f86f912ae029c166403b8cce0134320865f011e18e4000800f130203448cd8fa72a520044009801507e204843a191870986001c0f485030076101405f804701f6045a068c04d0cce190432f808f0c7218fc00080bd0186032634989168187067c33d816f0cb9030658e8aa481232a940e6408f83aa0134320933f28ce03a4706404d80160134000818f03aa0134000818f267e197c0a98dfb03ce3832026c08f009a005c1ef865f0cce34dc1c58e1a811f01c428983df0002003c00581ba80e3199c6c08e05129d0136333804d1b020d1c4a7404d8a260f7c000800f009a11dc6dd800b218a433c0dd8201086e4c7c863404d8016005c28983df0002003c1a8808f03861a9432c40399e2a063201ac26d000300d401c80010cbe06dc1ef4001800211dc7498035011636ec31a865f000208a400b8089006a037c01c876d013a0e0427b858109f21d1c0c98027209e03241cc86b6806b037c01c80010eda005c31f8639058e0b2c23b865f19e230e41c0837709ee0cfc026822909f2160499f814d006a03ac0fc800b0112030a01ac08902da00d40de811100e2030457b404d89ee02243a1865f08ee19043b683d9249e002c0628a3d009900e603a85eb00021db4005865f08ee16045ba838106ee3a4c27c8181068a4cfc0648a3d163e0e640fc81572662071a000c3810072034408d85eb00020b9400b81350016197c33380271c720ddc19f8091076e014c0789292812317ac0058e471926067c4a78d8108be146c25c831115ee0c6478a83df013a07047f581a3249e024408788d4800300e4333865f002e04d40cf894f0bd6046c1a880ef027236041c0802700162a4c4f680011e2a070a09ac6c905e103be00586370c7a056c02980bd03520ff417c83b51e31034601c866701a236ec32f80ef0c6a48e426786c9088a28bc27e813d06e503be293811b06a217ac1bb815d02910346387863d0c6e197c0ef86c306f900e606280170112199c4c08e730c7218fc08d80d119e21d0c1bb8381004e03bc1728135249e24e40af82450bc200e209ac11b067e19042ad84cf192103be00b8377067e022432080ef181e043c0058af681df005c1c0802713020ddc739863f0cce18e408d80d119e21d0c320924f127209142f0824901de338c1ec8377067e0e040448c91007e237c9c68e9a81a3005c14c864101a20714044898102360d4409a821506ee0cfc1194135826a515c98b8af9058e2cd2068c08915b612ac005809f01a104d6a2b8af9026a33620e2c667130239cc31c86410c7e046c1a881eb07560b1c678931702be157c1e681d7038a074433c92851b460ddc15182b50dae398a0afc63f1ce618e43338cf10a1e14444c0857f0c82057c6b341eb8cce260473986390c7e07ac0f9854f03eb15fc27e41f38c7e18e41bb86a70c82199c7398381004e0b341f4855b099e23120f5c0170112190408d8351072e0f2c0e641e98a06001ca6740018bd600020f3c6671302519c2ae863d0c6e077c2bf84fa83bf18f431b81fe83ab2f44039c0b106ca005c4ee80b100163a8c60080730016082c5ff407388ee2fc40b184f717f501c652681d500e601c44bb41d5933a01bc50c41cd801615c20e5c477038f005c0058e7b219e431426d88031d261dd486382c10b6106ee2b8820082431ce40908403040906de0db81bb06f103c6332865f0c6e18f43b381c3075e1ba4678408f81e2048c04741c39cf6433c2b8843b000e431a0ddc3b707bd06de31e8637123a0be2000c00114d207041528a8e82732b545078ad90272) (q (ReplayFast.packedGroup 6 0x2f645d080150d322f4caea8bd109e6046200fc21d003e0fcc3f987cd0dee0034015876d08ee00d45e7806316f5007e10e805d2a3e1bdc0068017001624cc49a89cd17722f6402c819317a605c4015876d08ee08a4279803503362f44a04802f003d01761f987f30f9a1fec3c9800d001632741ba805d04c6430202ec017001627345bd80db05b20ab48f04059843a52243fb888310761e6c3fe933d00da005202ad0fb21fa1bf487a405184ce28f2026c1e90a09001e00380311de501260059002800f001c0498085018a39640859035207e04748014047801a0bea011c0170112003c023803f0a0a12ac00b80890912564412a800d0045011e01f800d153d00fe00b80890eda00fc0068035001e4afc02c403f802e011c53f8089001e00fc006876d006a09542c08c35024a061a023c017047a022201fc017091100e64eb89d513b2273c1e082250a6a2caa01ac00f25ed00ce006800f139500be5a580f68057002c5eb861312310036000800b0cce197c363885b035a04ac006402981b603745be4027806228f2011d59503c1007e0a280b88037175c153801b04de17ec1c0401b8a92166400f801b046e0c0c0e9401b8a0e006c03080270a9217042cc85d71a16008c522834f04a601740cb40238f3e009a00fc01f0bf6008c00b801b004e15242e185c10b32043414c866100520ae409f81ad0a6616046c480ff09f6227c35684e316363c44a8740298dee491400586e71e2e400486090b5019e00cc560401f80461d9c00b801b00c2009c2a485c30b820434162866112de007c9228a45034e0d3c51f82eb23ca135444f401f802e521c2509340803700ac017801b046e17042cc8597011a007c3bb81d2803700a401785c100560b4401385490b8604343b28e8f00361a8c17182e10502090c15c819f0dce00d40a980490072241c1438589025d00e60a984fd05d209c40ea40358eca1a8c0cf86e7057200d40b488ed007e050201ac52b034e31e2017c0e700fd00ae007801d0053008c03d40278b82009c16a859904de165c2a482cf02f25262013c5c1059e165c2a482d529320b84b2b8725039e16642eb810d00ea009c08a80c706720a1c0d086e70b2200a2013c5c10e4a073c2cc85d7033a4c9412883070046009a014c54d00561412013c34f0896018200dc5990bae1d942ff934125425a5400d83070dd20f3c31d4023805201d404985a5001e19840118665005e00d401380d715ca5682013c38d004d00d6007800b0cc21d9c4b7834b07fa0d6c42d402f80ea074a014c5a5001e024c33086650a92009416a80270702074a013c767027e0d6c8f282b90222135403940258bae152400780530cca19843b38017290e4c941289341040a01d491380252aea254c39289e91c99009617393170556393452240238b3e168c2cc8293248100560d8933d00a21d7436094311d521a5c2d78cd50b9e1a0443287750ee21ecc2f388550c92028a000c01500a6009400094a70b8a00a471d800b27d6007c00c88751b76199c32f83f1297e2e24471803901520aea000c027002a014c01288751b7600042e288f70aca00a4333802307e1009e01880018016005401280170cce197c00080430e0e424c10986588003000400a8029004a014c6dd800b004e00d401c802f090e069201cc01500a600946dd8035001600a4000805304aa0584017c00f007219643af80d5086e00bc4254039801e005c9ec8a3d1c52094c1a2843118de02a423880a0806b009400b8d65004500bea7d8431086611dc23884e1066a57ba013c001002a014c0128dbb0052009c1ba802304a500a60178001001e09b4ab18981004e16040178029000209b4749800f002a014c01288750ca6199cab189810d9208a427c84f7053e077407c821b17a23ad4239402fa62e186c000823708ee00a43298025002a014c333802f03021b2401c820f064e107c2708035008e20dc14a40478e6a075400584728077003cab14029804a00540298070804b000400780251302011c0148fa7267e13e4ab140298cce000402381950cbe009431c958901fa00544c08e4d0532014c007825506a200ec021803f1a224e340118b0f046e237c1bd86b109ee11e4014821b0772097c5778dc5084d011e00a8025130208a472680170532014c000800f018a00ec021803f1a22011c1bd84f9029a03da023ce9306ea086c299848700d500ee00a8025130208a400b80010076009c043837a807700540128981045239340008023131609b4108402580160092017d52d0001009623b83510232005401282cb019a1962012c015004a00bc20b811e805f199c012802308ee194400a86390c7e014c00b802f00764f641668df5017a0fa4383403b804600040078a3d08e211a401281c3002a00bc0298905050a237c470832d1c5100d611b88f5083d00be01280150c7218fc33384770ca2008c029802f03c6472401f938d169624ac27e80bd140a59ec544851f086a0792017c1f50ab5009600a86390c7e199c00084770ca2008c02982c7079a4c5c01780250a0a0dd40c084fd00aa34fc35b826d0d3a1944007836104a611d4278851525090096000826d0ca2008c16393170cce00041f88015079a2edc31f8639005e003c23b8053006a24ac8f8802500760dec37c8e6a80772e24942854f0932135201ac023058e199c00080150c72) (ReplayFast.packedGroup 6 0x3c005800500ee076c01290f523fe0082012c005001e002ca42875e80433e340d78021245d0016007800900f2000c03b835104aa002c0588e87147a436c037801719b200bc534800520fa403ca3f8024805f006c00080630065005e00585270b0201ca004c077001e0954006804f0056017c4c08e7300f6140c0ec84ab002e002401e92470016345c80740098a06005c02e8e730fce23ac032805b213e546ca0380690a4a0024005802e801300249c2401780ba0104475801680bf003c03c800304aa00b423b90750b020174a9b800b21ea403c87e90eb00be3c84197884100621a6a03cc00f001a002c87d4077804606fa01fc03f037d018e381810a80b302c4005806f043a01641d5814706ca3e24907406180de02c202cc00d0419015e006866a80a3003464e404f801a4afa01bc00d0af1009e0068216804300040854009859e0006005800700ea00740188009000200840288a3d0c9e12ec66d8980804301f47094009806200dc00f8027009e0084005812700b201840428009010d00de0938102804f015c005802108be013c00f8127006e095414c8063004e070466f841f0b4208d419f84d70f6a20c44708e2914220c6c62f90a8804309bc00f400985ae018c98b8057003e02240058127006e095414c80af000200240108feb00ee402447282b12716020a010c0af00c6015c14c8127003e0954005897f0013117c01b900520ee39f47c190db046a18343da920104f6002404b8095112a01e40bb8175004102260938057001600dc00f82550532018c02c8085297e04dc2d1897324c60354a1f8feb00ee4022043c27d176d021612a80570532000486e9011166e50fa041c037010603944bf88791141020e0bf90dc80ff00740924017802e06aa03dc017033101ce00b8df080e3005c1e4406d802e1d22035c0171a6d019e00b809e80c7005caba4061802e521a02ec01727d9016600b932480af005c0694049802e268a023c017137900e600b89da806b005c4f14033802e279a017d0f521b6403c87d907d1e42015c45d402d801a12ea012c05f21d5006e00d8025028500a600692bf0321006e023801b08ee393200fc01d0701006e00b805301a6003492292bf020a006a00ac00d1535001e0038bd7002a0d44001847714a600a45298477002e00b462c801506a2000c005802f00660fb43fd8793013e002c00f4033801a0eac0be83b0805f000c1c08014805b000c003802d15f2005c4ea8a5100da00541a8800b00a62fb4ad983c103e2233a016c003002a0d4423b808b14a600a60058017013e2f3c2e98bda803f49c45e74015802e2734011800301622bc4005836d25e5001e001844b049d000e0068007006600d43b68131001a001c01a876d0066000ca8f800b00b2000c5ec800d000e00d43b687390eae000ca8f80170016005411083f50fee1f8c00f81f1046e50645d0401f801a001c01a87570006547c005822107ea1fec3c9800f0212019cab1401593aa1bdc34385470072395425889d0800f02c4016801f002a005c001951f000e0eac0318a5300162dec0148b3e805b007c02e80032a3e0462014c7f30f9a1fec3c9800d23c202bc06d82d104ee0b6200fc007005a005c001951f0756018c3f987cd001a007c1688277005211dc0174043801e003417a402f80161e0c5bd4029801e003400b8a990ece04c200fc0032a3e003400b800b07be4a4c3b38029016e007c0918527030500a600b92930006547c23b806100522732016c017015e000ca8f80070756018c3fd87930f4a31644e6800b23c2041c5458a3903de091a003c255001a005c005800705320b54017802d0542310a016c00d005e003c0858071000e002c80190d10006547c85982cf05aa0a6412a8043005a27240c290c70f7251fc4369233219100be006800705aa003c95f80032a3e005c024806b11f6032c0c99619005e46ec0df402f815e002c04181b9045202dc017406b801e0034169404980e64cc2003c049001a001c035849280e316cc2d6903e80d7005c4e68277002e000ca8f80630fe61f340058b7b01b60b62031c00b07de0fb411089d6800f001c0578003002e26a45a48b150ec248f2024d32300a62062003c06b016601ac0d18017001a012415789a90442000ca8f800b169252243f987cd162a036c00782550216001c2d980631cd21edc3ba85ef0b960b72003c00d1fe240fc0038ef3092a40ca035c00d00920abc00588192006003c40c810b04aa16cc0318e690f6e01ac3ba920306110126007825500e2206408580490b66018c0358d3318660c22039c00d111901c60d1800b00a64c8c80193230c4a0954005806300d60a34864406b801a002c868406380163c62014c00b044200a426381070ec21e4455687f912f1018600589a9169200a40bd405d81162f6a02cc20b17d900be105801f80160262001c00f001a005c3b58a990006003c0069698800713e4006801f2876193400e8c9d0b121604001814d2b15000e0058153016a3e3c7c580030dfa2f6a00fc477003e005c00589cd17b62cfc0588bcf01b61e9c1e280150c961fcc94981db0f9a1fa40c488c305b62ee45ea83df0e3d00ae0069432803f003464e8b7a802b003c0068017002a1dac54c801509f22f441e2800b017613dc5e94015803e0954a8f821d07e61fdc441883b0f361ff40058933126a))) (q (ReplayFast.packedGroup 5 0x11dc008806702e5004600580b108962e141b684f715fe29940b18b02801f004423480070026004404985d7002a00243288001001e565c00b85fb23ae04ea007c01301260054004800f00020064005836913ed00660008011002611b423b85d70ca2006498c8c270156005c2fd95928033004c00880930bae00540048651000a0004006800b268227dc00c80170b2e088c1598964802f026c96d40138022194402b8015002e0024002800f000200343b582d50025005eb2680110012005c00583ab08ee2464025401782260056008865100ea00543b58056802b004400a8477000201341bf4015802201d423480090436001a009c0ed002500460088009001e000400a9205001a0014168401586d2004e144817280230004902838106ee1dac351831d08ae0064052931900ea00a2007c005001a346c007920500d251fc002800d10e201d423b8001001a01ec382400fa40a0a6494c80690de611dca0b947f001e0004022400f801a244403d4009800217aa002c0010bd60014000801e800b098c0b9800380ce000603b80010022003c006826d00064da4002802d00fe2f32002c0110002007428240018022000401e800500ba24c2002c06b0003004401880110036003c00581bf000a00040018a3d0ae202042c08cf5002200740078003130228f42388cfb06a5001600581bf06a20044002800f001a0004009847700061a7c66c857101621c0c10580088027003c0018981147a00b4279815880230044028801300750046005807706a200440078003002a1dac105803518223a8c058401384da008a008c00f009e0034016876d08ee004401f826d05a20b54036858900261be40cd8cff0665004e10f8393052d00460078003005a11dc006800b0026004452e8a4f002e00e424d80e3055a0afc012841910ad005e00b800f005a191c0da401780c2000a008c00d0022346c00b8b590b02010a00bc00d0022346c24d86f7001e11dc009800d0022346c038803f06a2002c001802d0c8e001411080210056005cad983f5087654c2015c35100e200aa010ca2b00de0082009c0130016000c23b8b83008e03740588263005701bcad940138016003c001802d08ee004c5278b17171a011c029957a8027002c0018477001a00fc1a880111a362c640248a2316460374080805300b21e4453e8b210ff22242008c00f0eda00b4015800d25860044009805d0822134426694f70b12038437c843e8023004400c8a12804b192c8c987d105b50086ad986d916ca01645b140178eba28d2004c035182601647518c10800b0024001807706a2003c0058e87000a014c058806f0066005c0068054800b) (q (ReplayFast.packedGroup 1 0x9c02b8651000e10b451e40058002002c8ff8067165d000e00880090226002c0078005001a260422e80031cfa3a247408e2103f6152a008c0090002) (ReplayFast.packedGroup 0 0x9000600041c08005006e1dac00580030da2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38459 : (runProg 6 (evenMask 217) (s38459,get4 s38459 0) p38459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h83 h88 h90 h96 h100 h102 h104 h108 h120 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s38459 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R (R Z7203 u82 82) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),Z4899,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5800 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2691 120),(R Z6670 u122 122),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R Z188 u76 76),Z3858,(R (R Z7410 u88 88) u122 122),(R Z188 u76 76)⟩,⟨Z1052,Z5082,Z1052,Z1052⟩,⟨Z2083,Z6072,Z2083,Z2083⟩,⟨Z2966,(R Z6798 u88 88),Z2966,Z2966⟩⟩,⟨⟨Z364,Z4268,Z7567,Z364⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5278 u38 38) u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z6218 u82 82),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3196,(R Z6915 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R Z589 u44 44),Z4753,(R Z7767 u122 122),(R Z589 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5471 u100 100),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6456,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3357,(R Z7084 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3666,(R Z7225 u82 82),(R u65 Z30 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4936 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1786,Z5958,Z1786,Z1786⟩,⟨(R u113 Z2743 113),(R Z6717 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R Z7488 u122 122),(R u65 Z227 65)⟩,⟨Z1080,(R (R Z5129 u38 38) u102 102),Z1080,Z1080⟩,⟨Z2130,(R Z6116 u88 88),Z2130,Z2130⟩,⟨(R u127 Z3050 127),Z6826,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4435 u38 38) u102 102),Z7640,(R u1 Z421 1)⟩,⟨(R u26 Z1301 26),Z5325,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2344,Z6311,Z2344,Z2344⟩,⟨(R Z3226 u122 122),(R Z6956 u88 88),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z669,Z4782,(R Z7841 u122 122),Z669⟩,⟨Z1494,(R (R (R Z5608 u38 38) u100 100) u102 102),Z1494,Z1494⟩,⟨(R u113 Z2532 113),Z6520,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R Z7106 u122 122),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3743,(R (R Z7247 u82 82) u122 122),(R u65 Z65 65)⟩,⟨(R u83 Z953 83),(R (R Z4981 u76 76) u100 100),(R u83 Z953 83),(R u83 Z953 83)⟩,⟨Z1871,Z5999,Z1871,Z1871⟩,⟨(R u120 Z2794 120),Z6738,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z276,(R Z4052 u76 76),(R Z7510 u88 88),Z276⟩,⟨Z1096,Z5171,Z1096,Z1096⟩,⟨(R u108 Z2163 108),Z6148,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3096 u44 44),Z6854,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z472,(R (R Z4592 u38 38) u102 102),Z7682,Z472⟩,⟨Z1370,(R Z5374 u100 100),Z1370,Z1370⟩,⟨Z2371,(R Z6367 u88 88),Z2371,Z2371⟩,⟨(R u127 Z3252 127),(R Z6991 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z705,Z4809,Z705,Z705⟩,⟨(R u32 (R u26 Z1513 26) 32),(R Z5671 u100 100),(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u113 Z2568 113),Z6563,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3517,Z7131,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3773,(R Z7280 u82 82),(R u83 (R u65 Z128 65) 83)⟩,⟨Z986,(R (R (R Z5027 u38 38) u76 76) u102 102),Z986,Z986⟩,⟨Z1990,Z6043,Z1990,Z1990⟩,⟨(R u120 (R u104 Z2891 104) 120),(R Z6760 u82 82),(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u15 Z318 15),Z4140,(R Z7535 u88 88),(R u15 Z318 15)⟩,⟨(R u83 Z1167 83),Z5218,(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨(R u108 Z2217 108),(R Z6184 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3140 63),Z6893,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4696,Z7727,(R u15 Z518 15)⟩,⟨Z1404,Z5393,Z1404,Z1404⟩,⟨(R Z2399 u102 102),Z6412,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7040 u82 82),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z721,(R (R Z4871 u38 38) u102 102),Z721,Z721⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5769 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R u83 Z2636 83) 113),Z6608,(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,⟨Z3574,(R Z7162 u122 122),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R (R Z7207 u82 82) u88 88),(R u1 Z8 1)⟩,⟨(R u79 Z752 79),(R (R Z4911 u76 76) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1736,(R (R Z5805 u38 38) u102 102),Z1736,Z1736⟩,⟨(R u49 Z2705 49),Z6695,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3864,Z7432,(R (R Z192 u76 76) u100 100)⟩,⟨Z1059,Z5090,Z1059,Z1059⟩,⟨Z2105,Z6088,Z2105,Z2105⟩,⟨(R u26 Z2980 26),(R Z6804 u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R Z378 u40 40),Z4292,(R Z7587 u122 122),(R Z378 u40 40)⟩,⟨(R Z1287 u81 81),(R (R Z5283 u38 38) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2300,(R Z6223 u82 82),Z2300,Z2300⟩,⟨Z3201,Z6935,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),Z4760,Z7783,(R u15 Z621 15)⟩,⟨(R Z1470 u31 31),(R (R Z5477 u38 38) u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6472,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3378,(R Z7089 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,(R Z7229 u82 82),(R u1 Z36 1)⟩,⟨(R u79 Z788 79),(R (R (R Z4943 u38 38) u76 76) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1791,(R Z5963 u82 82),Z1791,Z1791⟩,⟨Z2753,Z6722,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3980,(R Z7495 u88 88),(R u65 Z238 65)⟩,⟨Z1084,(R Z5150 u100 100),Z1084,Z1084⟩,⟨Z2135,Z6122,Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z6830,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4468,Z7646,(R u65 Z437 65)⟩,⟨(R u26 Z1305 26),(R (R Z5343 u38 38) u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2349,Z6336,Z2349,Z2349⟩,⟨(R u63 Z3232 63),(R Z6970 u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z686,(R Z4789 u100 100),Z686,Z686⟩,⟨Z1499,(R Z5616 u100 100),Z1499,Z1499⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6532 u122 122),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3460,Z7114,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3756,(R Z7254 u82 82),(R Z87 u82 82)⟩,⟨(R u83 Z963 83),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u83 Z963 83),(R u83 Z963 83)⟩,⟨(R Z1894 u38 38),Z6015,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2820 63),Z6744,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z287,(R Z4076 u76 76),(R Z7514 u88 88),Z287⟩,⟨Z1112,Z5196,Z1112,Z1112⟩,⟨Z2169,Z6160,Z2169,Z2169⟩,⟨(R u108 Z3107 108),(R Z6873 u122 122),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z481,(R (R Z4601 u38 38) u102 102),(R Z7686 u122 122),Z481⟩,⟨(R u83 Z1381 83),(R Z5380 u100 100),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨Z2377,(R Z6380 u88 88),Z2377,Z2377⟩,⟨(R u127 Z3256 127),Z7003,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z709,Z4843,Z709,Z709⟩,⟨(R u26 Z1517 26),(R (R Z5679 u38 38) u102 102),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2594,Z6572,Z2594,Z2594⟩,⟨Z3530,Z7137,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z146,Z3799,(R Z7288 u82 82),Z146⟩,⟨Z990,(R Z5053 u76 76),Z990,Z990⟩,⟨(R u104 Z2004 104),(R Z6048 u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u120 (R u104 Z2902 104) 120),(R Z6779 u88 88),(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R u79 Z334 79),Z4164,(R Z7540 u88 88),(R u79 Z334 79)⟩,⟨(R u32 Z1184 32),Z5243,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u108 Z2224 108),(R Z6192 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3154 127),(R Z6900 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4720,(R Z7732 u122 122),(R u79 Z550 79)⟩,⟨(R u26 Z1408 26),Z5402,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6420,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7044 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4882,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u32 Z1621 32),(R Z5779 u100 100),(R u32 Z1621 32),(R u32 Z1621 32)⟩,⟨Z2667,Z6620,Z2667,Z2667⟩,⟨Z3589,(R Z7172 u122 122),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R (R Z7213 u82 82) u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z757 79),(R Z4922 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5812 u38 38) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2717 49),Z6704,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3874,Z7442,(R u1 Z200 1)⟩,⟨(R Z1071 u81 81),Z5095,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2110,Z6096,Z2110,Z2110⟩,⟨Z3018,Z6814,Z3018,Z3018⟩⟩,⟨⟨Z390,(R Z4332 u100 100),(R Z7611 u122 122),Z390⟩,⟨(R u26 Z1293 26),Z5314,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2329,(R Z6228 u82 82),Z2329,Z2329⟩,⟨Z3212,Z6944,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z646 79),Z4767,Z7794,(R u79 Z646 79)⟩,⟨Z1480,Z5486,Z1480,Z1480⟩,⟨(R u49 Z2518 49),(R Z6490 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,(R (R Z7094 u88 88) u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3697,(R (R Z7237 u82 82) u122 122),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4948 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1814 u100 100),(R Z5975 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6729,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z261,Z4004,(R (R Z7500 u88 88) u122 122),Z261⟩,⟨Z1088,(R (R Z5157 u38 38) u102 102),Z1088,Z1088⟩,⟨Z2143,Z6132,Z2143,Z2143⟩,⟨Z3071,Z6837,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),Z4512,(R Z7651 u122 122),(R u65 Z447 65)⟩,⟨(R u26 Z1309 26),Z5348,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2355,(R Z6346 u122 122),Z2355,Z2355⟩,⟨(R u63 Z3238 63),Z6979,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z691,Z4793,Z691,Z691⟩,⟨(R u32 Z1503 32),(R (R Z5621 u38 38) u102 102),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2544 49),Z6540,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,Z7119,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R Z7263 u82 82),(R u1 Z92 1)⟩,⟨(R u83 (R Z967 u81 81) 83),(R (R Z5017 u76 76) u100 100),(R u83 (R Z967 u81 81) 83),(R u83 (R Z967 u81 81) 83)⟩,⟨Z1912,Z6024,Z1912,Z1912⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z6749 u82 82),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4100 u76 76),(R Z7520 u88 88),(R Z296 u102 102)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5202,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u108 Z2177 108),(R Z6167 u122 122),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3117 108),(R Z6882 u122 122),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4608 u38 38) u102 102),Z7694,(R Z507 u76 76)⟩,⟨Z1394,(R (R Z5384 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2384,(R Z6394 u88 88),Z2384,Z2384⟩,⟨(R u127 Z3260 127),Z7010,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z713,(R Z4862 u100 100),Z713,Z713⟩,⟨Z1536,(R (R (R Z5754 u38 38) u100 100) u102 102),Z1536,Z1536⟩,⟨(R u113 Z2621 113),Z6586,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3542,Z7143,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z160,Z3816,(R (R Z7292 u82 82) u122 122),Z160⟩,⟨(R u83 Z1006 83),(R (R Z5064 u38 38) u102 102),(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨(R u104 Z2010 104),Z6059,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2921 49),Z6790,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4196,(R Z7555 u88 88),(R u79 Z343 79)⟩,⟨(R u32 Z1196 32),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2241,(R Z6198 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R Z6905 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4735 u76 76),(R Z7740 u122 122),(R u79 Z557 79)⟩,⟨(R u32 Z1413 32),Z5413,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6438,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R Z7050 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),Z4887,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5789 u38 38) u102 102),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2671,(R Z6628 u122 122),Z2671,Z2671⟩,⟨Z3613,(R Z7191 u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R Z7217 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z762 15),(R Z4930 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,Z5839,Z1765,Z1765⟩,⟨(R u113 Z2732 113),(R Z6712 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3880,Z7459,(R u1 Z213 1)⟩,⟨Z1076,Z5101,Z1076,Z1076⟩,⟨Z2116,(R Z6104 u82 82),Z2116,Z2116⟩,⟨(R u63 Z3025 63),Z6819,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4364,(R Z7632 u122 122),(R Z400 u88 88)⟩,⟨(R u26 Z1297 26),Z5319,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2340,(R Z6295 u88 88),Z2340,Z2340⟩,⟨Z3219,(R Z6948 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z657 79),(R Z4774 u100 100),(R Z7814 u122 122),(R u79 Z657 79)⟩,⟨Z1490,Z5504,Z1490,Z1490⟩,⟨(R u113 Z2527 113),Z6500,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3433,Z7101,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z7242 u82 82),(R u1 Z44 1)⟩,⟨(R u83 Z949 83),(R (R Z4956 u76 76) u100 100),(R u83 Z949 83),(R u83 Z949 83)⟩,⟨Z1822,Z5984,Z1822,Z1822⟩,⟨(R u120 Z2783 120),(R Z6734 u88 88),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R Z271 u38 38),Z4024,(R Z7504 u88 88),(R Z271 u38 38)⟩,⟨Z1092,(R (R Z5161 u38 38) u102 102),Z1092,Z1092⟩,⟨Z2153,Z6138,Z2153,Z2153⟩,⟨Z3086,Z6845,Z3086,Z3086⟩⟩,⟨⟨Z455,(R Z4560 u100 100),Z7664,Z455⟩,⟨(R (R Z1363 u19 19) u31 31),(R (R Z5354 u38 38) u102 102),(R (R Z1363 u19 19) u31 31),(R (R Z1363 u19 19) u31 31)⟩,⟨Z2364,(R Z6356 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3248 127),Z6983,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z697,Z4798,Z697,Z697⟩,⟨(R u26 Z1507 26),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2548 49),Z6556,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,Z7125,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3765,(R Z7269 u82 82),(R u83 (R u65 Z117 65) 83)⟩,⟨Z982,(R (R (R Z5022 u38 38) u76 76) u102 102),Z982,Z982⟩,⟨(R Z1922 u102 102),Z6032,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2850 127),(R Z6753 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,(R Z4120 u76 76),(R Z7527 u88 88),Z300⟩,⟨(R (R Z1150 u19 19) u31 31),Z5207,(R (R Z1150 u19 19) u31 31),(R (R Z1150 u19 19) u31 31)⟩,⟨Z2209,(R Z6176 u82 82),Z2209,Z2209⟩,⟨(R u63 Z3126 63),(R Z6887 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4668,Z7701,(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1399 32),(R (R Z5389 u38 38) u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2393,Z6402,Z2393,Z2393⟩,⟨(R u63 Z3265 63),Z7034,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z717,(R Z4867 u100 100),Z717,Z717⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R (R Z5759 u38 38) u100 100) u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2632 113),Z6595,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3553,Z7150,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z165,Z3843,(R Z7402 u88 88),Z165⟩,⟨Z1025,Z5076,Z1025,Z1025⟩,⟨(R u104 Z2065 104),Z6066,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2955 113),(R Z6794 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,Z4240,(R (R Z7563 u88 88) u122 122),Z353⟩,⟨(R u26 Z1236 26),(R Z5273 u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2280 108),(R Z6203 u82 82),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3183,(R Z6909 u82 82),Z3183,Z3183⟩⟩,⟨⟨Z579,(R Z4745 u76 76),Z7763,Z579⟩,⟨(R (R Z1442 u90 90) u96 96),Z5452,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6448 u122 122),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3324,Z7080,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z744 79),Z4892,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5794 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 Z2680 120),Z6663,(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3617,(R Z7199 u82 82),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R (R Z7204 u82 82) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z749 79),Z4900,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5801 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2697 u100 100),(R Z6672 u122 122),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3860,Z7423,(R (R Z189 u76 76) u100 100)⟩,⟨Z1053,Z5084,Z1053,Z1053⟩,⟨Z2084,Z6079,Z2084,Z2084⟩,⟨Z2976,(R Z6800 u88 88),Z2976,Z2976⟩⟩,⟨⟨Z365,(R Z4276 u100 100),(R Z7577 u122 122),Z365⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5279 u38 38) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6219 u82 82),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3197,(R (R Z6916 u82 82) u122 122),Z3197,Z3197⟩⟩,⟨⟨(R Z590 u44 44),Z4756,(R Z7768 u122 122),(R Z590 u44 44)⟩,⟨Z1447,(R (R Z5473 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u108 Z2492 108),Z6458,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3359,(R Z7085 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,(R (R Z7226 u82 82) u122 122),(R u65 Z32 65)⟩,⟨(R u15 Z767 15),(R Z4937 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1787,Z5959,Z1787,Z1787⟩,⟨(R u113 Z2744 113),Z6719,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R Z7489 u88 88),(R u65 Z232 65)⟩,⟨Z1081,Z5134,Z1081,Z1081⟩,⟨Z2131,Z6118,Z2131,Z2131⟩,⟨(R u127 Z3051 127),Z6827,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4436 u38 38) u102 102),Z7641,(R u1 Z424 1)⟩,⟨(R u26 Z1302 26),Z5326,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2345,Z6312,Z2345,Z2345⟩,⟨Z3227,(R Z6957 u88 88),Z3227,Z3227⟩⟩,⟨⟨Z671,Z4784,(R Z7842 u122 122),Z671⟩,⟨Z1495,(R Z5610 u100 100),Z1495,Z1495⟩,⟨(R u113 Z2534 113),Z6524,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3454,Z7107,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3745,(R Z7248 u82 82),(R u65 Z66 65)⟩,⟨(R u83 Z960 83),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u83 Z960 83),(R u83 Z960 83)⟩,⟨Z1885,Z6000,Z1885,Z1885⟩,⟨Z2797,Z6739,Z2797,Z2797⟩⟩,⟨⟨Z281,(R Z4056 u76 76),(R (R Z7511 u88 88) u122 122),Z281⟩,⟨Z1100,Z5189,Z1100,Z1100⟩,⟨(R u108 Z2164 108),Z6155,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3097 u44 44),(R Z6855 u122 122),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4593 u38 38) u102 102),Z7683,(R u26 Z473 26)⟩,⟨Z1371,(R Z5375 u100 100),Z1371,Z1371⟩,⟨(R Z2373 u38 38),(R Z6371 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3253 127),Z6992,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z706,Z4812,Z706,Z706⟩,⟨(R u32 Z1514 32),(R (R Z5673 u38 38) u102 102),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2570 113),(R Z6566 u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3521,Z7133,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R Z7281 u82 82),(R u65 Z129 65)⟩,⟨Z987,(R (R (R Z5028 u38 38) u76 76) u102 102),Z987,Z987⟩,⟨(R Z2001 u40 40),Z6044,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u120 Z2896 120),(R Z6761 u82 82),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u15 Z320 15),Z4144,(R Z7536 u88 88),(R u15 Z320 15)⟩,⟨(R u83 Z1168 83),Z5220,(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨(R u108 Z2218 108),(R Z6186 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3151 127),Z6895,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4704,(R Z7729 u122 122),(R u15 Z519 15)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5395,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨(R Z2400 u102 102),Z6414,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7041 u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z722,(R (R Z4872 u38 38) u102 102),Z722,Z722⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5770 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z6615,Z2647,Z2647⟩,⟨Z3575,Z7168,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R (R Z7209 u82 82) u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1737 u38 38),(R (R Z5806 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2706 49),Z6696,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3866,Z7434,(R (R Z193 u76 76) u100 100)⟩,⟨Z1063,(R Z5092 u100 100),Z1063,Z1063⟩,⟨Z2107,Z6091,Z2107,Z2107⟩,⟨(R u26 Z2981 26),(R (R Z6805 u88 88) u122 122),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z380,Z4300,Z7593,Z380⟩,⟨(R u26 Z1289 26),(R (R Z5284 u38 38) u102 102),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2303,(R Z6224 u82 82),Z2303,Z2303⟩,⟨Z3202,Z6936,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z622 15),Z4761,Z7785,(R u15 Z622 15)⟩,⟨(R Z1471 u31 31),(R (R Z5479 u38 38) u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2509 49),Z6482,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3380,(R Z7091 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R Z7234 u82 82),(R u1 Z37 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4944 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1808,(R Z5964 u82 82),Z1808,Z1808⟩,⟨(R (R Z2774 u38 38) u56 56),Z6725,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3984,(R Z7497 u88 88),(R u65 Z239 65)⟩,⟨Z1085,(R Z5153 u100 100),Z1085,Z1085⟩,⟨Z2136,Z6124,Z2136,Z2136⟩,⟨(R u127 Z3062 127),Z6831,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4476 u100 100),Z7648,(R u65 Z440 65)⟩,⟨(R u26 Z1306 26),Z5344,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2351,Z6340,Z2351,Z2351⟩,⟨(R u63 Z3233 63),Z6971,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,(R (R Z4790 u38 38) u102 102),Z688,Z688⟩,⟨Z1500,(R (R Z5618 u38 38) u102 102),Z1500,Z1500⟩,⟨Z2541,Z6535,Z2541,Z2541⟩,⟨Z3462,Z7115,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R Z7255 u82 82),Z88⟩,⟨(R u83 (R Z964 u81 81) 83),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R u83 (R Z964 u81 81) 83),(R u83 (R Z964 u81 81) 83)⟩,⟨(R Z1896 u38 38),Z6016,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),Z6745,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z290,(R (R Z4084 u76 76) u100 100),(R Z7516 u88 88),Z290⟩,⟨Z1122,(R Z5198 u100 100),Z1122,Z1122⟩,⟨Z2171,Z6163,Z2171,Z2171⟩,⟨(R u108 Z3114 108),Z6878,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z492,(R (R Z4604 u38 38) u102 102),(R Z7687 u122 122),Z492⟩,⟨(R u83 Z1382 83),(R Z5381 u100 100),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨Z2378,(R Z6387 u88 88),Z2378,Z2378⟩,⟨(R u127 Z3257 127),Z7006,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z710,Z4845,Z710,Z710⟩,⟨(R u26 Z1519 26),Z5698,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2595 49),Z6578,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3533,Z7139,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z148,Z3810,(R (R Z7289 u82 82) u122 122),Z148⟩,⟨(R Z995 u19 19),Z5057,(R Z995 u19 19),(R Z995 u19 19)⟩,⟨(R u104 Z2006 104),Z6051,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u120 (R Z2907 u88 88) 120),Z6782,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨(R u79 Z335 79),Z4176,(R Z7543 u88 88),(R u79 Z335 79)⟩,⟨(R u32 Z1187 32),Z5245,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u108 Z2225 108),(R Z6194 u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3162 127),(R Z6902 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4732,Z7735,(R u79 Z551 79)⟩,⟨(R u26 Z1410 26),Z5404,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6428,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z7045 u82 82),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4883,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u32 Z1624 32),(R Z5784 u100 100),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R Z2668 u56 56),Z6623,(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3591,(R (R Z7188 u82 82) u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R (R (R Z7214 u82 82) u88 88) u122 122),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R Z4924 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5813 u38 38) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2719 49),(R Z6706 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3875,Z7444,(R u1 Z201 1)⟩,⟨(R Z1072 u81 81),Z5096,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2112,(R Z6100 u122 122),Z2112,Z2112⟩,⟨(R u63 Z3019 63),Z6815,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4336 u38 38) u102 102),(R Z7622 u122 122),(R u104 Z392 104)⟩,⟨(R u26 Z1294 26),Z5315,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2331,(R (R Z6230 u82 82) u122 122),Z2331,Z2331⟩,⟨Z3213,(R Z6945 u122 122),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z647 79),Z4768,(R Z7795 u122 122),(R u79 Z647 79)⟩,⟨Z1481,Z5490,Z1481,Z1481⟩,⟨(R u49 Z2524 49),(R Z6492 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3397,Z7096,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3701,(R Z7238 u82 82),(R u1 Z41 1)⟩,⟨(R u26 Z875 26),(R Z4950 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1815 u100 100),Z5978,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2778 u38 38),(R Z6730 u122 122),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z268,(R Z4012 u100 100),(R Z7501 u88 88),Z268⟩,⟨Z1089,(R (R Z5158 u38 38) u102 102),Z1089,Z1089⟩,⟨Z2144,Z6134,Z2144,Z2144⟩,⟨Z3073,(R Z6838 u122 122),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4553 u38 38) u100 100) u102 102),Z7657,(R u65 Z449 65)⟩,⟨(R u26 Z1311 26),Z5350,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2358,(R Z6350 u88 88),Z2358,Z2358⟩,⟨(R u63 Z3239 63),Z6980,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z692,Z4794,Z692,Z692⟩,⟨(R u32 Z1504 32),(R (R Z5623 u38 38) u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2545 49),Z6547,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3467,Z7120,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R (R Z7264 u82 82) u122 122),(R u1 Z103 1)⟩,⟨(R u83 (R Z969 u81 81) 83),(R (R Z5019 u76 76) u100 100),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨(R Z1918 u102 102),(R Z6026 u122 122),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 (R u120 Z2841 120) 127),(R (R Z6750 u82 82) u88 88),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4104 u76 76),(R (R Z7521 u88 88) u122 122),(R Z297 u102 102)⟩,⟨(R Z1126 u88 88),Z5203,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2180,(R Z6168 u122 122),Z2180,Z2180⟩,⟨(R Z3119 u122 122),(R Z6883 u122 122),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4616 u38 38) u102 102),Z7695,(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 (R u26 Z1395 26) 32),(R (R Z5385 u38 38) u102 102),(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2386,(R Z6395 u88 88),Z2386,Z2386⟩,⟨(R u127 Z3261 127),Z7024,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z714,(R Z4863 u100 100),Z714,Z714⟩,⟨Z1546,(R (R (R Z5755 u38 38) u100 100) u102 102),Z1546,Z1546⟩,⟨(R u113 Z2622 113),Z6587,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3546,(R Z7144 u122 122),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z161,Z3817,(R Z7399 u88 88),Z161⟩,⟨Z1016,Z5072,Z1016,Z1016⟩,⟨(R u104 Z2013 104),Z6060,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2932 49),Z6791,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4216 u100 100),(R (R Z7556 u88 88) u122 122),(R u79 Z344 79)⟩,⟨(R u32 Z1199 32),(R Z5270 u100 100),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u108 Z2269 108),(R Z6199 u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3166 127),(R Z6906 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4739 u76 76),Z7755,(R Z562 u76 76)⟩,⟨Z1414,Z5414,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6440,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,(R Z7051 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4888,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R (R Z5790 u38 38) u102 102),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R Z2672 u56 56),Z6659,(R Z2672 u56 56),(R Z2672 u56 56)⟩,⟨Z3614,(R Z7192 u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R Z7218 u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R Z4932 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1770,Z5843,Z1770,Z1770⟩,⟨(R u113 Z2733 113),Z6713,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R Z7460 u122 122),(R u65 Z221 65)⟩,⟨Z1077,(R Z5117 u100 100),Z1077,Z1077⟩,⟨Z2121,Z6111,Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z6820,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z406,Z4368,Z7633,Z406⟩,⟨(R u26 Z1298 26),Z5320,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2341,Z6298,Z2341,Z2341⟩,⟨Z3223,(R Z6949 u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4775 u38 38) u102 102),(R Z7817 u122 122),(R u79 Z658 79)⟩,⟨Z1491,Z5505,Z1491,Z1491⟩,⟨(R u113 Z2528 113),Z6504,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3434,Z7103,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R Z7244 u82 82),(R u1 Z45 1)⟩,⟨(R u83 Z950 83),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u83 Z950 83),(R u83 Z950 83)⟩,⟨Z1828,Z5988,Z1828,Z1828⟩,⟨Z2788,Z6735,Z2788,Z2788⟩⟩,⟨⟨(R Z272 u38 38),Z4028,(R Z7506 u88 88),(R Z272 u38 38)⟩,⟨Z1093,(R (R Z5163 u38 38) u102 102),Z1093,Z1093⟩,⟨Z2154,Z6139,Z2154,Z2154⟩,⟨Z3089,Z6846,Z3089,Z3089⟩⟩,⟨⟨Z459,(R Z4568 u100 100),(R Z7666 u122 122),Z459⟩,⟨(R Z1364 u31 31),Z5356,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2367,(R Z6359 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3249 127),Z6986,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,(R Z4803 u100 100),Z702,Z702⟩,⟨Z1510,(R Z5665 u100 100),Z1510,Z1510⟩,⟨(R u49 Z2549 49),Z6558,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3495,Z7126,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R Z7270 u82 82),(R u65 Z118 65)⟩,⟨Z983,(R (R (R Z5023 u38 38) u76 76) u102 102),Z983,Z983⟩,⟨Z1923,(R Z6034 u82 82),Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R Z6754 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4128,(R Z7528 u88 88),(R u15 Z308 15)⟩,⟨(R Z1153 u31 31),(R Z5212 u100 100),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2210 u44 44),(R (R Z6178 u82 82) u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3127 63),Z6888,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z512,Z4680,Z7702,Z512⟩,⟨(R u32 Z1400 32),Z5390,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2395 u102 102),Z6404,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3267 63),(R Z7036 u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z718,(R (R Z4868 u38 38) u102 102),Z718,Z718⟩,⟨(R Z1550 u96 96),(R (R (R Z5760 u38 38) u100 100) u102 102),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 (R u83 Z2633 83) 113),(R Z6598 u122 122),(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,⟨Z3564,(R Z7151 u122 122),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z167,Z3847,(R Z7407 u88 88),Z167⟩,⟨Z1046,(R Z5078 u100 100),Z1046,Z1046⟩,⟨(R u120 (R u104 Z2066 104) 120),Z6067,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u113 Z2956 113),(R Z6795 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z354,Z4252,(R Z7564 u88 88),Z354⟩,⟨Z1261,(R Z5275 u100 100),Z1261,Z1261⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6204 u82 82),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3189,(R Z6911 u82 82),Z3189,Z3189⟩⟩,⟨⟨Z586,(R Z4747 u76 76),Z7764,Z586⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z5464 u38 38) u100 100) u102 102),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2477 u44 44),Z6450,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3325,(R Z7081 u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z745 79),Z4893,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5796 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 Z2684 120),Z6664,(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3618,(R Z7200 u82 82),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R (R Z7205 u82 82) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),Z4903,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5802 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6690,Z2700,Z2700⟩⟩,⟨⟨(R Z190 u100 100),Z3861,Z7430,(R Z190 u100 100)⟩,⟨Z1057,Z5086,Z1057,Z1057⟩,⟨Z2090,Z6080,Z2090,Z2090⟩,⟨Z2977,(R Z6802 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4280 u38 38) u102 102),Z7578,(R Z375 u40 40)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5280 u38 38) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6220 u82 82),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3199,(R Z6932 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R Z591 u44 44),(R Z4758 u100 100),Z7770,(R Z591 u44 44)⟩,⟨Z1452,(R (R Z5474 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u104 Z2494 104),Z6460,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3372,(R Z7086 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3670,(R Z7227 u82 82),(R (R u65 Z34 65) u81 81)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4939 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1788,Z5960,Z1788,Z1788⟩,⟨(R u113 Z2745 113),Z6720,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R Z7490 u88 88),(R u65 Z233 65)⟩,⟨Z1082,Z5137,Z1082,Z1082⟩,⟨Z2133,Z6119,Z2133,Z2133⟩,⟨(R u127 Z3056 127),(R Z6828 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4456,(R Z7642 u122 122),(R u1 Z426 1)⟩,⟨(R u26 Z1303 26),Z5340,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2347,Z6327,Z2347,Z2347⟩,⟨(R Z3228 u122 122),(R (R Z6958 u88 88) u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z677,Z4786,(R Z7850 u122 122),Z677⟩,⟨Z1496,(R Z5613 u100 100),Z1496,Z1496⟩,⟨(R u113 Z2535 113),Z6526,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3456,Z7108,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R Z7251 u82 82),(R u65 Z68 65)⟩,⟨(R u83 Z961 83),(R Z4989 u76 76),(R u83 Z961 83),(R u83 Z961 83)⟩,⟨(R Z1892 u38 38),Z6007,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2804 u102 102),Z6740,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z284,(R Z4064 u76 76),(R Z7512 u88 88),Z284⟩,⟨Z1110,Z5193,Z1110,Z1110⟩,⟨(R u108 Z2166 108),Z6156,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3105 108),(R Z6862 u122 122),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4596 u38 38) u102 102),(R Z7684 u122 122),(R u26 Z475 26)⟩,⟨(R u83 Z1375 83),(R Z5376 u100 100),(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨(R Z2374 u38 38),(R Z6372 u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3254 127),Z6998,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z707,(R (R Z4829 u38 38) u102 102),Z707,Z707⟩,⟨(R u32 Z1515 32),(R (R Z5676 u38 38) u102 102),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u113 Z2573 113),(R Z6568 u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3524,Z7134,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3793,(R (R Z7282 u82 82) u122 122),(R u83 (R u65 Z130 65) 83)⟩,⟨Z988,(R Z5037 u76 76),Z988,Z988⟩,⟨(R Z2002 u40 40),(R Z6046 u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z6762 u82 82),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4152 u100 100),(R Z7537 u88 88),(R u79 Z328 79)⟩,⟨Z1171,(R Z5237 u100 100),Z1171,Z1171⟩,⟨(R u108 Z2219 108),(R Z6188 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3152 127),Z6897,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4708,Z7730,(R u15 Z525 15)⟩,⟨(R u32 (R u26 Z1406 26) 32),Z5396,(R u32 (R u26 Z1406 26) 32),(R u32 (R u26 Z1406 26) 32)⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,⟨(R u127 Z3291 127),(R Z7042 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z723,(R (R Z4874 u38 38) u102 102),Z723,Z723⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5773 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2655,Z6616,Z2655,Z2655⟩,⟨Z3578,(R Z7169 u122 122),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R (R Z7211 u82 82) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R Z4917 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1758,(R (R Z5807 u38 38) u102 102),Z1758,Z1758⟩,⟨(R u49 Z2707 49),(R Z6700 u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z194,Z3868,Z7435,Z194⟩,⟨Z1064,(R (R Z5093 u38 38) u102 102),Z1064,Z1064⟩,⟨Z2108,Z6092,Z2108,Z2108⟩,⟨(R u26 Z2984 26),Z6806,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u104 Z383 104),Z4312,(R Z7596 u122 122),(R u104 Z383 104)⟩,⟨(R u26 Z1290 26),Z5308,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2326,(R Z6226 u82 82),Z2326,Z2326⟩,⟨Z3203,Z6937,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z634 15),Z4764,(R Z7786 u122 122),(R u15 Z634 15)⟩,⟨Z1478,(R (R Z5480 u38 38) u102 102),Z1478,Z1478⟩,⟨(R u49 Z2510 49),Z6487,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3392,(R Z7092 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R Z7235 u82 82),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4945 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1812 u100 100),Z5972,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2775 u56 56),Z6727,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z244,Z3988,(R Z7498 u88 88),Z244⟩,⟨Z1086,(R Z5155 u100 100),Z1086,Z1086⟩,⟨Z2141,Z6128,Z2141,Z2141⟩,⟨(R u127 Z3063 127),Z6835,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4480 u38 38) u102 102),Z7649,(R u65 Z441 65)⟩,⟨(R u26 Z1307 26),Z5345,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2352,Z6343,Z2352,Z2352⟩,⟨(R u63 Z3234 63),Z6972,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z689,Z4791,Z689,Z689⟩,⟨(R u32 (R u26 Z1501 26) 32),(R (R Z5619 u38 38) u102 102),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u49 Z2542 49),Z6536,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3463,(R Z7117 u122 122),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R (R Z7256 u82 82) u122 122),(R u1 Z89 1)⟩,⟨(R u83 (R Z965 u81 81) 83),(R (R Z5014 u76 76) u100 100),(R u83 (R Z965 u81 81) 83),(R u83 (R Z965 u81 81) 83)⟩,⟨Z1897,Z6020,Z1897,Z1897⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6746,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z294,(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z7518 u88 88),Z294⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5199 u38 38) u102 102),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u108 Z2173 108),Z6164,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3115,(R Z6880 u122 122),Z3115,Z3115⟩⟩,⟨⟨Z503,(R (R Z4605 u38 38) u102 102),Z7688,Z503⟩,⟨(R u83 Z1387 83),(R (R Z5382 u38 38) u102 102),(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨Z2380,(R Z6388 u88 88),Z2380,Z2380⟩,⟨(R u127 Z3258 127),Z7007,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z711,(R (R (R Z4859 u38 38) u100 100) u102 102),Z711,Z711⟩,⟨Z1534,Z5704,Z1534,Z1534⟩,⟨(R u49 Z2596 49),Z6579,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3536,Z7141,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z158,Z3813,(R Z7290 u82 82),Z158⟩,⟨(R u83 Z1004 83),Z5061,(R u83 Z1004 83),(R u83 Z1004 83)⟩,⟨(R u104 Z2007 104),Z6056,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2912,Z6783,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z340 79),Z4184,(R (R Z7545 u88 88) u122 122),(R u79 Z340 79)⟩,⟨(R u32 Z1190 32),(R (R Z5249 u38 38) u102 102),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2229,(R Z6195 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3163 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4733 u76 76),Z7737,(R u79 Z555 79)⟩,⟨(R u32 Z1411 32),Z5407,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6435,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z7047 u82 82),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4884,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5785 u100 100),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨(R Z2669 u56 56),Z6624,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3593,(R Z7189 u82 82),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R Z7215 u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R (R Z4927 u76 76) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1762 u100 100),(R (R Z5816 u38 38) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2727 113),(R Z6708 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3876,Z7450,(R u1 Z206 1)⟩,⟨(R Z1074 u81 81),Z5098,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2113,(R Z6102 u82 82),Z2113,Z2113⟩,⟨(R u63 Z3023 63),(R Z6817 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4348,Z7627,(R u104 Z394 104)⟩,⟨(R u26 Z1295 26),(R Z5317 u100 100),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2338,(R (R Z6232 u82 82) u122 122),Z2338,Z2338⟩,⟨Z3217,(R Z6946 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z648 79),Z4769,(R Z7796 u122 122),(R u79 Z648 79)⟩,⟨Z1482,Z5495,Z1482,Z1482⟩,⟨(R u113 Z2525 113),Z6495,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,Z7097,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,(R Z7239 u82 82),(R u1 Z42 1)⟩,⟨Z887,(R Z4951 u76 76),Z887,Z887⟩,⟨Z1817,Z5980,Z1817,Z1817⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6731 u82 82),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4016 u38 38) u102 102),(R Z7502 u88 88),(R Z269 u38 38)⟩,⟨Z1090,(R (R Z5159 u38 38) u102 102),Z1090,Z1090⟩,⟨Z2145,Z6135,Z2145,Z2145⟩,⟨Z3080,Z6842,Z3080,Z3080⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4555 u38 38) u100 100) u102 102),Z7658,(R u65 Z450 65)⟩,⟨(R u26 Z1314 26),Z5351,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2360,(R Z6351 u88 88),Z2360,Z2360⟩,⟨(R u63 Z3241 63),(R Z6981 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,Z4795,Z694,Z694⟩,⟨(R u26 Z1505 26),(R (R Z5624 u38 38) u102 102),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2546 49),Z6548,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3488,Z7122,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R Z7266 u82 82),(R u65 Z115 65)⟩,⟨Z970,(R (R Z5020 u76 76) u100 100),Z970,Z970⟩,⟨(R Z1919 u102 102),(R Z6028 u122 122),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6751 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4108 u76 76),(R Z7522 u88 88),(R Z298 u102 102)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5204,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R Z2187 u122 122),(R Z6174 u82 82),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3124,(R Z6884 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4620 u38 38) u102 102),(R Z7696 u122 122),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1397 26),(R (R Z5386 u38 38) u102 102),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2387,(R (R Z6399 u88 88) u122 122),Z2387,Z2387⟩,⟨(R u127 Z3263 127),(R Z7026 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,(R Z4864 u100 100),Z715,Z715⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R (R Z5756 u38 38) u100 100) u102 102),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2623 113),Z6588,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3547,Z7146,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z162,Z3823,(R Z7400 u88 88),Z162⟩,⟨(R (R Z1022 u82 82) u88 88),Z5073,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2029,Z6063,Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R Z6792 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4224,(R Z7561 u88 88),(R u79 Z346 79)⟩,⟨(R Z1205 u56 56),(R Z5271 u100 100),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 Z2271 108),(R Z6200 u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3175,(R Z6907 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z567,(R (R (R Z4742 u38 38) u76 76) u102 102),Z7756,Z567⟩,⟨Z1429,Z5417,Z1429,Z1429⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6446 u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R (R Z7052 u82 82) u122 122),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z742 79),Z4889,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R (R Z5791 u38 38) u102 102),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R Z2673 u56 56),Z6660,(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3615,(R Z7193 u82 82),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R Z7219 u82 82),(R u65 Z27 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4933 u76 76),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1773,Z5955,Z1773,Z1773⟩,⟨(R u113 Z2738 113),(R Z6714 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3882,(R Z7467 u122 122),(R u65 Z225 65)⟩,⟨Z1078,(R (R Z5118 u38 38) u102 102),Z1078,Z1078⟩,⟨Z2122,Z6112,Z2122,Z2122⟩,⟨(R u127 Z3045 127),Z6821,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4424,Z7634,(R u1 Z414 1)⟩,⟨(R u26 Z1299 26),Z5321,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2342,Z6302,Z2342,Z2342⟩,⟨(R Z3224 u122 122),(R Z6950 u88 88),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z659 79),Z4777,Z7837,(R u79 Z659 79)⟩,⟨Z1492,Z5508,Z1492,Z1492⟩,⟨(R u113 Z2530 113),Z6512,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3437,Z7104,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R Z7245 u82 82),(R u65 Z62 65)⟩,⟨(R u83 Z951 83),(R Z4962 u76 76),(R u83 Z951 83),(R u83 Z951 83)⟩,⟨Z1834,Z5991,Z1834,Z1834⟩,⟨(R u120 Z2790 120),Z6736,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R Z273 u38 38),Z4044,(R Z7508 u88 88),(R Z273 u38 38)⟩,⟨Z1094,(R (R Z5164 u38 38) u102 102),Z1094,Z1094⟩,⟨Z2155,Z6140,Z2155,Z2155⟩,⟨(R Z3094 u44 44),(R Z6847 u122 122),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4576 u100 100),Z7674,(R u26 Z462 26)⟩,⟨(R (R Z1366 u19 19) u31 31),Z5359,(R (R Z1366 u19 19) u31 31),(R (R Z1366 u19 19) u31 31)⟩,⟨(R Z2369 u38 38),(R Z6363 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3250 127),Z6989,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z703,(R (R Z4804 u38 38) u102 102),Z703,Z703⟩,⟨(R u32 (R u26 Z1511 26) 32),(R Z5668 u100 100),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u49 Z2550 49),Z6559,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,(R Z7127 u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3769,(R (R Z7271 u82 82) u122 122),(R u83 (R u65 Z126 65) 83)⟩,⟨Z984,(R (R (R Z5024 u38 38) u76 76) u102 102),Z984,Z984⟩,⟨Z1977,(R Z6035 u82 82),Z1977,Z1977⟩,⟨(R u120 Z2886 120),(R Z6755 u82 82),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u15 Z309 15),Z4129,(R Z7529 u88 88),(R u15 Z309 15)⟩,⟨(R (R Z1154 u19 19) u31 31),(R (R Z5213 u38 38) u102 102),(R (R Z1154 u19 19) u31 31),(R (R Z1154 u19 19) u31 31)⟩,⟨(R Z2212 u44 44),(R (R Z6179 u82 82) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),Z6890,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4688,Z7703,(R u15 Z513 15)⟩,⟨(R u32 Z1401 32),Z5391,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2396 u102 102),Z6408,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7038 u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z719,(R (R Z4869 u38 38) u102 102),Z719,Z719⟩,⟨(R Z1551 u90 90),(R Z5764 u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2634 113),(R Z6600 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3566,Z7159,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z173,Z3848,(R Z7408 u88 88),Z173⟩,⟨Z1048,(R (R Z5079 u38 38) u102 102),Z1048,Z1048⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6068,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u113 Z2958 113),(R Z6796 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z356,Z4256,(R (R Z7565 u88 88) u122 122),Z356⟩,⟨Z1273,(R Z5276 u100 100),Z1273,Z1273⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6211 u82 82),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3194,(R Z6913 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R Z587 u44 44),(R Z4749 u76 76),(R Z7765 u122 122),(R Z587 u44 44)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5465 u100 100),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2478 u40 40),Z6452,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3326,(R Z7082 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z746 79),Z4894,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5797 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2686 120),Z6667,(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3619,(R (R Z7201 u82 82) u122 122),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R (R Z7206 u82 82) u88 88),(R u1 Z7 1)⟩,⟨(R u79 Z751 79),(R Z4906 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1735 u38 38),(R (R Z5803 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2701 49),Z6692,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3863,Z7431,(R (R Z191 u76 76) u100 100)⟩,⟨Z1058,Z5087,Z1058,Z1058⟩,⟨Z2104,Z6087,Z2104,Z2104⟩,⟨(R u26 Z2978 26),(R Z6803 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z377 u40 40),Z4284,Z7579,(R Z377 u40 40)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5281 u38 38) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2295,(R Z6222 u82 82),Z2295,Z2295⟩,⟨Z3200,Z6934,Z3200,Z3200⟩⟩,⟨⟨Z618,(R (R Z4759 u38 38) u102 102),(R Z7775 u122 122),Z618⟩,⟨(R Z1468 u31 31),(R (R Z5475 u38 38) u102 102),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6464,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3375,(R Z7087 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3680,(R Z7228 u82 82),Z35⟩,⟨(R u79 Z786 79),(R (R Z4942 u76 76) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1789,(R Z5962 u82 82),Z1789,Z1789⟩,⟨Z2750,Z6721,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),(R Z3976 u76 76),(R Z7491 u88 88),(R u65 Z237 65)⟩,⟨Z1083,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1083,Z1083⟩,⟨Z2134,Z6120,Z2134,Z2134⟩,⟨(R u127 Z3057 127),Z6829,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4464,Z7643,(R u65 Z434 65)⟩,⟨(R u26 Z1304 26),(R Z5342 u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2348,Z6335,Z2348,Z2348⟩,⟨(R Z3229 u122 122),Z6960,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z680,Z4787,(R Z7851 u122 122),Z680⟩,⟨Z1497,(R Z5615 u100 100),Z1497,Z1497⟩,⟨(R u113 Z2537 113),Z6527,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,Z7112,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3747,(R Z7253 u82 82),(R u65 Z70 65)⟩,⟨(R u83 Z962 83),(R (R Z4992 u76 76) u100 100),(R u83 Z962 83),(R u83 Z962 83)⟩,⟨(R Z1893 u38 38),Z6008,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2806,Z6742,Z2806,Z2806⟩⟩,⟨⟨Z285,(R Z4072 u76 76),(R Z7513 u88 88),Z285⟩,⟨Z1111,Z5195,Z1111,Z1111⟩,⟨Z2167,Z6159,Z2167,Z2167⟩,⟨Z3106,Z6870,Z3106,Z3106⟩⟩,⟨⟨(R u26 Z478 26),(R (R Z4600 u38 38) u102 102),Z7685,(R u26 Z478 26)⟩,⟨(R u83 Z1376 83),(R Z5378 u100 100),(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨Z2375,(R Z6379 u88 88),Z2375,Z2375⟩,⟨(R u127 Z3255 127),Z6999,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z708,(R (R Z4840 u38 38) u102 102),Z708,Z708⟩,⟨(R u32 Z1516 32),(R (R Z5678 u38 38) u102 102),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6571,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3525,(R Z7136 u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3794,(R Z7287 u82 82),Z141⟩,⟨Z989,(R Z5038 u76 76),Z989,Z989⟩,⟨Z2003,(R Z6047 u88 88),Z2003,Z2003⟩,⟨(R u120 (R u104 Z2899 104) 120),(R (R Z6763 u82 82) u122 122),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4156 u38 38) u102 102),(R (R Z7538 u88 88) u122 122),(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),(R (R Z5238 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2223 108),(R Z6190 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3153 127),Z6899,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4716,(R Z7731 u122 122),(R u15 Z531 15)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5399,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6418,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z7043 u82 82),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4875 u38 38) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u32 Z1617 32),(R Z5775 u100 100),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2661,Z6619,Z2661,Z2661⟩,⟨Z3579,(R Z7171 u122 122),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R (R Z7212 u82 82) u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z755 79),(R Z4921 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5810 u38 38) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2712 49),Z6703,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3873,Z7441,(R u1 Z195 1)⟩,⟨(R Z1070 u81 81),Z5094,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2109,Z6095,Z2109,Z2109⟩,⟨Z2986,Z6807,Z2986,Z2986⟩⟩,⟨⟨(R u104 Z386 104),Z4320,(R Z7604 u122 122),(R u104 Z386 104)⟩,⟨(R u26 Z1292 26),Z5309,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2327,(R Z6227 u82 82),Z2327,Z2327⟩,⟨Z3211,Z6943,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z645 79),Z4766,(R Z7793 u122 122),(R u79 Z645 79)⟩,⟨Z1479,Z5484,Z1479,Z1479⟩,⟨(R u49 Z2514 49),Z6488,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3394,(R Z7093 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R Z7236 u82 82),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4946 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1813 u100 100),(R Z5974 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6728,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z247,Z3992,(R Z7499 u88 88),Z247⟩,⟨Z1087,(R Z5156 u100 100),Z1087,Z1087⟩,⟨Z2142,Z6131,Z2142,Z2142⟩,⟨Z3068,Z6836,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z446 65),Z4500,Z7650,(R u65 Z446 65)⟩,⟨(R u26 Z1308 26),Z5346,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2354,Z6344,Z2354,Z2354⟩,⟨(R u63 Z3237 63),Z6973,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z690,Z4792,Z690,Z690⟩,⟨(R u32 Z1502 32),(R (R Z5620 u38 38) u102 102),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2543 49),Z6539,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3464,Z7118,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,(R Z7262 u82 82),(R u1 Z90 1)⟩,⟨(R u83 (R Z966 u81 81) 83),(R (R Z5016 u76 76) u100 100),(R u83 (R Z966 u81 81) 83),(R u83 (R Z966 u81 81) 83)⟩,⟨Z1911,Z6023,Z1911,Z1911⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6747 u122 122),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4092 u76 76),(R Z7519 u88 88),(R Z295 u102 102)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5200,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u108 Z2175 108),(R Z6166 u122 122),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u108 Z3116 108),Z6881,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4607 u38 38) u102 102),Z7693,(R (R Z506 u76 76) u90 90)⟩,⟨Z1390,(R (R Z5383 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2381,(R Z6391 u88 88),Z2381,Z2381⟩,⟨(R u127 Z3259 127),(R Z7008 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z712,(R Z4861 u100 100),Z712,Z712⟩,⟨Z1535,(R (R (R Z5753 u38 38) u100 100) u102 102),Z1535,Z1535⟩,⟨(R u49 Z2597 49),Z6580,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3540,Z7142,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z159,Z3814,(R (R Z7291 u82 82) u122 122),Z159⟩,⟨(R u83 Z1005 83),(R Z5063 u100 100),(R u83 Z1005 83),(R u83 Z1005 83)⟩,⟨(R u104 Z2009 104),Z6058,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2920 49),Z6784,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4188,(R Z7553 u88 88),(R u79 Z341 79)⟩,⟨(R u32 Z1193 32),Z5254,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2235,(R Z6196 u82 82),Z2235,Z2235⟩,⟨(R u127 Z3164 127),(R Z6904 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4734 u76 76),Z7739,(R u79 Z556 79)⟩,⟨(R u32 Z1412 32),Z5408,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6436,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,(R Z7049 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),Z4885,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R Z5788 u100 100),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R Z2670 u56 56),(R Z6626 u122 122),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3595,(R Z7190 u82 82),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R Z7216 u82 82),(R u65 Z23 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1763 u102 102),Z5824,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2731 113),(R Z6710 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3879,Z7458,(R u1 Z211 1)⟩,⟨(R Z1075 u81 81),Z5100,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2115,(R Z6103 u82 82),Z2115,Z2115⟩,⟨(R u63 Z3024 63),Z6818,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z397 104),Z4356,(R Z7631 u122 122),(R u104 Z397 104)⟩,⟨(R u26 Z1296 26),(R (R Z5318 u38 38) u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2339,(R Z6294 u88 88),Z2339,Z2339⟩,⟨Z3218,(R Z6947 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z656 79),Z4771,(R Z7807 u122 122),(R u79 Z656 79)⟩,⟨Z1483,Z5499,Z1483,Z1483⟩,⟨(R u113 Z2526 113),Z6496,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3432,Z7098,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,(R Z7240 u82 82),(R u1 Z43 1)⟩,⟨(R u83 Z948 83),(R Z4954 u76 76),(R u83 Z948 83),(R u83 Z948 83)⟩,⟨Z1821,Z5982,Z1821,Z1821⟩,⟨(R u120 Z2781 120),Z6733,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R Z270 u38 38),Z4020,(R Z7503 u88 88),(R Z270 u38 38)⟩,⟨Z1091,(R (R Z5160 u38 38) u102 102),Z1091,Z1091⟩,⟨Z2146,Z6136,Z2146,Z2146⟩,⟨Z3082,Z6844,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4556 u38 38) u100 100) u102 102),(R Z7659 u122 122),(R u65 Z452 65)⟩,⟨(R (R Z1362 u19 19) u31 31),(R Z5353 u100 100),(R (R Z1362 u19 19) u31 31),(R (R Z1362 u19 19) u31 31)⟩,⟨Z2361,(R Z6354 u88 88),Z2361,Z2361⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6982,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z695,Z4797,Z695,Z695⟩,⟨(R u26 Z1506 26),Z5636,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2547 49),Z6555,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,Z7124,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R Z7268 u82 82),(R u65 Z116 65)⟩,⟨Z981,(R (R (R Z5021 u38 38) u76 76) u102 102),Z981,Z981⟩,⟨(R Z1920 u102 102),Z6031,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),(R Z6752 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4116 u76 76),(R Z7525 u88 88),(R Z299 u102 102)⟩,⟨Z1129,Z5206,Z1129,Z1129⟩,⟨Z2189,(R Z6175 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3125 63),Z6886,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4636,Z7699,(R Z510 u90 90)⟩,⟨(R u26 Z1398 26),(R (R Z5388 u38 38) u102 102),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2390,(R (R Z6400 u88 88) u122 122),Z2390,Z2390⟩,⟨Z3264,(R Z7033 u122 122),Z3264,Z3264⟩⟩,⟨⟨Z716,(R Z4866 u100 100),Z716,Z716⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R (R Z5757 u38 38) u100 100) u102 102),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 (R u83 Z2624 83) 113),Z6592,(R u113 (R u83 Z2624 83) 113),(R u113 (R u83 Z2624 83) 113)⟩,⟨Z3550,Z7148,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z164,Z3830,(R Z7401 u88 88),Z164⟩,⟨Z1023,Z5075,Z1023,Z1023⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6064,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u113 Z2953 113),(R Z6793 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,Z4232,(R Z7562 u88 88),Z349⟩,⟨Z1235,(R Z5272 u100 100),Z1235,Z1235⟩,⟨(R u108 Z2274 108),(R Z6202 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3177,(R Z6908 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z576,(R Z4744 u76 76),(R Z7758 u122 122),Z576⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5449,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2454,(R Z6447 u122 122),Z2454,Z2454⟩,⟨Z3321,Z7071,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z743 79),Z4890,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5792 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u120 Z2678 120),Z6662,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3616,(R Z7196 u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3665,(R Z7224 u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z765 15),(R Z4935 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1774,Z5956,Z1774,Z1774⟩,⟨(R u113 Z2739 113),Z6716,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3883,Z7486,(R u65 Z226 65)⟩,⟨Z1079,(R Z5128 u100 100),Z1079,Z1079⟩,⟨Z2125,(R Z6115 u88 88),Z2125,Z2125⟩,⟨(R u127 Z3049 127),Z6825,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4433 u38 38) u102 102),Z7639,(R u1 Z415 1)⟩,⟨(R u26 Z1300 26),Z5323,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2343,Z6304,Z2343,Z2343⟩,⟨(R Z3225 u122 122),(R Z6955 u88 88),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z660 79),Z4780,(R Z7839 u122 122),(R u79 Z660 79)⟩,⟨Z1493,(R (R Z5589 u38 38) u102 102),Z1493,Z1493⟩,⟨(R u113 Z2531 113),Z6519,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3451,Z7105,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,(R Z7246 u82 82),(R u65 Z63 65)⟩,⟨(R u83 Z952 83),(R Z4964 u76 76),(R u83 Z952 83),(R u83 Z952 83)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5992,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u120 Z2792 120),Z6737,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z275,Z4048,(R Z7509 u88 88),Z275⟩,⟨Z1095,Z5166,Z1095,Z1095⟩,⟨Z2156,Z6147,Z2156,Z2156⟩,⟨(R Z3095 u44 44),Z6850,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4588 u100 100),(R Z7677 u122 122),(R u26 Z471 26)⟩,⟨(R u83 Z1369 83),(R (R (R Z5373 u38 38) u100 100) u102 102),(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨(R Z2370 u38 38),(R Z6364 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3251 127),Z6990,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z704,Z4806,Z704,Z704⟩,⟨(R u32 (R u26 Z1512 26) 32),(R Z5670 u100 100),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R u49 Z2551 49),Z6560,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3510,Z7128,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3771,(R Z7279 u82 82),(R u65 Z127 65)⟩,⟨Z985,(R (R (R Z5025 u38 38) u76 76) u102 102),Z985,Z985⟩,⟨Z1989,(R Z6036 u82 82),Z1989,Z1989⟩,⟨(R u120 (R u104 Z2888 104) 120),(R Z6756 u82 82),(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u15 Z315 15),Z4131,(R (R Z7530 u88 88) u122 122),(R u15 Z315 15)⟩,⟨(R (R Z1155 u19 19) u31 31),Z5215,(R (R Z1155 u19 19) u31 31),(R (R Z1155 u19 19) u31 31)⟩,⟨(R Z2214 u44 44),(R Z6182 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3138 63),Z6892,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4692,(R Z7704 u122 122),(R u15 Z517 15)⟩,⟨Z1402,Z5392,Z1402,Z1402⟩,⟨(R Z2398 u102 102),Z6410,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3270 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z720,(R (R Z4870 u38 38) u102 102),Z720,Z720⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5768 u100 100),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 (R u83 Z2635 83) 113),Z6607,(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,⟨Z3572,Z7160,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z179,Z3854,(R Z7409 u88 88),Z179⟩,⟨Z1051,Z5081,Z1051,Z1051⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6071,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R Z2961 u122 122),(R Z6797 u88 88),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z359,Z4264,(R (R Z7566 u88 88) u122 122),Z359⟩,⟨Z1274,(R (R Z5277 u38 38) u102 102),Z1274,Z1274⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6212 u82 82),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3195,(R Z6914 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R Z588 u44 44),(R Z4750 u76 76),Z7766,(R Z588 u44 44)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5469 u100 100),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6454,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3352,(R Z7083 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z747 79),Z4897,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5798 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2688,Z6668,Z2688,Z2688⟩,⟨Z3620,(R (R Z7202 u82 82) u88 88),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38459 ok38459)
