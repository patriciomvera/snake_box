import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s29994 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 31338833174565) (lf 9150593961442522431532) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967751) (lf 909832140035276850) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194665) (lf 6936741473815424745508) (lf 7584194665) (lf 7584194665))) (node (node (lf 15944059559941) (lf 11543085091) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403384971431) (lf 138550948364346) (lf 131403384971431) (lf 131403384971431)) (node (lf 46734814781461) (lf 1004418179181199434) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477880) (lf 846767996659007526) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1499287) (lf 100065222246416) (lf 1499287) (lf 1499287)) (node (lf 66524279119913) (lf 9298276023513268551766) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718556701) (lf 945846087204503564) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050849) (lf 990889781804892210) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269911) (lf 8265123215508996046876) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 1004418175557320724) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 738671708655091732) (lf 7047258181) (lf 7047258181)) (node (lf 3408183) (lf 891820484265033796) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 8265069182209072152622) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62127843434513) (lf 122607895248952) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990867) (lf 7305739405685070168100) (lf 1990867) (lf 1990867))) (node (node (lf 13892706443) (lf 12483584058) (lf 13892706443) (lf 13892706443)) (node (lf 7583637521) (lf 136353669906516) (lf 7583637521) (lf 7583637521)) (node (lf 990909030104334484) (lf 114356189388880) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298289549712696230074) (lf 91266713714726) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 8043744265628499492880) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 122605478772748) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101304989) (lf 909824986230177804) (lf 15101304989) (lf 15101304989)) (node (lf 3457287) (lf 891813887195267128) (lf 3457287) (lf 3457287))) (node (node (lf 15100813469) (lf 113260972589096) (lf 15100813469) (lf 15100813469)) (node (lf 5436399685) (lf 891817740586237988) (lf 5436399685) (lf 5436399685)) (node (lf 16577781927) (lf 7674674278363839266836) (lf 16577781927) (lf 16577781927)) (node (lf 3260741) (lf 108858899759174) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 15033172020) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 891820484734795844) (lf 1728595) (lf 1728595)) (node (lf 138555110080724) (lf 7748515306650433257508) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 10403094675) (lf 16913031292) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286643) (lf 138555109113976) (lf 33538930286643) (lf 33538930286643)) (node (lf 5973401685) (lf 12818677848) (lf 5973401685) (lf 5973401685)) (node (lf 1056887) (lf 93465736970282) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 8043555121041219354652) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 114355585286156) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 103359999082508) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 990893079266000952) (lf 3522845) (lf 3522845))) (node (node (lf 88255274378863047984037892) (lf 8855401018067335692328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328519692063694914) (lf 1004400584578973734) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7181262891) (lf 7748515297854340235284) (lf 7181262891) (lf 7181262891)) (lf 3440975))) (node (node (node (lf 1384583) (lf 927831143100301328) (lf 1384583) (lf 1384583)) (node (lf 33538124849165) (lf 113261912113206) (lf 33538124849165) (lf 33538124849165)) (node (lf 120410819158163) (lf 107759388057668) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880247) (lf 90167201955876) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371454885892) (lf 8264843985735028801552) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855654) (lf 9150548947436481200212) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 882786895388639244) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 882803390479368242) (lf 2023663) (lf 2023663))) (node (node (lf 990895282853224596) (lf 116558702215196) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 516151) (lf 1004396185324437524) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 114356189265932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309867) (lf 909830484728037436) (lf 3309867) (lf 3309867))) (node (node (lf 88859811084653856798556166) (lf 123156845821996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832771269) (lf 1004410480452206634) (lf 14832771269) (lf 14832771269)) (node (lf 7584210991) (lf 990873288056700948) (lf 7584210991) (lf 7584210991)) (lf 3391835)))) (node (node (node (node (lf 90119) (lf 3309923) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 100067235512366) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532684431) (lf 105015306551346) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991999184976) (lf 765702103586127908) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9887652997285959254020) (lf 954857689941966892) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664260750) (lf 9298167921729048674362) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995510293) (lf 990902975072010314) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 882796793409601574) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 116557896908816) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297257) (lf 9150666044325327929434) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101305051) (lf 90167201529868) (lf 15101305051) (lf 15101305051)) (node (lf 1157563659344281824) (lf 846777890921480248) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1237135) (lf 9150593952646429409308) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 990873288258060308) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 747678908983590932) (lf 6778560549) (lf 6778560549)) (node (lf 3277113) (lf 936856481880997956) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 96218878664843) (lf 8855419035764380090414) (lf 96218878664843) (lf 96218878664843)) (node (lf 62128917192721) (lf 122607895412792) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846315731) (lf 828752497295687716) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842263877932630150) (lf 14228676692) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439150206995) (lf 131955757547606) (lf 32439150206995) (lf 32439150206995)) (node (lf 47834326425623) (lf 115461539430482) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020102025499227553852) (lf 7453331375972059414570) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10537361555) (lf 9298140877041540218896) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 122606686879756) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053717661) (lf 846777889042399244) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293453) (lf 8117477220718175928376) (lf 3293453) (lf 3293453))) (node (node (lf 303139) (lf 123156577386536) (lf 303139) (lf 303139)) (node (lf 7047094343) (lf 1004417077119418404) (lf 7047094343) (lf 7047094343)) (node (lf 8121032807) (lf 828743702276407316) (lf 8121032807) (lf 8121032807)) (node (lf 3375433) (lf 115455700959314) (lf 3375433) (lf 3375433)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (node (lf 3020251149) (lf 981897974504865844) (lf 3020251149) (lf 3020251149)) (node (lf 63228026216531) (lf 1004413780731969604) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 891802892078989348) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 1008922875703066708) (lf 14161207443) (lf 14161207443)) (node (lf 33538661834773) (lf 8855392031758801862734) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510288981) (lf 120953259155548) (lf 6510288981) (lf 6510288981)) (node (lf 974959) (lf 828760193877082162) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 95667980976156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 6376062988) (lf 68723570745373) (lf 68723570745373)) (node (lf 106390194929471084095537184) (lf 891820483057057804) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3522847) (lf 990893080339775544) (lf 3522847) (lf 3522847))) (node (node (lf 125905692598437) (lf 8855446054063609479208) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698537163) (lf 882810541465698342) (lf 14698537163) (lf 14698537163)) (node (lf 16846250155) (lf 882786898073387028) (lf 16846250155) (lf 16846250155)) (lf 3162451))) (node (node (node (lf 92368641507460) (lf 1080953530431176720) (lf 92368641507460) (lf 92368641507460)) (node (lf 103915460059301) (lf 123157516910646) (lf 103915460059301) (lf 103915460059301)) (node (lf 133605361344659) (lf 1004417079401119814) (lf 133605361344659) (lf 133605361344659)) (node (lf 9150697582724241866934) (lf 6936741474914936373286) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117108525670547) (lf 92368640737296) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669491) (lf 9150593983432754987092) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 81369766199308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958079) (lf 909824988243640370) (lf 1958079) (lf 1958079))) (node (node (lf 778273) (lf 131951865233436) (lf 778273) (lf 778273)) (node (lf 1564847) (lf 846758100181942292) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 7248478220) (lf 1876163) (lf 1876163)) (node (lf 3506479) (lf 8117504244514963456060) (lf 3506479) (lf 3506479))) (node (node (lf 127005338443943) (lf 8265069181109560524844) (lf 127005338443943) (lf 127005338443943)) (node (lf 14765654218) (lf 105014769680426) (lf 14765654218) (lf 14765654218)) (node (lf 16175194319) (lf 990873289130475540) (lf 16175194319) (lf 16175194319)) (lf 3178845)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 7046897705) (lf 113261375242286) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125265038) (lf 122607492726834) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140753663541456) (lf 7231925407792333471780) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3154255887) (lf 1080958479508570156) (lf 3154255887) (lf 3154255887)) (node (lf 3154485265) (lf 123159127523406) (lf 3154485265) (lf 3154485265)) (node (lf 121510330785941) (lf 111063493083210) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980599019) (lf 936839987864404006) (lf 16980599019) (lf 16980599019))) (node (node (lf 1515671) (lf 131951059927056) (lf 1515671) (lf 1515671)) (node (lf 1531963) (lf 9298240000213807661152) (lf 1531963) (lf 1531963)) (node (lf 121510733455517) (lf 91266713174028) (lf 121510733455517) (lf 121510733455517)) (node (lf 3219847) (lf 7453367412465659838520) (lf 3219847) (lf 3219847))) (node (node (lf 1826959) (lf 9298275991627431346204) (lf 1826959) (lf 1826959)) (node (lf 47834057990151) (lf 122605479460884) (lf 47834057990151) (lf 47834057990151)) (node (lf 15369543845) (lf 7674647256766074994708) (lf 15369543845) (lf 15369543845)) (node (lf 3440955) (lf 990899676335767620) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498123) (lf 963870381587218484) (lf 129204227498123) (lf 129204227498123)) (node (lf 132506252353743) (lf 909830485197799484) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712098005) (lf 7231970443788607258660) (lf 16712098005) (lf 16712098005))) (node (node (lf 14026940559) (lf 15033720928) (lf 14026940559) (lf 14026940559)) (node (lf 102816619585683) (lf 131956025983066) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 122609640210514) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598973) (lf 882798992432857130) (lf 16980598973) (lf 16980598973))) (node (node (lf 12550627475) (lf 92369446043676) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 122607492284428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 945857082320945164) (lf 794719) (lf 794719)) (node (lf 3178773) (lf 936849883469054008) (lf 3178773) (lf 3178773))) (node (node (lf 1351843) (lf 8855364989270316662824) (lf 1351843) (lf 1351843)) (node (lf 7047159877) (lf 1004423674189283364) (lf 7047159877) (lf 7047159877)) (node (lf 66528037642281) (lf 7674692292762348781588) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162443) (lf 120953527664732) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (node (lf 59927477723179) (lf 1135023662652096564) (lf 59927477723179) (lf 59927477723179)) (node (lf 102157552558725185994768402) (lf 1004418178778546244) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 936838888352776228) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 1117010366271782998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 9298122896727891165262) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794139) (lf 12818677864) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 7231970451485188653106) (lf 2105591) (lf 2105591))) (node (node (lf 121508719730843) (lf 963856087936040988) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021021) (lf 6980100108) (lf 139100906021021) (lf 139100906021021)) (node (lf 1013431976714698912) (lf 107759387836428) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260709) (lf 7748515319844572790844) (lf 3260709) (lf 3260709))) (node (node (lf 1026913085091496068) (lf 95669054717996) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698504331) (lf 1004418176765280294) (lf 14698504331) (lf 14698504331)) (node (lf 68727060930605) (lf 909808494495481876) (lf 68727060930605) (lf 68727060930605)) (lf 3424597))) (node (node (node (lf 5033517067) (lf 981874339434151964) (lf 5033517067) (lf 5033517067)) (node (lf 12617883818) (lf 8265069186607118663734) (lf 12617883818) (lf 12617883818)) (node (lf 8929206032956583854226) (lf 122608834773062) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259417176) (lf 7231952430489609371686) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 117108525670533) (lf 7600833256674315042832) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 8265123247394833252438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 747687700647411724) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067577) (lf 936846586276347954) (lf 8658067577) (lf 8658067577))) (node (node (lf 188431) (lf 8043708243428550230044) (lf 188431) (lf 188431)) (node (lf 614467) (lf 891794096455729172) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 6125057704176870785044) (lf 1892547) (lf 1892547)) (node (lf 3309873) (lf 945859282820808764) (lf 3309873) (lf 3309873))) (node (node (lf 127005875364007) (lf 9150539918246993887276) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 122606955888682) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 7231871364596804927524) (lf 16040911055) (lf 16040911055)) (lf 3293533)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 123156980039726) (lf 12416524453) (lf 12416524453)) (node (lf 7583965263) (lf 891817741928415288) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 801730900605157412) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 1335348) (lf 9731956871) (lf 9731956871)) (node (lf 7583686673) (lf 117661971955796) (lf 7583686673) (lf 7583686673)) (node (lf 14832804037) (lf 1004418179583852624) (lf 14832804037) (lf 14832804037)) (node (lf 16846315707) (lf 945847188192903206) (lf 16846315707) (lf 16846315707))) (node (node (lf 1515681) (lf 8855364976076177129488) (lf 1515681) (lf 1515681)) (node (lf 94905178124558541550665754) (lf 122608834625599) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101305045) (lf 93464394285068) (lf 15101305045) (lf 15101305045)) (node (lf 3285391) (lf 882806689014251576) (lf 3285391) (lf 3285391))) (node (node (lf 6509830173) (lf 11274715176) (lf 6509830173) (lf 6509830173)) (node (lf 963883583311200390) (lf 860288694903832612) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 6912794663) (lf 801722104780570644) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 936857580050448454) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 13825065012) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15101206673) (lf 990895278490615868) (lf 15101206673) (lf 15101206673)) (node (lf 16711983317) (lf 846766896878944292) (lf 16711983317) (lf 16711983317))) (node (node (lf 3422724115) (lf 16107724912) (lf 3422724115) (lf 3422724115)) (node (lf 837769598262853778) (lf 136354475212896) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553951382) (lf 122610311200856) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224522429) (lf 936842186887659562) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698373275) (lf 8855193845887406506012) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504349) (lf 107758515421196) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843423) (lf 101162317971468) (lf 1843423) (lf 1843423)) (node (lf 3326229) (lf 945857082723811384) (lf 3326229) (lf 3326229))) (node (node (lf 1351717) (lf 8855392010868080934952) (lf 1351717) (lf 1351717)) (node (lf 1477237858288402500) (lf 90167202013220) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 1925227) (lf 846758100785922068) (lf 1925227) (lf 1925227)) (lf 3293515))) (node (node (node (lf 11208417415) (lf 774708755769425936) (lf 11208417415) (lf 11208417415)) (node (lf 7315234853) (lf 1135026961187029044) (lf 7315234853) (lf 7315234853)) (node (lf 120410953392339) (lf 107764958167108) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130791) (lf 945846087607533604) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931262867980292) (lf 1117015863829921888) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11363464594523139899412) (lf 9150593980134220103758) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 104576584825608357357895706) (lf 747678904554258444) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056439) (lf 846774593460338738) (lf 2056439) (lf 2056439))) (node (node (lf 990879889489084564) (lf 9297978754052024352796) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 138551150198940) (lf 14966161420) (lf 138551150198940) (lf 138551150198940)) (node (lf 876645) (lf 108858899480588) (lf 876645) (lf 876645)) (node (lf 3211559) (lf 7674737350748855124028) (lf 3211559) (lf 3211559))) (node (node (lf 30239724199943) (lf 113261241024556) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058124478159274122) (lf 105014501376038) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788191944845590572) (lf 936830093333495828) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424599))) (node (node (node (lf 13624369291) (lf 11275624488) (lf 13624369291) (lf 13624369291)) (node (lf 3154468903) (lf 119859250413626) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369477) (lf 108864469827654) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445145505848) (lf 828753597881057318) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3691175943) (lf 95667175669776) (lf 3691175943) (lf 3691175943)) (node (lf 1515577) (lf 8855446079352376918102) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 882795691481792524) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034785) (lf 990889780731117618) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 8043744272225569259548) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 1004413777510744084) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 7231862348601457147924) (lf 1990819) (lf 1990819)) (node (lf 3424565) (lf 990895279094595644) (lf 3424565) (lf 3424565))) (node (node (lf 8486322021408760414342) (lf 8265123224305089069100) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929432590) (lf 882803389875388466) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 747687704002871332) (lf 1974385) (lf 1974385)) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 9298167914032467279916) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858267791) (lf 909824987639660594) (lf 114912858267791) (lf 114912858267791)) (node (lf 8657969261) (lf 7231889378995314442276) (lf 8657969261) (lf 8657969261))) (node (node (lf 24740957921293) (lf 11544059948) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971407) (lf 7896134307331279798330) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076869) (lf 111063492919370) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056315) (lf 7305793449980110340134) (lf 2056315) (lf 2056315))) (node (node (lf 1761431) (lf 102264245534736) (lf 1761431) (lf 1761431)) (node (lf 1405154423445291048) (lf 8855446081551400173658) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 12839366271999406669852) (lf 90165859352588) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249018097) (lf 97863783481394) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269903) (lf 8855419025868775440412) (lf 1269903) (lf 1269903)) (node (lf 15369674949) (lf 105013293285396) (lf 15369674949) (lf 15369674949)) (node (lf 7047258149) (lf 8117306064141126238228) (lf 7047258149) (lf 7047258149)) (node (lf 3424567) (lf 891820485338775620) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 9150512897748741242926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7584096337) (lf 105015709335608) (lf 7584096337) (lf 7584096337)) (node (lf 1990835) (lf 7453313358275015016484) (lf 1990835) (lf 1990835))) (node (node (lf 11745222791) (lf 13087752250) (lf 11745222791) (lf 11745222791)) (node (lf 1369155862459154472) (lf 138552693194836) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1761367) (lf 122609505992784) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 7453313361573549899818) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 8855401004873196158992) (lf 6107144219) (lf 6107144219)) (node (lf 103916399583387) (lf 105014366601228) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218653) (lf 936846584397053964) (lf 139103322218653) (lf 139103322218653)) (node (lf 3178765) (lf 891813888269008952) (lf 3178765) (lf 3178765))) (node (node (lf 1319057) (lf 116559507521576) (lf 1319057) (lf 1319057)) (node (lf 5973270597) (lf 1004411579561197604) (lf 5973270597) (lf 5973270597)) (node (lf 15503777959) (lf 7748461254658811691028) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 114356189331536) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 16107044916) (lf 1417261) (lf 1417261)) (node (lf 50033618231379) (lf 1004411581708681284) (lf 50033618231379) (lf 50033618231379)) (node (lf 136355684057300) (lf 882795692824231972) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 12013707411) (lf 1008919577168183374) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 7896161339924160348238) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510288983) (lf 7248535640) (lf 6510288983) (lf 6510288983)) (node (lf 1056863) (lf 6936804531906789441586) (lf 1056863) (lf 1056863))) (node (node (lf 51129237020685) (lf 8264916049926136627228) (lf 51129237020685) (lf 51129237020685)) (node (lf 33538661785629) (lf 115455096930316) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555800657) (lf 990895278289027084) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359007) (lf 101162049798200) (lf 3359007) (lf 3359007))) (node (node (lf 88255274414891845003001860) (lf 9150548923247225389096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12175256455500754599946) (lf 860288695038050342) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943819) (lf 882786896731209748) (lf 16040943819) (lf 16040943819)) (lf 3457359))) (node (node (node (lf 1187973) (lf 981891930814890000) (lf 1187973) (lf 1187973)) (node (lf 59927477723173) (lf 116560447045686) (lf 59927477723173) (lf 59927477723173)) (node (lf 133604958691475) (lf 122608700719172) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577781975) (lf 990882084955062308) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981059645553156100) (lf 8855139796094808195088) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 93696104730989123407855638) (lf 8265123246295321624660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 909808493555515404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023647) (lf 882803390747803698) (lf 2023647) (lf 2023647))) (node (node (lf 270363) (lf 117658213859356) (lf 270363) (lf 270363)) (node (lf 516143) (lf 860285395295158292) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 114356457701388) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 8117477222917199183932) (lf 3326251) (lf 3326251))) (node (node (lf 88859811120682653817520134) (lf 131952938975276) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 120960239354052) (lf 891817740988891178) (lf 120960239354052) (lf 120960239354052)) (node (lf 7449731119) (lf 81370840498196) (lf 7449731119) (lf 7449731119)) (lf 3473755)))) (node (node (node (node (lf 155655) (lf 3342691) (lf 155655) (lf 155655)) (node (lf 3825541157) (lf 8855256906177794457646) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092566125297862) (lf 97862910935090) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753663541456) (lf 765702103854563364) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 9887652997286160605188) (lf 963864889196724268) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1071961176664227982) (lf 116562057658446) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544200349672429731860) (lf 111063493050442) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8255332443) (lf 891803991590617126) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642887) (lf 117657408552976) (lf 14429642887) (lf 14429642887)) (node (lf 16711622839) (lf 9298239996915272777818) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218715) (lf 801731996492808204) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162371) (lf 8117414170323392626744) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 9298167905236374257692) (lf 1564823) (lf 1564823)) (node (lf 5839118407) (lf 1004423673115541524) (lf 5839118407) (lf 5839118407)) (node (lf 13134568226422339960868) (lf 7231925398996240449556) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3326265) (lf 8117513256112264724548) (lf 3326265) (lf 3326265)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 8855446057362144362542) (lf 129204361732267) (lf 129204361732267)) (node (lf 15101206735) (lf 882810542942093372) (lf 15101206735) (lf 15101206735)) (node (lf 16846315699) (lf 8117396144929766834212) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 14362632278) (lf 1187857) (lf 1187857)) (node (lf 63225878454323) (lf 136353804124246) (lf 63225878454323) (lf 63225878454323)) (node (lf 65426781003799) (lf 115455096979538) (lf 65426781003799) (lf 65426781003799)) (node (lf 14020102025499227422780) (lf 846770195413827626) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10537361547) (lf 8855446040869469945872) (lf 10537361547) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 105014769303564) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980353181) (lf 891813885987192844) (lf 16980353181) (lf 16980353181)) (node (lf 3326221) (lf 909828286778523704) (lf 3326221) (lf 3326221))) (node (node (lf 319523) (lf 131952670539816) (lf 319523) (lf 319523)) (node (lf 7047159879) (lf 1004418176631062564) (lf 7047159879) (lf 7047159879)) (node (lf 8121032805) (lf 828743702544842772) (lf 8121032805) (lf 8121032805)) (node (lf 3424585) (lf 115455969394770) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9666409167489918418951) (lf 3408255) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 7315234859) (lf 1008919572671742004) (lf 7315234859) (lf 7315234859)) (node (lf 50033618214931) (lf 936856481008582724) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147507) (lf 891802893152731172) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013756563) (lf 1080980466318344227) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 8043744299713359953998) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769429) (lf 122610311299164) (lf 66526963769429) (lf 66526963769429)) (node (lf 909407) (lf 8117396152626348228658) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280076) (lf 8855220867485170778140) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11658900734476825231388) (lf 14965997580) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 106390194929471084095471648) (lf 936856480001851404) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178789) (lf 101162318364728) (lf 3178789) (lf 3178789))) (node (node (lf 774711505958748292) (lf 9150593959243499175976) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15772278987) (lf 882796792805621798) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 891794095985967124) (lf 15772246187) (lf 15772246187)) (lf 3227987))) (node (node (node (lf 1138699) (lf 1135014318145765392) (lf 1138699) (lf 1138699)) (node (lf 103365704237220) (lf 131953610063926) (lf 103365704237220) (lf 103365704237220)) (node (lf 8929206034056162730178) (lf 1004418178912763974) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 765703203097755686) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 8264898028930557345808) (lf 10537312389) (lf 10537312389)) (node (lf 135801968418983) (lf 9298167936022699835476) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 990873288056143884) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1827007) (lf 909824988512075826) (lf 1827007) (lf 1827007))) (node (node (lf 221207) (lf 136349911810076) (lf 221207) (lf 221207)) (node (lf 1597507) (lf 882810540257738772) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 120953259130892) (lf 1876131) (lf 1876131)) (node (lf 3178801) (lf 936852083566051388) (lf 3178801) (lf 3178801))) (node (node (lf 100616656707719) (lf 7896161321232462676012) (lf 100616656707719) (lf 100616656707719)) (node (lf 14765605060) (lf 1004423674591936554) (lf 14765605060) (lf 14765605060)) (node (lf 16175194287) (lf 81371109064724) (lf 16175194287) (lf 16175194287)) (lf 3195229)))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 1138821) (lf 1138821)) (node (lf 101716168335525) (lf 116559910174766) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092016033906830) (lf 105015306715186) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541456) (lf 7674647265562168016932) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5301739535) (lf 11678277678) (lf 5301739535) (lf 5301739535)) (node (lf 7583686701) (lf 131955220676686) (lf 7583686701) (lf 7583686701)) (node (lf 14295916741) (lf 111057922941002) (lf 14295916741) (lf 14295916741)) (node (lf 16980599003) (lf 8117504232420335550502) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319061) (lf 136349106503696) (lf 1319061) (lf 1319061)) (node (lf 33539064487979) (lf 9298276029010826690656) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 846770192460890124) (lf 16980353243) (lf 16980353243)) (node (lf 3227907) (lf 7674728341350577111096) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627507527822) (lf 94569274638376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821735768159698950) (lf 81371108990996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 7748434233061047418900) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 107759119564868) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 981884780365135924) (lf 102816082649227) (lf 102816082649227)) (node (lf 123709085573265) (lf 105015977639996) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980533461) (lf 7674692301558441803812) (lf 16980533461) (lf 16980533461))) (node (node (lf 14027071633) (lf 15033172035) (lf 14027071633) (lf 14027071633)) (node (lf 133603213631667) (lf 136354072559706) (lf 133603213631667) (lf 133603213631667)) (node (lf 118211661586583) (lf 122609640243282) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067049149) (lf 882798992701292586) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698111123) (lf 7822176177757792567324) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 122607894986764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 101160975794188) (lf 778331) (lf 778331)) (node (lf 3227925) (lf 8117504242315940200504) (lf 3227925) (lf 3227925))) (node (node (lf 1368227) (lf 7896161319033439420456) (lf 1368227) (lf 1368227)) (node (lf 7047159889) (lf 105014367158308) (lf 7047159889) (lf 7047159889)) (node (lf 7584161833) (lf 7748479269057321205780) (lf 7584161833) (lf 7584161833)) (lf 3195211))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (node (lf 59926403964941) (lf 981902372551442484) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438002440724053245970) (lf 107758515585092) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986798679) (lf 8117504231320823922724) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 1008926174237950042) (lf 1220629) (lf 1220629)) (node (lf 33538661720085) (lf 8265123242996786741326) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398278219) (lf 7248609375) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105583) (lf 7674692309255023198258) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682645) (lf 1008892084880834588) (lf 121506840682645) (lf 121506840682645)) (node (lf 139100905906333) (lf 14966128652) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564941984) (lf 936857579513495564) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3309861) (lf 882808886963765308) (lf 3309861) (lf 3309861))) (node (node (lf 1026915284114751620) (lf 11543150636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772246155) (lf 105014501244966) (lf 15772246155) (lf 15772246155)) (node (lf 110016824881924623630630956) (lf 909808495569223700) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3490133))) (node (node (node (lf 11476787339) (lf 1008892084880695324) (lf 11476787339) (lf 11476787339)) (node (lf 103365704237220) (lf 113262180548666) (lf 103365704237220) (lf 103365704237220)) (node (lf 8929206034056095482002) (lf 990900776048754758) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259417144) (lf 7305739406784581795878) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 954848892909928580) (lf 7895981161854204739600) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 8855419057754612645974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 765702099425329164) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067569) (lf 945853784188928050) (lf 8658067569) (lf 8658067569))) (node (node (lf 778263) (lf 8265069172313467502620) (lf 778263) (lf 778263)) (node (lf 680003) (lf 1004411578487455764) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 6567779561946705330196) (lf 1892515) (lf 1892515)) (node (lf 3162419) (lf 990895278289256508) (lf 3162419) (lf 3162419))) (node (node (lf 6715398561535624495238) (lf 8265105209906579554348) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028197556295) (lf 860288695843356722) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 7305658340891777351716) (lf 16040911023) (lf 16040911023)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 1138823) (lf 1138823)) (node (lf 101166412513444) (lf 131953073193006) (lf 101166412513444) (lf 101166412513444)) (node (lf 5436465169) (lf 1004411580903374904) (lf 5436465169) (lf 5436465169)) (node (lf 13651140118578511626290) (lf 801730900873592868) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 11745239183) (lf 1597492) (lf 11745239183) (lf 11745239183)) (node (lf 3020234769) (lf 119860995244116) (lf 3020234769) (lf 3020234769)) (node (lf 121510330671253) (lf 114355585351760) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250203) (lf 990883183661350950) (lf 16846250203) (lf 16846250203))) (node (node (lf 101165808402580) (lf 9150512881256066826256) (lf 101165808402580) (lf 101165808402580)) (node (lf 94905178124558541550600218) (lf 14966128703) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218709) (lf 93465736462348) (lf 139103322218709) (lf 139103322218709)) (node (lf 3318163) (lf 882806689282687032) (lf 3318163) (lf 3318163))) (node (node (lf 6509830161) (lf 1080956277062271016) (lf 6509830161) (lf 6509830161)) (node (lf 1035941177349128326) (lf 882810541331480612) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911047) (lf 6936804515414115024916) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 936857581124190278) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3375485) (lf 1220741) (lf 1220741)) (node (lf 8633913991695816810658) (lf 14227767348) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16174948497) (lf 105015977771068) (lf 16174948497) (lf 16174948497)) (node (lf 16980418773) (lf 846766897147379748) (lf 16980418773) (lf 16980418773))) (node (node (lf 5570207763) (lf 16644333688) (lf 5570207763) (lf 5570207763)) (node (lf 1089973376620322978) (lf 138553498501216) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1108007568553853078) (lf 12818645080) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980353213) (lf 990885382684606506) (lf 16980353213) (lf 16980353213))) (node (node (lf 8043618171440365453450) (lf 9150341751067296202780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 122608834625548) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827035) (lf 909830483788398604) (lf 1827035) (lf 1827035)) (node (lf 3375389) (lf 8117513249515194957880) (lf 3375389) (lf 3375389))) (node (node (lf 29140078370853) (lf 9150539916047970631720) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 122606553235492) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 846758101054357524) (lf 7449976939) (lf 7449976939)) (lf 3342667))) (node (node (node (lf 13355901063) (lf 107212047810576) (lf 13355901063) (lf 13355901063)) (node (lf 4094009357) (lf 1080987063388209204) (lf 4094009357) (lf 4094009357)) (node (lf 133605092925651) (lf 107759119622212) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130775) (lf 945846088681275428) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046450943836164) (lf 6420169578360718196752) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 9298167932724164952142) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 801722100888010764) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056431) (lf 7305793456577180106802) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615939732) (lf 102265050841116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1135011022429847708) (lf 738671709124853780) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 876647) (lf 945870276460675084) (lf 876647) (lf 876647)) (node (lf 3326247) (lf 891816086218522684) (lf 3326247) (lf 3326247))) (node (node (lf 56628003266567) (lf 116559775957036) (lf 56628003266567) (lf 56628003266567)) (node (lf 14027415749) (lf 105014501408806) (lf 14027415749) (lf 14027415749)) (node (lf 13429788193594314358828) (lf 936830093601931284) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3490135))) (node (node (node (lf 13624500363) (lf 13087604776) (lf 13624500363) (lf 13624500363)) (node (lf 7449468967) (lf 123157785346106) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 122608834936902) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872528070709319761976) (lf 7453331373773036159014) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 5838921751) (lf 7895990169053459496976) (lf 5838921751) (lf 5838921751)) (node (lf 31339772813353) (lf 9150593984532266614870) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057749) (lf 891802890870751244) (lf 68725987057749) (lf 68725987057749)) (node (lf 8657969249) (lf 97863514914866) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 8265105201110486532124) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 936830092729516052) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 7453223277486374420500) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506485) (lf 990895279363031100) (lf 3506485) (lf 3506485))) (node (node (lf 8486322024707295297670) (lf 8855419034664868462636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858300615) (lf 1004410480989077554) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856946281) (lf 8117315080136474017828) (lf 62129856946281) (lf 62129856946281)) (lf 3473761))))) (node (node (node (node (node (lf 286725) (lf 3228003) (lf 286725) (lf 286725)) (node (lf 3825541159) (lf 11677368366) (lf 3825541159) (lf 3825541159)) (node (lf 131405532717255) (lf 936853737799548978) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194641) (lf 7305676355290286866468) (lf 7584194641) (lf 7584194641))) (node (node (lf 9887652990688889487364) (lf 13087637548) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855780147877691534) (lf 8265069188806141919290) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133264076821) (lf 111057050468426) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389615731) (lf 7674728331454972461094) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159251) (lf 9150422809263519252496) (lf 12282159251) (lf 12282159251)) (node (lf 1405189058262892584) (lf 9150593986731289870426) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 12839492374438441861148) (lf 990882084149297164) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249018081) (lf 7231970454783723536440) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564827) (lf 9150566931048665137180) (lf 1564827) (lf 1564827)) (node (lf 14295801989) (lf 81370236518420) (lf 14295801989) (lf 14295801989)) (node (lf 7315693637) (lf 738671709728833556) (lf 7315693637) (lf 7315693637)) (node (lf 3506487) (lf 936856480538820676) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597579) (lf 3506545) (lf 1597579) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 8265096203806836424750) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6510223377) (lf 101162049855544) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 7674674287159932289060) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 13825761358) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 119861129461846) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 114362027966544) (lf 48934106587207) (lf 48934106587207)) (node (lf 68726792364093) (lf 828755795830571050) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959644179) (lf 8265123208911926280208) (lf 3959644179) (lf 3959644179)) (node (lf 138001394393259) (lf 122606552645644) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353237) (lf 97863514603532) (lf 16980353237) (lf 16980353237)) (node (lf 3244301) (lf 7748542339243313807416) (lf 3244301) (lf 3244301))) (node (node (lf 1843361) (lf 117659019165736) (lf 1843361) (lf 1843361)) (node (lf 7047012421) (lf 909832139095752740) (lf 7047012421) (lf 7047012421)) (node (lf 1108016365720617126) (lf 828743701202665492) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342661) (lf 114356457766992) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 3020251173) (lf 16643981364) (lf 3020251173) (lf 3020251173)) (node (lf 63228026200147) (lf 909834889686761540) (lf 63228026200147) (lf 63228026200147)) (node (lf 138554707312852) (lf 882795693897973796) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 14161191059) (lf 1008919579315667022) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579221) (lf 8043735292514105196622) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769431) (lf 14966161496) (lf 66526963769431) (lf 66526963769431)) (node (lf 1007735) (lf 7453313365971596410930) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569877) (lf 9297933718055750565916) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570810925) (lf 122609640030220) (lf 68723570810925) (lf 68723570810925)) (node (lf 106390194929471084095537232) (lf 103361072824332) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3473695) (lf 101162318233656) (lf 3473695) (lf 3473695))) (node (node (lf 88255274414894044026257412) (lf 8265123222106065813544) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12175328513094792527882) (lf 1004403883113906214) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943787) (lf 8117450179329202356244) (lf 16040943787) (lf 16040943787)) (lf 3490127))) (node (node (node (lf 1384581) (lf 1008895936393117712) (lf 1384581) (lf 1384581)) (node (lf 59926403915789) (lf 117659958689846) (lf 59926403915789) (lf 59926403915789)) (node (lf 133605361377491) (lf 909835989198389318) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 990882085223497764) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 9150287701274697891856) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730988573316399126) (lf 9150566961834990714964) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8191345281055680184474) (lf 936830091722391564) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023615) (lf 7674737345251296985138) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 119857237147676) (lf 270359) (lf 270359)) (node (lf 1564859) (lf 801722103908155412) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 120952453791756) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 909830485801779260) (lf 3359023) (lf 3359023))) (node (node (lf 100617059377319) (lf 136350985551916) (lf 100617059377319) (lf 100617059377319)) (node (lf 120960239354052) (lf 1004411579963850794) (lf 120960239354052) (lf 120960239354052)) (node (lf 16175194347) (lf 81371108933652) (lf 16175194347) (lf 16175194347)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 102266258800686) (lf 7046766629) (lf 7046766629)) (node (lf 8191291231262545068174) (lf 122607492595762) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17181843694) (lf 6789203550022498926628) (lf 17181843694) (lf 17181843694))) (node (node (lf 1171471) (lf 1008900885470511148) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 117661569302606) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330785989) (lf 111057654505546) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255135803) (lf 891803992664358950) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 119856431841296) (lf 14429905047) (lf 14429905047)) (node (lf 16711622825) (lf 9298276025712291807322) (lf 16711622825) (lf 16711622825)) (node (lf 14832853205) (lf 846767993437601804) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 846777891995222072) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 9150666010240467468316) (lf 1826967) (lf 1826967)) (node (lf 6912860231) (lf 105013293416468) (lf 6912860231) (lf 6912860231)) (node (lf 1876165) (lf 7305712375291212873748) (lf 1876165) (lf 1876165)) (node (lf 3359035) (lf 945863680867319876) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 102815948431499) (lf 12214255668) (lf 102815948431499) (lf 102815948431499)) (node (lf 16174948559) (lf 882808887433527356) (lf 16174948559) (lf 16174948559)) (node (lf 16309182643) (lf 828752498369429540) (lf 16309182643) (lf 16309182643))) (node (node (lf 5435957261) (lf 14362894422) (lf 5435957261) (lf 5435957261)) (node (lf 92487031301390908245950482) (lf 138552827412566) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151126) (lf 122609640079442) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025498287898684) (lf 846770195682263082) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 12550643867) (lf 9150593946049359642640) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 122606955347980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9298167940976811344028) (lf 909828284765110284) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3375377) (lf 909828287046959160) (lf 3375377) (lf 3375377))) (node (node (lf 352291) (lf 136350717116456) (lf 352291) (lf 352291)) (node (lf 5973352517) (lf 105014367027236) (lf 5973352517) (lf 5973352517)) (node (lf 7047258153) (lf 7231970434992514236436) (lf 7047258153) (lf 7047258153)) (node (lf 3457353) (lf 120953259130968) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1171591) (lf 3441023) (lf 1171591) (lf 1171591)) (node (lf 24741897609229) (lf 1080977167783411764) (lf 24741897609229) (lf 24741897609229)) (node (lf 63228026183699) (lf 1004417079266902084) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147495) (lf 891802893421166628) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 1008923975214694486) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286629) (lf 8265105228598277226574) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120901717) (lf 120953527591004) (lf 8120901717) (lf 8120901717)) (node (lf 115457138689183988937637950) (lf 828760194950823986) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914386186389) (lf 10469408796) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399599773) (lf 122610311200780) (lf 103916399599773) (lf 103916399599773)) (node (lf 106390194929471083827036192) (lf 107758045659148) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3195173) (lf 7305793462074738245692) (lf 3195173) (lf 3195173))) (node (node (lf 1026915284316102818) (lf 9298167911833444024360) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13893197963) (lf 1004410480183771174) (lf 13893197963) (lf 13893197963)) (node (lf 1126030764498567338) (lf 891794097059708948) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3277139))) (node (node (node (lf 2885787659) (lf 10940022812) (lf 2885787659) (lf 2885787659)) (node (lf 103365704237220) (lf 136351656640566) (lf 103365704237220) (lf 103365704237220)) (node (lf 8043744303020015894674) (lf 108864469663814) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528440164409) (lf 801732000116785190) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14295474325) (lf 8855193839290336739344) (lf 14295474325) (lf 14295474325)) (node (lf 135801968418967) (lf 9150666041026793046100) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810525) (lf 81370839941132) (lf 1810525) (lf 1810525)) (node (lf 9445859000902036996286) (lf 8117504239017405317170) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 516123) (lf 138548935098396) (lf 516123) (lf 516123)) (node (lf 565315) (lf 882786897200971796) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 120953527566348) (lf 1925351) (lf 1925351)) (node (lf 3211569) (lf 936852083834486844) (lf 3211569) (lf 3211569))) (node (node (lf 127005875314855) (lf 8265096202707324796972) (lf 127005875314855) (lf 127005875314855)) (node (lf 14765654212) (lf 105014769811498) (lf 14765654212) (lf 14765654212)) (node (lf 16040943823) (lf 6789149506826970382372) (lf 16040943823) (lf 16040943823)) (lf 3244381)))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 117659421818926) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 882810542673657912) (lf 1712209) (lf 1712209)) (node (lf 17181843664) (lf 7748434241857140441124) (lf 17181843664) (lf 17181843664))) (node (node (lf 5301985295) (lf 11677491246) (lf 5301985295) (lf 5301985295)) (node (lf 3154452497) (lf 136353267253326) (lf 3154452497) (lf 3154452497)) (node (lf 117112149942421) (lf 122609103372362) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980598971) (lf 936839988938145830) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416458901) (lf 138548129792016) (lf 12416458901) (lf 12416458901)) (node (lf 94902964506261946789871642) (lf 9298276037806919712880) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14832853149) (lf 882798990016725004) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 7748515317645549535288) (lf 3252619) (lf 3252619))) (node (node (lf 1318945) (lf 8855211866882985787432) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 122605479493652) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 801722103438393364) (lf 7047274567) (lf 7047274567)) (node (lf 3522875) (lf 107759388000324) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 129205167055019) (lf 12482723892) (lf 129205167055019) (lf 129205167055019)) (node (lf 132505178595473) (lf 103360469073980) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980582629) (lf 846766895805202468) (lf 16980582629) (lf 16980582629))) (node (node (lf 114359947894926) (lf 15033983072) (lf 114359947894926) (lf 114359947894926)) (node (lf 133602945163411) (lf 138553095848026) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108007568553951430) (lf 120959097602136) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249050845) (lf 891806191687614506) (lf 17249050845) (lf 17249050845))) (node (node (lf 12550627467) (lf 8043537106642709839900) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 122608163454988) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 990893079265738764) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 936849884542795832) (lf 3277077) (lf 3277077))) (node (node (lf 1400995) (lf 8043735271623384268840) (lf 1400995) (lf 1400995)) (node (lf 1477229061658427460) (lf 90166933577764) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 8121032745) (lf 846758099712180244) (lf 8121032745) (lf 8121032745)) (lf 3244363))) (node (node (node (lf 11208351879) (lf 1597475) (lf 11208351879) (lf 11208351879)) (node (lf 4094009381) (lf 1008923970718318644) (lf 4094009381) (lf 4094009381)) (node (lf 102158438020455122562727954) (lf 122608700555332) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 936838889426518052) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004465171) (lf 1008926176385433690) (lf 29139004465171) (lf 29139004465171)) (node (lf 11363464596172608782372) (lf 9298140911126400680014) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 67626072694859) (lf 14966161512) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105567) (lf 846774592386596914) (lf 2105567) (lf 2105567))) (node (node (lf 121508719730837) (lf 1134992876326256668) (lf 121508719730837) (lf 121508719730837)) (node (lf 103916332482716) (lf 12818677772) (lf 103916332482716) (lf 103916332482716)) (node (lf 9445746397716005126304) (lf 108857557303308) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326245) (lf 882808888037507132) (lf 3326245) (lf 3326245))) (node (node (lf 1368103) (lf 100067101294636) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 122606687289382) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429734148749317144620) (lf 909808495837659156) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359063))) (node (node (node (lf 13624270987) (lf 1008895937198424092) (lf 13624270987) (lf 13624270987)) (node (lf 12617883812) (lf 116560715481146) (lf 12617883812) (lf 12617883812)) (node (lf 1744981) (lf 1004423676470984774) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259286072) (lf 828753596807315494) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1237015) (lf 8264916043329066860560) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 9150566962934502342742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605909) (lf 828752495148040204) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067553) (lf 945853785262669874) (lf 8658067553) (lf 8658067553))) (node (node (lf 86441664369572614215221262) (lf 8265096193911231774748) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 909832138022010900) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 6789140490831622602772) (lf 1990891) (lf 1990891)) (node (lf 3375413) (lf 103361073053756) (lf 3375413) (lf 3375413))) (node (node (lf 8486322024707362447522) (lf 8855401020266358947884) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 43435743043599) (lf 846774592856358962) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 7453232293481722200100) (lf 16040714415) (lf 16040714415)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 136351119769646) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 105015709204536) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023667) (lf 6936804524210208047140) (lf 2023667) (lf 2023667))) (node (node (lf 13892722831) (lf 12215148598) (lf 13892722831) (lf 13892722831)) (node (lf 7583670313) (lf 123159530176596) (lf 7583670313) (lf 7583670313)) (node (lf 14832803989) (lf 122609505861712) (lf 14832803989) (lf 14832803989)) (node (lf 16846250171) (lf 91266445148198) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 8265096187314162008080) (lf 1269787) (lf 1269787)) (node (lf 103916399648939) (lf 105013292728332) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890928797) (lf 828760191729549324) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326211) (lf 7453376419664914595896) (lf 3326211) (lf 3326211))) (node (node (lf 1319069) (lf 100066832859176) (lf 1319069) (lf 1319069)) (node (lf 1035945575395639430) (lf 882795693293994020) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 7231952420594004721684) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 990900775847395398) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (node (lf 8633859947400709554314) (lf 14362001460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353681) (lf 122608163815484) (lf 132506252353681) (lf 132506252353681)) (node (lf 1135043461781422292) (lf 7305793448880598712356) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 5570453523) (lf 16644595832) (lf 5570453523) (lf 5570453523)) (node (lf 1089971177395601554) (lf 136355548954736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798001593970114710) (lf 6980100184) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606779068) (lf 93465468403754) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1286173) (lf 9297915703657241051164) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 111063492804620) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827031) (lf 936852081955274764) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 945857083797553208) (lf 3391773) (lf 3391773))) (node (node (lf 88253503491431971867082756) (lf 9298113868637915480104) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 58829979639883) (lf 860280998456541222) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 7305793440084505690132) (lf 7315742795) (lf 7315742795)) (lf 3359055))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 13356032135) (lf 13356032135)) (node (lf 7315365933) (lf 1135030259721961524) (lf 7315365933) (lf 7315365933)) (node (lf 118211795902611) (lf 122608700686404) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130743) (lf 990882084149723172) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981059645553156114) (lf 85771570872336) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 31339772796967) (lf 8265105231896812109908) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 828743699054886924) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056415) (lf 7674728338052042227762) (lf 2056415) (lf 2056415))) (node (node (lf 990895282853224602) (lf 8264979100320919928860) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 138551150084252) (lf 1004392886789505044) (lf 138551150084252) (lf 138551150084252)) (node (lf 942187) (lf 114355115524108) (lf 942187) (lf 942187)) (node (lf 3162411) (lf 8117459208518689669180) (lf 3162411) (lf 3162411))) (node (node (lf 56628540137479) (lf 117659287601196) (lf 56628540137479) (lf 56628540137479)) (node (lf 14832771275) (lf 882810541734133802) (lf 14832771275) (lf 14832771275)) (node (lf 1957999) (lf 8117513229723985657876) (lf 1957999) (lf 1957999)) (lf 3539287))) (node (node (node (lf 909820593553129611) (lf 1134999476013858856) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 91277957943849737030778894) (lf 131953878499386) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132995625029) (lf 936859785985917002) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130745) (lf 8117414160427787976742) (lf 16712130745) (lf 16712130745))) (node (node (lf 1237139) (lf 8855220860888101011472) (lf 1237139) (lf 1237139)) (node (lf 66524279136309) (lf 9298167937122211463254) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555767837) (lf 909817289648668684) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050873) (lf 97863783350322) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564833) (lf 9150548916650155622428) (lf 1564833) (lf 1564833)) (node (lf 1613893) (lf 1004417076045676564) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 7674584206371291693076) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 103361341620284) (lf 3522869) (lf 3522869))) (node (node (lf 1384489) (lf 9298140892434703007788) (lf 1384489) (lf 1384489)) (node (lf 131405666967755) (lf 891817741525762098) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211053) (lf 747687705076613156) (lf 7584211053) (lf 7584211053)) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3260771) (lf 548869) (lf 548869)) (node (lf 7046766631) (lf 1080959575597154350) (lf 7046766631) (lf 7046766631)) (node (lf 113813078204559) (lf 1004418177570586674) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584161873) (lf 765702102512386084) (lf 7584161873) (lf 7584161873))) (node (node (lf 9887652997286160605194) (lf 927836092177694764) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1071961176664260774) (lf 8265096210403906191418) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 122609103208522) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615707) (lf 882796792335859750) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 113259361976336) (lf 14429642899) (lf 14429642899)) (node (lf 12416639145) (lf 9298167939321234718810) (lf 12416639145) (lf 12416639145)) (node (lf 123709890978005) (lf 90166933094412) (lf 123709890978005) (lf 123709890978005)) (node (lf 17248952545) (lf 7453331383668640809016) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826971) (lf 8855446047466539712540) (lf 1826971) (lf 1826971)) (node (lf 1026937276495052932) (lf 122605479329812) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693605) (lf 738671709997269012) (lf 7315693605) (lf 7315693605)) (node (lf 3522871) (lf 936856481612562500) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 8265123225404600696878) (lf 102816082665643) (lf 102816082665643)) (node (lf 7583965201) (lf 122607895380024) (lf 7583965201) (lf 7583965201)) (node (lf 16577880243) (lf 7748461263454904713252) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 13826023502) (lf 13892968591) (lf 13892968591)) (node (lf 32439284441139) (lf 123159664394326) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003847) (lf 122609506025552) (lf 65426781003847) (lf 65426781003847)) (node (lf 14020102025499227553884) (lf 8117396148228301717546) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 6107389979) (lf 8855419019271705673744) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393243) (lf 105014500835340) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832803997) (lf 97863783038988) (lf 14832803997) (lf 14832803997)) (node (lf 3260685) (lf 909828285704781880) (lf 3260685) (lf 3260685))) (node (node (lf 15100813457) (lf 119858042454056) (lf 15100813457) (lf 15100813457)) (node (lf 5973352519) (lf 909817291058266148) (lf 5973352519) (lf 5973352519)) (node (lf 7584161895) (lf 8117396136133673811988) (lf 7584161895) (lf 7584161895)) (node (lf 3211591) (lf 990906274210873424) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 4094009387) (lf 16912449588) (lf 4094009387) (lf 4094009387)) (node (lf 50033483997203) (lf 909834883244310596) (lf 50033483997203) (lf 50033483997203)) (node (lf 138555109966036) (lf 882795694166409252) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 12013723795) (lf 1080977171206242382) (lf 12013723795) (lf 12013723795)) (node (lf 33538661834789) (lf 8265096221399022469198) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120901719) (lf 120959097700444) (lf 8120901719) (lf 8120901719)) (node (lf 1007711) (lf 7674674294856513683506) (lf 1007711) (lf 1007711))) (node (node (lf 51131384569869) (lf 783712100559470620) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 12818513932) (lf 68723570810909) (lf 68723570810909)) (node (lf 106389051217826615441096736) (lf 103361341259788) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3490079) (lf 990893080071340088) (lf 3490079) (lf 3490079))) (node (node (lf 95119098552453) (lf 8855419032465845207080) (lf 95119098552453) (lf 95119098552453)) (node (lf 12175328519691862294538) (lf 860290894061338662) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250187) (lf 882786897804951572) (lf 16846250187) (lf 16846250187)) (lf 3539279))) (node (node (node (lf 1384593) (lf 1008913528579162128) (lf 1384593) (lf 1384593)) (node (lf 59927477723149) (lf 119858981978166) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410953375891) (lf 1004413780866187334) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 90167202086948) (lf 16577650871) (lf 16577650871))) (node (node (lf 14295408787) (lf 9297861653864642740240) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957927) (lf 8855446078252865290324) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 945837291111350284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958111) (lf 8117477217419641045042) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 123155772080156) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 860288693830090772) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 6980042764) (lf 1990885) (lf 1990885)) (node (lf 3408175) (lf 936852082492309564) (lf 3408175) (lf 3408175))) (node (node (lf 96218610196615) (lf 138550008840236) (lf 96218610196615) (lf 96218610196615)) (node (lf 13960298692) (lf 936853737262678058) (lf 13960298692) (lf 13960298692)) (node (lf 16175194343) (lf 990873288862040084) (lf 16175194343) (lf 16175194343)) (lf 3539291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 8855274920576303972398) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125297806) (lf 105015306682418) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175186128) (lf 6936777502612443775012) (lf 16175186128) (lf 16175186128))) (node (node (lf 1140973575) (lf 1008913530458210348) (lf 1140973575) (lf 1140973575)) (node (lf 3154485289) (lf 119860592590926) (lf 3154485289) (lf 3154485289)) (node (lf 14832804051) (lf 122609103339594) (lf 14832804051) (lf 14832804051)) (node (lf 16980599027) (lf 909818391173873702) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237141) (lf 123154966773776) (lf 1237141) (lf 1237141)) (node (lf 136351858475176) (lf 9150666047623862812768) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053766869) (lf 91266444738572) (lf 139103053766869) (lf 139103053766869)) (node (lf 3195139) (lf 7305793459875714990136) (lf 3195139) (lf 3195139))) (node (node (lf 1564815) (lf 9298239962830412316700) (lf 1564815) (lf 1564815)) (node (lf 5302181895) (lf 81370840555540) (lf 5302181895) (lf 5302181895)) (node (lf 1876133) (lf 7453286327881157722132) (lf 1876133) (lf 1876133)) (node (lf 3391803) (lf 945863681135755332) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 954863182198259764) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448465) (lf 1004411581171810364) (lf 14027448465) (lf 14027448465)) (node (lf 16980582643) (lf 828752498637864996) (lf 16980582643) (lf 16980582643))) (node (node (lf 10035389081661512728588) (lf 14631329882) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 92487031319405306755432466) (lf 123159932829786) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215052822) (lf 990907373118521426) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599005) (lf 7674728333653995716650) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698127515) (lf 9298167898639304491024) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 105015306240012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 936849882931986444) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 7748569360841078079544) (lf 3457297) (lf 3457297))) (node (node (lf 417827) (lf 138549740404776) (lf 417827) (lf 417827)) (node (lf 7047094341) (lf 122606553071652) (lf 7047094341) (lf 7047094341)) (node (lf 8121098345) (lf 7453331363877431509012) (lf 8121098345) (lf 8121098345)) (node (lf 3490121) (lf 7248609368) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1237127) (lf 3473791) (lf 1237127) (lf 1237127)) (node (lf 59926403964965) (lf 1008922871206674484) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020456222141603906) (lf 945863680263340100) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 909817291662245924) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 1080981565829988387) (lf 14161436819) (lf 14161436819)) (node (lf 33538930286613) (lf 8855401038958056620110) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120967257) (lf 122610311331932) (lf 8120967257) (lf 8120967257)) (node (lf 2105595) (lf 828760195219259442) (lf 2105595) (lf 2105595))) (node (node (lf 121506572230805) (lf 954848888547082268) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100906021037) (lf 12818645004) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564942032) (lf 107759119400972) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227941) (lf 7674728343549600366652) (lf 3227941) (lf 3227941))) (node (node (lf 8412490009117514285188) (lf 9150666016837537234984) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772377291) (lf 1004411579695415334) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930667) (lf 7748542319452104507412) (lf 68727060930667) (lf 68727060930667)) (lf 3293523))) (node (node (node (lf 5033271307) (lf 13087506460) (lf 5033271307) (lf 5033271307)) (node (lf 11611226276) (lf 138550679928886) (lf 11611226276) (lf 11611226276)) (node (lf 8929188018558074372242) (lf 108858027212870) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66527500640313) (lf 6936804525309719674918) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14295408773) (lf 94567664025616) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 9298239993616737894484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817045) (lf 81371108376588) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105473) (lf 936846586007912498) (lf 2105473) (lf 2105473))) (node (node (lf 778267) (lf 7896134290838605381660) (lf 778267) (lf 778267)) (node (lf 581699) (lf 1004410478975811604) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 7248609292) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 945859281747066940) (lf 3244337) (lf 3244337))) (node (node (lf 100617059360903) (lf 8855392013067104190508) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 105014769844266) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 6936723459416915230756) (lf 16040943791) (lf 16040943791)) (lf 3277149)))) (node (node (node (node (lf 1335429) (lf 3260781) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 119858445107246) (lf 12416524455) (lf 12416524455)) (node (lf 6510223439) (lf 882806688410271800) (lf 6510223439) (lf 6510223439)) (node (lf 1990771) (lf 801730899531415588) (lf 1990771) (lf 1990771))) (node (node (lf 9731956875) (lf 13087653934) (lf 9731956875) (lf 9731956875)) (node (lf 7583686697) (lf 138552290541646) (lf 7583686697) (lf 7583686697)) (node (lf 14295916693) (lf 945870277333106768) (lf 14295916693) (lf 14295916693)) (node (lf 16846315739) (lf 945847187119161382) (lf 16846315739) (lf 16846315739))) (node (node (lf 1515669) (lf 8265069165716397735952) (lf 1515669) (lf 1515669)) (node (lf 94905178124558541550665770) (lf 122606687084582) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103053766813) (lf 891806189405683724) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260675) (lf 882806687940509752) (lf 3260675) (lf 3260675))) (node (node (lf 2214830097) (lf 95668786282536) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575865442498) (lf 860278799299035172) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274535) (lf 801722104512135188) (lf 7047274535) (lf 7047274535)) (node (lf 3326269) (lf 107759388131396) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 129204361715851) (lf 1008908577555300404) (lf 129204361715851) (lf 129204361715851)) (node (lf 16175079633) (lf 990896933999181884) (lf 16175079633) (lf 16175079633)) (node (lf 16980582613) (lf 8117414159328276348964) (lf 16980582613) (lf 16980582613))) (node (node (lf 1204243) (lf 16107462768) (lf 1204243) (lf 1204243)) (node (lf 133603213598867) (lf 131956428636256) (lf 133603213598867) (lf 133603213598867)) (node (lf 999917328870719638) (lf 120952655151192) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249050813) (lf 891806191956049962) (lf 17249050813) (lf 17249050813))) (node (node (lf 14698111115) (lf 8264898035527627112476) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 107764957872140) (lf 33539064504365) (lf 33539064504365)) (node (lf 778319) (lf 101162049536012) (lf 778319) (lf 778319)) (node (lf 3293461) (lf 936849884811231288) (lf 3293461) (lf 3293461))) (node (node (lf 1466531) (lf 8265096200508301541416) (lf 1466531) (lf 1466531)) (node (lf 1477237858288402502) (lf 122606553202724) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 108807751488355205487820840) (lf 8117414150532183326740) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3260747))) (node (node (node (lf 13355835527) (lf 878287698908119056) (lf 13355835527) (lf 13355835527)) (node (lf 3020201997) (lf 1008926169741606964) (lf 3020201997) (lf 3020201997)) (node (lf 102158438020456222074355730) (lf 990899676537126980) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130803) (lf 936838889694953508) (lf 16712130803) (lf 16712130803))) (node (node (lf 46732801187861) (lf 1080987066810892384) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363464596172608782356) (lf 8855446074954330406990) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 104576584825608357357961242) (lf 738671705165299724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105535) (lf 8117414167024857743410) (lf 2105535) (lf 2105535))) (node (node (lf 846764701413228692) (lf 100066027552796) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 138551150198956) (lf 7248535564) (lf 138551150198956) (lf 138551150198956)) (node (lf 1153045214564843680) (lf 108858631045132) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162407) (lf 7453376421863937851452) (lf 3162407) (lf 3162407))) (node (node (lf 30239724216359) (lf 102266124582956) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509461643) (lf 990896932522786854) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788193594314407980) (lf 8117504222524730900500) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3408215))) (node (node (node (lf 11476885643) (lf 774711505823563816) (lf 11476885643) (lf 11476885643)) (node (lf 1433647) (lf 117660227125306) (lf 1433647) (lf 1433647)) (node (lf 51133264076883) (lf 122608834904134) (lf 51133264076883) (lf 51133264076883)) (node (lf 13872496543862660726840) (lf 8117396146029278461990) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3691175955) (lf 8855211853688846254096) (lf 3691175955) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 9298140915524447191126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 846766893925957644) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034801) (lf 945853785531105330) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 9150539909450900865052) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 909808494965243924) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 6936714443421567451156) (lf 1990851) (lf 1990851)) (node (lf 3391797) (lf 103361341489212) (lf 3391797) (lf 3391797))) (node (node (lf 8486285992611741450374) (lf 9150548925446248644652) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100949364644900102929465358) (lf 882810542271004722) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 7674593222366639472676) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 138550143057966) (lf 32438747504683) (lf 32438747504683)) (node (lf 53331750412305) (lf 101161445818424) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056435) (lf 7231952429390097743908) (lf 2056435) (lf 2056435))) (node (node (lf 11745222795) (lf 13087719478) (lf 11745222795) (lf 11745222795)) (node (lf 7583670289) (lf 131955623329876) (lf 7583670289) (lf 7583670289)) (node (lf 14295802005) (lf 990906273606893648) (lf 14295802005) (lf 14295802005)) (node (lf 16846119099) (lf 990883184466690086) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946378259) (lf 8855391997673941401616) (lf 1946378259) (lf 1946378259)) (node (lf 103916399648923) (lf 81370235961356) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980386013) (lf 882803388063301644) (lf 16980386013) (lf 16980386013)) (node (lf 3350935) (lf 7674737348549831868472) (lf 3350935) (lf 3350935))) (node (node (lf 10805813393) (lf 102265856147496) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489704943750) (lf 1004410480049553444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 7453313349478921994260) (lf 16577781959) (lf 16577781959)) (node (lf 3227973) (lf 108858631192646) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 8633913990596238000266) (lf 14630469684) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080987069898670224) (lf 103361341546556) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 138555110080740) (lf 7674728330355460833316) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 10134659219) (lf 16912769148) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376418857106) (lf 138554572243056) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332287348821) (lf 14966128728) (lf 53332287348821) (lf 53332287348821)) (node (lf 1056891) (lf 93465736839210) (lf 1056891) (lf 1056891))) (node (node (lf 18143888187405) (lf 94568469331996) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860077) (lf 111057050353676) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 945859281344233484) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 945857084065988664) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414894044227608610) (lf 8265105207707556298792) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 50033081278475) (lf 860285396503117862) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742763) (lf 7674728321559367811092) (lf 7315742763) (lf 7315742763)) (lf 3408207))) (node (node (node (lf 1187975) (lf 13087408144) (lf 1187975) (lf 1187975)) (node (lf 7315234829) (lf 102266795671606) (lf 7315234829) (lf 7315234829)) (node (lf 133605361361107) (lf 107764958199876) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880279) (lf 90166933520420) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981059645083369476) (lf 8043483056850111528976) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772796951) (lf 8855401042256591503444) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733439131) (lf 846758097832804364) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056383) (lf 882803389405626418) (lf 2056383) (lf 2056383))) (node (node (lf 990895282651873428) (lf 9297996768450533867548) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516155) (lf 860278798225293332) (lf 516155) (lf 516155)) (node (lf 876611) (lf 990906273405468684) (lf 876611) (lf 876611)) (node (lf 3195179) (lf 891816087292264508) (lf 3195179) (lf 3195179))) (node (node (lf 88859811120685952419553314) (lf 119858310889516) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14832722117) (lf 882798991828877354) (lf 14832722117) (lf 14832722117)) (node (lf 7584211023) (lf 945837292856688660) (lf 7584211023) (lf 7584211023)) (lf 3359067))) (node (node (node (lf 15944059559947) (lf 819749701120606252) (lf 15944059559947) (lf 15944059559947)) (node (lf 96218744414351) (lf 136351925076026) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995624981) (lf 945866978798223434) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018041) (lf 846767996390572070) (lf 17249018041) (lf 17249018041))) (node (node (lf 1237127) (lf 9664102416) (lf 1237127) (lf 1237127)) (node (lf 66524279136297) (lf 9150666042126304673878) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 936838887815544844) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050865) (lf 990889781536456754) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826977) (lf 9298122869240100470812) (lf 1826977) (lf 1826977)) (node (lf 6778691653) (lf 945837291984273428) (lf 6778691653) (lf 6778691653)) (node (lf 7315726437) (lf 7748371182666264117268) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 7674737355146901635140) (lf 3359031) (lf 3359031))) (node (node (lf 2751782949) (lf 8855446056262632734764) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300559) (lf 1004411580500721714) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 747687705345048612) (lf 62129722695761) (lf 62129722695761)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p29994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12e629e84b885df0d9c17742f386ce0bca15dc1b705750afe0db82be848306d4120439f86ee0e7a1cdc37707350e5e1bb839687330ddc1cc447186f611c225ac53d096912de29e84b68aa714e42a944eb8a7613aa273c53b09cd139629d84e489d314ec27445518a7215422a7c5390a9d155629c8554a1530ddc85450a58616429283ac37b20e9418e0da9062a16b163c8195049836241227fcc53d1ff140760db901c80d70d9c03550b3907e20f4355428983e607e42ce8288a16315bc31f50af8206420a3edc7ff0fb51e0e4188782a15b17ac30650ab825a055a854c05d0b460e7a853c0a3013e00aa2b8c571004207da852c3670cba040417950a385360a74488446f86f611ba850c3690136185284fc1b1007a41dc2b181cea13b04dc04b8192a1371be426584fd211242660cc880102921d063cd8740a12f049c346844309ad425634a832c8a9b14c42a64387807e0e1a849cf931bc612247d650918bce17942bd508f86ce0404177508d8ce2422e3fc882f906220ba844c531033213f42a45087953e2aa42218ab088df18b423750858256055a841c53d1f9641dc33184ba88df033c23750818dfe40842d0857aa0ff0de42e5857a865f0d9419747638f321d8a83ec0c508e141ee2d0907697572ec45d58477175d41e636986bca0ef01440fc50758a7614f423545a18b4216743765073844e0cb2156c1af055941c614c8a1ca0df0dec062846ea0db1a5419750218dfe4082835c37b08dd41a608082f486630d94198506786ca1a541985065825a0572831c5cb00f608fa830c6f10d55346e0cf80b485170da414541d38362163c0e94d139a36344c1258d469a3709741238d1a9f87096c7e14221835a01b4110505f850e41762f985ef0af508960d6806d0449070612981c0a0b724b40418988a0b30f641fe83eca0af1b643678680a0ab1bcc3555053820612e2828c3650c3e188c199504f8066412a826c1ad00e20892825c585070107062c285bf06da06b40368033044a07041c047a38fe61e8a824c591008a0742823c58f0c7d41167f980de8e6f1fcc39b47398f321ce2821c56d0ade1a827e5c5a31f95410606b8148a07f132c2a4503d8a621bec214854aa0771dcc39850398d1e1bf4376503786ee14fc29e839ea06b01c41114773906e1dca819c1b100820742818c29711f140be067847285c70d8417142b58056041415a82f2a05b14f47e7802b0252064a3b2c8490ec91cf641f873c8d1f1a44347857aa057170c2fb41cf8362073a0fbc1b303ed3f2e0d98fcaa0531a4c28b86bca04f048c26c440f8a7e029c20747fd8ffe1ff2812c68d024e0c62811c3650d3a40862f286eca03f14e428e8552a03b18b406782bc82c318742bd86590c85057e0af817702c1404e2b090130bb1406e2c181c2a03301dc2b985710ada0904098802aa02f17ac3084025804a3d0a40ac71b0e9d1c5638a88150ba940562b485630735404e40888371005400e801874ea0230834714500f835200c413281c4a00b16f42ea50018b7e094c2ea4735833a046a38cc7a10e321cd406d47b1874a3c5a3aec79f0e3720a440a470d84f23a920e0d0050eb90096012858f1c52163478b803906da06a47a2857d0ad615a42b28563075e0e948008f311e423694029839b07de0fec79385bd0e361c34752820d0382070c1218263059608fc784831d1d911c362de8071049e0f147dd87b10b661c3440885d4804b16340128f16a01b08347dd471b8e363694800c58d1e2e3d0c2b585690ac6307461083af074a3cc47908053073600ec201802b022602fa38dc7530e361e8c3a5870d0f62163478b836d1e8615a42b190011e4e0e94790805307360fbc1e2806f1a6540062c68f171e8640042448f4107ba0ebc79850018b1e38a42c68f1700720db42be838080d7199c08682f2804b00948068f26804b00940198d32804b0db42be856300d6009400d858f1e8a3d0c71485bd074a4004790839b07de0f143d8870d0e9620447dd85b30ba940368068f21074a3d0a806c563004a006c1cd83fb20173cc4804c3af1e85401e3d89005906e1e72801c715102a3ffa800c2651a653ffe30085d49ffb1ec441b874a9ff7044c08781929ff3199c08684b89fef06640ba85490e8621243fa4ff581c23fce3a88ff1903a1cd27f7c7b1106e1c8a7f6c14301153fae21685e90c2118562f5828a8bb71a4c27345578a72155a2ebc5db0ab2175a307c60f0da618527f4c5bd0bb102fe06080bf0325103e2fa840e9fcf0da41444fe58a7e17d42094fbf836e3efa7eec00700023f723adc53f081d1c7e38f875a9fc720dc3d84fe1906e1d72407c10303251e2e38f878a8f9b1c643e647118e22203a3d3c7110f4d3f7e2c88fd29fbb16f41e24fdb8f6a20a43e54fd98bb23f5e3d8883710211d6641c8758850b0da414247b98e361ee23abc8370ead3f561ba83869fa706c40e94fd18ff61cbe411872e9f9f041c085802a820b0424082802a81ff03fc07e802a9f9b1a4c09784e69f9701740fc46478f1a212441d46418c8e159c3204fc99f9229b417d89ac9f930bf4180899c9f8f096412b82451a353f16730825f1a053f0e12f82491d593f0630386051e953efe061862305793ef61d98f549f7706a40e04fb99172217c7dbc299112d3ed630286071ef93ece02a80590325377623c84831bb9) (ReplayFast.packedGroup 6 0x45be1e8813709d1417e030806501fe417c0155169879245a2889d1130f811f1e39087c6a2db03ec32a9034a2d704cc0c951698d9e1b4c8b3c4e922cb060c3ad50d38a1a434a8b1c73f0f2545862848552a2bf14642a950bb89fe42ea8aec2291fcd456e0c184e8a2b311647fc51578b4601741ce5155844e42be05390aea2a7021408fc72b0f49035606a811ea2a31054307512b86ca44aa8a7c03b207e00aa8a6d07b0a91437634990dca297040408d5149893e3f528a3c5650aea190a89fc22d227d45163ec87f8a2871f843fb51418db63afa89fc2b10055446e090911aa27b04a4095802aa2370d0488d513b80be00aa89cc7e10f7d44de0969066a26b1b4436c86bca2671cac40d51318dfe1832897c65f0dd944b62f183f6a2571a6419786278c4e1bb2894c04103a5449e85c83eaa23f04b488f47b98f721d12892c03301111a7634e8330a1ef0d0487b512389fe448637a854aa23f089c75f911d8db60cc288dc689063544662c68fd4901f14f440750738e0e41ca88bc7ad0ff5445607580e50055444e3ec84aea2230184015510f825e435a886c45920a503c60788158a2171c0428f90c4a21310ec3075107850a0a2c2f7823ea20b1d543d25017886e405a872c6ff21c9440e11585cca203041417a50ff812a0fe287ec69f09d5047e08f8148a1f7130c1c590f98caa03ec25750f78d1213fc37a90f5a1661fda879c10105e543c621b860ea193177c86450ef8d3204c415b8332a1db026c75fc2271fcd21161c383d907cd1d063a088449a3334641328ebe89b3049c26c50eb848209ba68dc09b1a3543a60d180b4a1cf01440fb50e5886e147c2a750e38a3e1552839c1a120e5438609784e8a1bf1a1c26c50dd879213a286dc265201e436640a85d8a1af06740768158a197432c1fb50d5879a01f2869c3c902721a7c27450d1813a02d2867c09b1fcd433601e81d0a1970eec1f550bd813642f2864c09307ed431e2ef838b07f143160d384390aa9430e1c583b6a18340fc03450bf82461a1c22184d6a17b17ac7f350af8bea3f9a84ec1a50aa5425e04d8068a10710e42ab50818d0e135a83dc81d0fed41ce2908554a0d31e8c3a247638ec61d1a82fc0e70235416640287f4a0971c743fa503f809a013c0c9503582ea2022818c5e908211f9634387e4a04f00f40e550218bd60a1a80dc79510013fde067862d057d3fb6008801d01e5214e0d9908090a30de482c42b586ce0ad2427c5311fed0a260d98288909b06cc857484b86ce41a2424c36920bd211e0d9907a907f06cc841483d8df240fa41cc02f1fd920de29d909c906314cc84b48298d224082413c36920e5208e15090308fff0db482547f38b8240d23f2c533204d1e6e0d4901a837b06a40de4223835a088a2a5c5310a95078e0d581e283bf06ac0ef41e1835607821e2c37107890b961b082e485c30d84170431786be0c5a13ec36304f9070e0d481c2837f06a40df41c583520712157c1af055d0e061b6838088a70dcc229439386de0e4a227c373089d115e1b9845688a30dcc22844d98a6613621fbc53707ed1c863cd87208f2b1e6c3ca47878f361e1a3bec79b0ef905d63ff81748fa71ffc3e9473f8ffe1cfa3e2c7ff0f891ebe3ff87e48f331ffc3d7400f8f32003a3cbc7990f2d1d563cc87548e571e6439547f18fe61fc2394c7f30e511f3e3f987ce8097208c0254821904620823e1c8230f851eb641187ac8c3720c430d458b9062162a3e8c8310fa11de641887788fb320c43ec47ab90621eaa40ec83f10791f8641f87e08f1f20fc3c74777907e1dda402c84910091c76424871c8fbf21243ef47d590921f523dec8490f791e36424878c8eff21243bf47ef903a1fba3c4c81d0f111fb641487ec8f6b20a43da476f90521dba392c8290e491db641c876c8e9320dc3a4470b906e1c2a3e4c8370f911b3642786cc901b214c366480b90961b32404c8510d99201e42686cc900b211c366461b904e186a2c5c80d0b1515864038560900720142b04749900615823a3c80b0ac11d16404856082eb1d1c0ba47438e8a05d2390c74902e91c763a1817480971c84025400f8e3a003a38bc717001d1c4e389800e8e1f1c3c007470b8e16003a85dc1990a62152c3fb883f107a1a2435550b987b242de1fd83ec862b0d7c18a431986be0c6218dc35f0635135e29984d6895b14d425644af8a6a12ba1fcc53707f10f0e1b883c2878f0dc41e343c186e20f0222ac37308a9152629885488a8b14c42a245478a62151a6eec4871bb9427e10a909ea12b0d9484a438786ea0e1a2edc53b0bb541e636d9078a0ef06cc83b50538a7a414a83fc1b520fd41b61b2906ca0fb0dec83e503d833640f2826c5c1209940be316902ea01f161c807501f8342407a80ac053202940961af90248c2b0da430a4fcd8a2e3f32143c369050d0a361b4828c83a306c40e841cb8362072a0e6c1b10399104e29f8412847306d411c423d836a08f211dc1b50475138e29d84e287b30de41ec440d8a7e1032205c53f0815104629f841085e30d9c17842f586ce0bd217bc36705ed11ae1bd846a86670d94199432d86ca0cb2195c365065507e60d981f883eb06cc0fa41fb836607ea11fc1b5047d0ae60db82b8857b06dc15e447386f611ca236c37b08d907ce0d981f2873b0ddc1ce44bd8a7a12f225dc53d0975)) (q (ReplayFast.packedGroup 6 0x2f5c3a7871b167a2d52826cba117ae160c62f8fff0b7e16f48264bd7a476334491c8ba10b0e2f5c3c491f903fa06fc3a7871b0bb21a8c1b3836900a207ec2b7856324521b5c37286810c7d2f5e3c4922918462e841618bd6a4771e245d08243048a08e45f652398b7e16f45f6921f19152cf691b85bf0b7a2cf2919c29114352e863c4923317412cf6595921f167948de2bf87890c021754121824b04be08e45954bf38c0216da5d0cbb30f122f6c5d083ab17592fbe3918fe307892d9e3c48243047209145f74b63a44e2d8c5b382cb17e52d8e1688b62a0d718848354b638586489c5b1523580da01bc826cbdd243e31123b1c5c10ec641325ebd227181d08e61b2836706d208ec5eb8238a46708548fc5231a462160c2c08b9aa46331642c48bb2a45f1c442db522d8532284a915c5750c7d48a610b91f8a44348842df921f17c5489e1b2836706d20aec15c856f244b00740fd522380da0212910cbdb074a3192801c5bd0072400c0e2521f86ca0da490ec5cb00f6090290dc5c1078948561099032a40b12342a9479b81720b2c3cd52038dbe0614249849909cd2f6e1b3836917b3168c02e81fa97af15b400d81fa97a71d2c3a9874f1fc61ca438d83c5010a10842ea4bbf80de2efa5e4c05307392f1e037808897871e8c1c04bbf8ea61ca40444b97808a2d7e2c88fd4964f01147ea495f887602d23c4d20524062e5c3c4802d12be07245938033005e2f248a48b5e92bf1e240169203172e3f4c2c88bc900662c9a3c4c78912be2f6c37486d717b218343008a4292bf2d7c9018b97240a257c10c8bc2977b15fc7ff495f86ca0d9c16291fb177d256689980888f131e244ac495580da02223c4cbdb0f12480c5cb80410b1e3f4c1218475093e2f242c287ff0f3a1e943cf8fe10f161c6c4aa8269164e2ef403685bf242925669018b970b1e2f641c38bd28f132f6c90e872b10361c9c3c487231fc225565938bc724062e5c020858f1fa6090c1b38365231a2efc4aa8bd706262ef424e89590a560d9c1b2918d177e48140fe86410cd60c345e182c1060925669018b970082163c7e9836506d203cc011824112b215d4351864486270c4c2df822492b3090c90d85d692ab1b7c1b286d702fa06141b384ed028e1a940ae86bd12b2257c1538954a43b480c5cb80410b1e3f4c1348bbd04862f6c2df872b1036486c2ea858522922f2290dc60117b1483e392874ea40747f45df9203241d485e0219216a41f2f649078bd397920ec45e9520fa42211d49078bd8a4331d34388874f0e36160c12c86012435483e90c920503fa045c5af920f006a1e6e06f8ff30f35486e2ea855b0b6d481e01a9206a43348140dc821a88a7131c30c80bd08a5485e2c69148a40f41140e15205a4022e5c9028367240e28b290ac3650bb20224909c6a3027a0d62904c0431fa9481e9008b9724122f4c08b8b5f2426481c2c18bd8a42711d42438bc9242316341c35207a412045c5af920f24022e5c01a920701be3fc43a881c324022e5c1068bd8a41f0d941b380b701720ae45df5209a412483636b86e50d01482e310907ca413481c1b38a45061e2f0c17f8998a40f48149008b96a40b47f45df920385860b2c5e1811716bd480601e91ff8b1e07428fec36506ce47ee31182baa3f30d9c1b491e780a207ca818c43123cd10d621a9030a3ef0d7c3448804a3eb05ec0c18156a3e706d40d98286a3e31c0c30646278c56189a8f7c651054e0bf4170515d8056429c8ae41bd806a06f28f6cfe7051608ac0f4857aa3d7069408185530da212ea8f4c64f098e19c221ec1a7087a479e3838556a25b025489645618f9a15828f2c6d10dc218328f1c4f10d0e1bd40cc9123068e43d28f0c19b012646542a651df833e05728eec1390d3e139a8c3c6f5230d476e04b80990055476638291cca3af04ac094913b80c644ea871c1a50e02438a8eac1210d120c628e9c34f20cd474633282f6a39f1bd4278854aa39b06842a951cb8e0a457a8e4c19b084a15328e3c7830f2147163c7880a937b13fc4de51c3a0f61ab28e0c25f04b2341a8dfc25f04b233d28decd3904ae38ba8ddce6704ae35ba8dcc25d04aa399a8dbc5af139127f60a2814719d1251632791b3106a1ff43ed854d02ca12b24a0c94113fa13cc4a2494189e213fc4a04b01899e130c57a84f116013f167e2825904ae35a28dac10d097946ce3278674819b04a40ab40c9819a03240c951b186ca04b40c951af825a0cc2078c52701e203a401551ad8bea029c20850d5814243528bac0fb22e944de1a8913689b31a3426c492d923624b420d8ad89237109420b891aa35714ac35e51a9825a41b28d3c6230c85469609184f72081468e1ec83ea82eb03ec32a81750f0a0b8a8d0c0e701de00aa8cfc4590971465e8cb81330571118623084a0a2f317d48bc519d850a062417b5197a03a465c15d519b8b9208fa8ccc6871565465e31584e6a32b0fdc8c9c7c30ff546461a6906481d304a40748158a31f0a9c812518581f646128c6c0c30571462e08684baa313040c25d5187a1ea15228c2c53506be195415382e323071e1c4064a23812602445115181a0f6152a8bfd0a7051545ce8b984590db2139a8bec37b06f213928bdc0ed02bd45e6053828aa2ef149c0c090d6a2eb1954171517388b2139425c83d11f9d45c62079063215d) (ReplayFast.packedGroup 6 0x16545e690a918851c5e1b88c27017a1c5a5eac53d0a7e2f548548c70971714f429d924e96f30ec465c4b5581e232e41d58af718e92c9e0788b55164e0fac5aec58d24112c9e83a8b8b16f22e049288b9507d609942c68b2716b949465ca857f0b7a08e47f188111ffd2d569288b8b16f22d545ca4c2789a62f9a5aac06f08ea03c429e853b0afe16f46138b81092618845b7847300660e0400a879d0f4a1e7c7f1872b0e360f1c5aa824304ca074c5ae4c278b7a0dc423a80f104723f8c3ce8811209e2dbc2c69253048609946138b5ca4a716f45de5251893e0faa8c1c623206b030c15f4b5580de2d52801c219219931962c48c6499ab163c65f4ccb8c46400a65fc03d1fa532c6417880692f3134c4b8838b12f11c5e3e687169947422c33c4c5da00e1ffa3d0c5bd0f961f343da87a1078e00043ff4c3d80a640da078c0f118ba30f465f4c8f8b7a134c1e040f181e232c463bc49320e903c665f80f1094a2bdc63b4c3d95ee0e8c63b4495892a4932613c0451fa530461998358976f0c343404ba184e244a25c8c6d50dc61a025a9c53b0a7e1c6603d85cb07b112a635d852c894f188c15f43f5805e02ec1b984810e32413a1f9c4a9094e0fd41f9903495ef14f429f91cc94a714f429d902e92ff14f429d853f072e0e642b6801b07b1084e01c8ba081e303c46518c5d16a6084c23a8cd524a60f746478b1b06da413c3d2872b006614e429f925124b503c610985390a7a332c57b8b9101e225fc4bd814316a525fe109818721ad03c6109818721ae084c0788af71722332c4bf8c27031a1b8c52982cf05a20b1461e8bb7182218ec31990cd007a074c10a834f05ea0aea57bcccb0a7a14ec076925912fe18dc65f8af709e6133c57a4af7899e25f2529c53d0a76294c279895092ff460c29e853b12fd2b3e2798af684271b9c36a85390a7a14ec92e82131996497c5789261249a32c4269847d191e31741ed8acea4c32e44244921118b9497e29e8ccb09de14ec27e897902fe061c0ac924d01d632c423e911918b9084e6518c5d24ba084c5c8924d196211e465f52538dce1b545674ca38dce1b541f08acf9946182c5679252a4bb14f454c525b84be41124bfcaf709e625fa8c1c53d0a7613c427f897881e32c6c07850ed8876184a58dc6e70daa1832109c48120ea32c2078c53d04262aa429e8b1b2306496c92c86fb0dce06440bf81870a7e2a3448589a5115622b420e829716a6045c02f8a15197e2e447f390ed045213242678a7715322aac07889630c6e050485d8aaca4b70a844d25183a4b21bec37381910a7a14bc29d853f061a0c1c033925b053228545468aa5155628f4532828b1d7e177c32881d5230629da92dc53d1215460e8f7868d2305496629c853d154d471634691c5231d084e29e821313ea2d4c12f8cd48427496414e82930dce064429e89a5142a0a2c1098cd504b22eda92cc53d13b9495e0b2854ca4ab0a7c4ee52538a7214f429f8acd08322be2567c4230a7a14fc20b8acea4a302ac21f524f818a11ca926c53d0a76493283ac62120e94936062846ca05f0dec817524b967642a459451cd80a60e62356c6f50d59148e3808523239949262de875d8b0a1d72839c43720e5491e0d981b1043520f629884fb107a49168458674a487124c1c352418e061a0291fc30705e948f602481e0a4771e3c18c44558aba11525e9c06f0b7a2f4a3a1cff10e4d012e0258742a46f02b441c52299032489e39b80daa4431b8430551b58d26138a826c35304e941160378084a0070c7415f4fd980de16f41e24ca58b7e094c112475985ce07e2387c7590e1d324617382bc98fb41148074c798cce46d2632c0390389306603785bd1fb20f12609c22d026a0caa597c0bd058e0abc59781c4980b07fc7dd4bdd86ca05545fe4b6788ea037a58ecb1d166d2cbe3b9874a96570d941aa4b2397ba09e40df4b1d96462c7460291fd165e0b2c2c48039037e2cac5b34c05890e2d1a5f3c0bd17cd2ff635d835897cf186422a4be3817203625edcb2b03892f5e2df85d897870d9c516475d87021d742ea4ba196563eea5b3c1ff03852d8e13c82a2967b12041c04b2b97861d4a3c4c2651f7506fe3c49227037d08e603784d3078d06fe0df8bd70f122f6c5fe8239074a2fda11ccb2b037e2d8c11c8ba117ae160c59e83db1f76304c600874f0c0216f438a4b2b837e2e840188b2e847306fc3c48bdb0472489c5fe4815902a175211ccbd707521e240df9227180906fe59e81bf17422f5c2c1878917b62cac5b18fbb04721d3c38d92370b7e16f45f1921f18c92d8e5eb820d174108e65eb8b2b167a06fc5d085831f761d3c38d83a9246e16fc2de83ab04722f9c90f8c7c847308e41ed8c8296ab022427c8fe896572d543c48bdb18f22cf411c81bf17422f5c2c186e9031e1b5c0be860d041a3eec3a98729075232941ed83e10826324403780850156154c21f423997421e245b1824304722d9c1228b2a96cf095c5d04b63837e2e845eb85830f122d8c7dd81fd23f12d8e5d08bd70b061e245ed874f0e362d8c1d2922918320b0c63c9237200648825b1c74f0e3641320dfc1bf167b2e8412c8b66837f2d8c3c48bd71742160c8fc81fd167a06fa5b1cba100720b0c5d087890dae0d9c372836900a248a40fd8c1516c6158c2b7849f0d02190a59ecba10062))) (q (q (ReplayFast.packedGroup 6 0x31a429c853f163610fa025caf7055d001e57b804b185e2f3c5728ba3000e1c4a025c9ef15ee2f3c5728ba30daa1054373861300a2012c2b786eb03220b7c16582d1131e200c173821705760c7414442df8c0e14e429f8a4d082e296a003c04b0ade160c00382df05a600d413081410dbb07143a9873701b10b7e29e853b016e02ec239891e855f2f3c0258563027f0854866404b987a2f3c56f804b131e28c461e8bcf027e28bc92d82df119e310a09fc04b131e28c461e82af188604fc92d82df8daa1b8c2c6849f0d02469a157c04b131e28c4401820f0b0600e40e187530f4600e42c1804b131e294c48f838108f22f5209fc04b131e294c48f8a31100600d4107858303861d4c39b8bd5011f02ec23d80de809730f45e7805114661b9c0c8818d0a5e1b8c0d782a50dba200c17981f903f607f410a8ba31fce160c1618b5318ce0dc44f780b9006a070c3a587530ee61cdc3948b0b123e186415682af05be1c4c12b806f0e1602240428121027e023c02546dd987a2f3c36e8a2915bf2b945d14a29945202e45e78583059600d410681c30e961d4c3b9873715be186448f8b0b96ce41d2577c9c9082e26c2517c2cb05a2263c517880295cb0854900498f8a7a14fc4c74adf85b60b9c5ff80b9055928ce29e853f163242a458b4a3195ee2f3c517c21700a21d62515c63706b928a608b925a93eb00d406f49ef800a1c4a4c7cbff21522f02491c0d30235247e29e853f17a242a463548038a7a14fc60d90a917891c4e29e853f24951b7610b90768ba703c41c8c3ab074a31520efc1df000a2c841c8821921690e460c686e31666498c17a8b2916de2d1429e853b093a2df47df8b3516620b0416e8a331462110c51741df800a03c436e86d5030e496c1c886a30d7a42d4894826903fa090c8e98b2d16b2460c2df857f0c022cc42e988110eae086459981df042a2ca20efc59704f20b740ef4391a4b600141c8871301e21b9c0c886d50a7214ec5a68b590d4a2cd42c7912904d248547f38b2d0c1a2ca413c8601145213c4515471381e21b9c0c8818d0daa1b8c93182f5169a2d645998b290d4a2cd48948fbf04d22cc47f38b2d0c1a0b7413c86011415125615e83328723496c00280f10dce1b54306849507222d3224ac53b092a2c2a1c8c4950a722c441c884ef01da2bba24ac60116b10e461c8898e889311244c7444b89e6238a002c005170e001492c80f0800b112c003800501e21b9c36a85390e26200c5d88725173e12545d78bab093e0f6c3058ba90bfe150c573480387be2e7c392c3b1175d1c4e22580050e4a2d4c389472591962d4c3928be116a603c41d2897f17c91c9646580f10e4a200c30b8b8b076232b430c8c0d230632e423e831103811c9646580f10e4a200e4bf88028e4b1c942cb8595119f0ec45ea47258afe1c945bc480398aa0eac621472580660db42df8253035a200c3a490130e4a1e744aa8501209d232e2c8804122911c4e5be8ba0889703c4002897f18f60eac662444996160e462798b10800f03c4016874f0e36095c2c1800516a6001c5b083911729001e5a981b904de1b9c36a860d01e200b43a7871b0ea61e8c39482570062160c003844b199e2fc491180ad194e0f6c2248cc509060e02225c5390a7618047ff85d713fe27ec2df84f117d511266318be1072316fc7ff40078dce1b5430680f116de12741ef83dd16e6001c628400581e22c9c57280050062095c01687530e520e4464a806f010a02b465383e118c60ec4662439181e2160c0188257005a248c2de806f093a4982016c0310b06095c8064005964e2b940028390800f06440bf8c4d016a181c389400581e21b9c36a860d006600b45b7844b000a314457b83e118d60ea464c4005832205fc002849b119e0f8405a88cb193900162bf8033000e0004002853d18922f342de860104be3ffc4088fe30e920f1c2248445093a2b7a467c49b119e2bdc1d58ba2919f00b45af48cb8bfe1c4e056853d0a76247a225cbbb18c6126c5af444794fa0a6450643918dce1b543068390823f0e0408f808887232c9c572839116de03c436a86e319662eec24e90b5088e181c65383e118c608646628c290d0211e43378aa0888f14f429d908687232b9459380f10dce1b54306849d16de320422386010721111e2de857f0a7214fc12f8fff10321ca482280ab015a10fc64c43918a7a14ec1c8825f16fa09d44f789f5088627ea1c8c5bd00de0dc42bf85390a7a14ec12f8fff24be204440c871b1fc61ca47ec83c7208a0224056813d0a5a1a8c223838111962b7c224844b0722404c3898593179a011c81b83e118d1111e2bf853d0886111c22288cf0e26404c02385930b2e165481b8bcf24c7085485a4c8196de14f429d8c810c02421a92fc5bd00de14e429d87a50f3e1cac92f52618a7214ec3a9874f0e52497e38d80890bb204f4351852c924712745b78c810ea61e8c01d892322323122491c373209e11e4643491f923e249c2218922a4bb160c7dd4b7d82aa14e429d849d09512dce1d283af15ee31a25b7c49124992b965938b7315ca2dbc1d280f095cb0f8407883a916f91136385844d0e9125de4bb8ae4a4b703c492c8b8692ef2ba42798976a4b30eac5b9caf716e5494e57b8c6aa4a3130c57a524f95ee319a3e3c7c707ed0e4622583910e152f3629e853f0b2e) (ReplayFast.packedGroup 6 0xfe40b3854c932b395c4ca89b104b2264a64cc6e123112bbe29390d6932b49ac8e98994936342fc72b85f50136264c7e3825704aa32648839299136227060d38439016926c64d886e915de358c66780b31ab20e2c40789c0a53309547e38c9904ae17d44d0910701361ba420c8d63199e02cc6ac838b101e2692911c0312446483e9078fbaa52f3c0c1658deaa52b3ff41e35293806a3eea688c2591f8e095c64c8d10a5230e2425d528f874a3562874c1212137035c84d425584aa096412b8d46a17f428c85f89e2a06f1bd46314fff8736028c1424fcda4ea01747e64e57a1d2019c7ff8e5721d2163c124903724654a3648082fd11fd4a2e14f8908a5070a7c48950e99ffe49ac85190272506026c8745289842208146fe5287a37e38ba919d233053e0a4c47c52819f823cdc3008f34a4fb01640fc4cf3935a0a7455e424999e6092272bd27d00ce395a5eace5117aa397a72bcfff1cae333c8d392809caf395c7ff52859fee0bda72bc5631cad431e9428e469caf469c91f92330bea319c72b83a91fd2431a942c25f19f149f67ff91a724fa4a0e6679281a18e49fe63383ab1f89431e67d825f1c99428e86390a3053e23a293ed27d1ffe49ac2fa91a724d6026c91f80b51cae069c939527da34e48fc8638ffea4f7123c25c52798df245aa935d26b05260a744cb527782720cca935d26b135549d602e81f6a4e72a4c20b8ab69c0f39841258e069c17397c3008e608493382c1248d0899e7097c1258cf29caf395c12f8cfea4e349142a6526f8ca220f2883c183220e0a123bec77d101949b618f82bea46748cc488526b851e286a863d0c7214623b2933c6011f1149969339264a4d33e8c3008fa4a4cf181c3028deaa4cb376c3008dd8a4c71bc433a4fff9ffe278a930ce5f040e37e26b8cd85040e35c292fc6d321054966028804f05ed495690589e4a4971f1441a5243a4aa23ca91fd2430c0a48fa921ce670c0e395a7ffc58f1ffd447e200805d07353ffe7ff86050c02447a7ffcfff1ccd48fe3008e54a433019c8c5521593b20e2c4ee5117a22e1532841c1a7210520ce3d68832a20f0c8c03b9106a4170bf44ea51ed833245aa8f0c38b095d475618689e4a3a7264c14b89d0839700f403381caa3771a3482c51a78432409a8c5c9d1053223ba8b5c4cf1947328c2a6515d8da61b84340514983ca30ba891c7292089447e72a858d1c8a333c72583a31cbd022e3288678810f022c0008086a1bb04e427550c7853626aa85fc8ef0542264a85dd08b0a9942a604d8284a09f1fec4108608a06f0a0410d500d940a0d1450f4fff8c0e395c6678e4d0b1a0e947234ff593a6275c19d89e68b63278c4c985b113c93fce06382bc9fd3014c1cd4fcd8bea2dca7d9c40116e538ee23a864084b738ec12e825b1a1138ee67b825f1c75333e2009014993315942b18c98997301040e54cb381c2329e006808899330a040fb801b04791c5e09480d0835f06bc38b4b2f8c322cba63ec03118f91d8e1b88762992b47cc8ae4c81a0ba47b20bac53502e92516262894490a3170c42842b58aee0ad259ec037167920f6378883c98eb083490c479b806a1e6a635c41f23c1319e8e091ba98c70cec85d4847a3f2211a593c199164d2b7e2c48ade8f1300c43c4491f806a247a626c03307010c4e2c28fe884a309441894c49869a447a61ec419218d2f3627b90be83d7094c5e64109821207aa617c101247d30a62c6924298470d048ea4bff8332448a5f8c51321b91fce1b6904e835b06b43f94555885615525f5c0d303bd2f9624b920a886b027421a4be18a763f325edc177030602d25eac3b3075239225e8c35d025a0cca5e7c58909122b7a5e6c06d0b7e088a5e2c04102aa03ca5e0c0bf01e52eee333918a907b132c41e4ba98a222ea2171c65105c52ec62a58baba3260fe25d4c45917152e5637e8680971704bc2734b87834215425bec05b07312b5e0c0817902b1246648c8b7d0836109c56b4b7d9232245c20c892a96f3170c1ec4919884a108c20b891896e7166c1cd4b6f80ae064a0f5c1eb05e92d9e20d8a9096c32d846ca82c71b012d8616982c91c2d2d4e2cb81e0969b06fc101820118452cd62d08fb303f12cb631382be965314fc04e8192964f13cc2a44713898a1c4a3f6c7ed0f952c86298853515f50b5e15382d6963717b42bd45558a120f248b4855502ee05ec2748b198db61d6a58bc09308422c2e2ef83f895bf00e45ed4a5b834620dc52d913a95931be40cc84f30a921fe4417867a94b714ec8b5497983320522401c19b083e473a0a5c19902951c4e37c91b28c1714a40ac4007800e05fc0c38a5b18ee200c5a58cad000a034c389860b02b2001465c81430a7a14ec29f8ac907b625e46434ac987523272305c6e70daa14fc24c83df07c2321c662860b193a0fc42ff8ac894b70e440034a4d817602e46034a338a7a14ec518c62108e528be311863e945300d47fa81c293df2d4c1278b2c931f482492d497b8faa20aa48fc2d10385233e10a806888ab134c22a8238907313e44bd48038756001a389c007074a11d483a86eb0e2631423b9c3a5000d1c4e23d8c548dd7163423a838685bf121423f8cac855f030c079404b9fe627d2003caf700962e8c0038c69055e02ac3898257005a1d4c3948005005e20e48228c7507ba319a157caf7000e)) (q (ReplayFast.packedGroup 6 0x2ea635d864085370e245d84245a2124a7a07cc0f9221203e42f58245053643c44a2c90f0522286214dc0f9048a43c44f0428f898e3a52122c0f90bd62514122829b051d091607c9109128a091407c85eb0da61b8494e8ba905222edc4894ba98da61b845db8a1c851f44241474b8b87162ec24a2c24501f217ac4f287692536220688488ee8ef70e241c587648ed31b4c3708bb685b3105c508424581f2442416c824501f217ac502829111fd1d968c489dc8c9704bc0ac42d993a6091612280f90bd607f494d92ad051d09169568244848f040c948424597521be407c85e90bd61b6c2ee86e1253a192c1488907012a133c20b8765122a18ec48485170ed21dec41a888105f20bf44808c2f21e60754152827d043a091c122821f05b2240c06b913711b9220644086750ca2240228bc7fd0f8a1514844912d09de23741dd85171219220618380248ecb0a4448380950df21ba436d86e70bba1b841a2888105f20bf44808101185e04240ea876509da13fc27888dd121a0674097916f0152064a3b2c5450fea1fdc3b2881d04fa092c35648818df21d8c27684ff09e2438446e890d12162e2c22089448ec71be4955464d83322372325c0f90bd64a745d4915101f21be433585e90ace158c36d85dd0dc2192c307863b0c9a0be492a89d911de30bc879819b099e447c635854d07761fd43de90ff0716277463c8ff7019e11c409c86858a2613a2325c6f90cd603e42f4857d0bba1b8432682f924aa276447789e7110230bc8798109012a066c26781d5054a2dcc635854d0ff21fd43b287bd04fa43fc1c6838b13ba31e42208ff706221d8c342864b0c35193607c85e90afa1be42ee86e113b223bc44080950336133c635854d0ff21fd441787650f7a19d438990ff0ca2192c32689dd0712275463c8307185e43cc7fb81d506221d8c13e4ba981f2442495786f901f217a42f585670ac61b6c2ee86e1253a45445d4860f0c76133c80682f905fa284447c8a09012631ac8e48c2f21e60eec3fa911f0f7a0fe41c58a151fa231e404180cf1292145c238500d8df2284447c8093201a0c1c7e882570b1e4a1a806c4cf0df247249228a0897531be436d85dd0dc24adc5d482fd142223e45048093099e472408487f516e61ef41fc838b177628525d4c6f911f24ad48068a1f099e47243fc92a9105e13ec278871314262ea450b52b78df20be418388f91412133c8e492458ca2491295ac6f9201a287c4a484cf239213fc95452af81f217ac4e84777854e194416a87770eea05ac957477785aa1dd43bb878d105a0c6435f8672a567035c24552b18ca2022c153916b10560594957c77f05c54ab688480f8a3db1be48f652aba5521512478c41711e14aa63fc87f7105e207433a86c520c1462e25d918b09693e66039823c9f0b3e8c7c283a51f31381e27581810979346668c8e06a227025474ac0fb1d293f1e355874102912ea65d48a149d2b0e2c32a91129a33091468c4a29817628a26fbcdf71caa07fc74a4df7841a081c6fb42499f8e0922870c4ff09f613c446e89091752243228bc51721c1413e8278674a54f19448fb52a58df21532951c023003a02a2950c279062d4a7e94d929d051f23bc14788f8a53b23a494dd29b05360a544e8529b93260a444cb5299821a0bda8a6d14d0d594a3e37c91c2a4ff03ec25651c389fe2ffc1a391c2a38b0d848e25099a132152a4e7c6f9139d1eb621187aca3ab05dc2735113a2260fe2110c4190dee16bc26386090442430a8e9c51913b5462e08384709b97370c6e583a51bc5413e40e882c9f431bec2a647ad8b5e1eb2760c51b0aa53af60b883f89d6b48cc8c589e29d6349ac8e989e28f5b133c3d64e5780720e02412c41915211eb637d904f0a9903e607c80670f590ee641983b88abf09e40d640f99cae1eb42af85f5246603e22afce570372209412c82570abd35be08682f49ac716341f548259cae03e43d6476f8e9e1dbc15140f981f2278a3e3c42311e903e607c92330bea095c12c81b90abf158c7f4927f1ab1070e01c81c281f3163407c86010ac6462c2fa8fe91a22276413b81fd037215f4412874b0ea61d5c3d1855f1ac600c410d8601231609dc0fe8d6f0f8e3a241d18e9c9adf0be430086031f061ffc18689e5099a0edc419867a9ac7343c3e38d568abf15f40fe8601104a1d2c2b1918b0bea3fa42af48259f761e2401c8d4e8abf1804412918b04ee3f840f5855e904b462c1408eb51d620e8c75e455f8c02353c6ab83a31acd03e62c680f884431e6441240f98ac6462c2fa8fe91a22276413b81fd037215f411080311f761d2c07c87570436157c7d08ea10f8f0e3c1c681e08abf16bc8ea42219ac6333c6b740f9a31617d468889d904ee07f42ee805103ca0a045b989d51ade00c47dd822101f21d2a110cec11d660e9475b40f99fc200c47dd87530e520d8429b81a9035a01b411089552446088c09081970126157c3e380f701f21c2a6b7cd6f251e354291ec9d9247a2772936c6f91fa148f61c58b16a42b06942ab4fd18336133c2a68fd1015d432e2cc923c9a23109c20c88f099331ff43e285450a9a13b40b390ca9363378c1658efa932b032c93647ad9cae26540ff8d111cae265485f89e3041a474c2fa89d9013627044f0841d0df6177402f8b73193248544ee84c321861ea43d687bd0ff6) (ReplayFast.packedGroup 6 0x26a42d791c103461ba42ee87ad044206644d2893123ae203a5d5c27d0bf23ac20ddc27d01f24424031805f039e40342fa8b730dc209f41228cf31356290c55b85b503762eac72f500d84fa3ac24e1c09b1d6119e64e584c3138509f6122827d00ce48cc370914923260a7c9418901053e23fc17e86510dee48cc2fa8907201a16bc48584c70cf1464e122827d00ce48cc3709149157a29ac48892330bea2a4c04985dd201a106c1478aa8a01b1b848c48fc38b363fa25f0c5a103f52eae8c48aff899e130c57f42d98df21dfc415867484fb09142f5827d05b24b245d5830701f217942f386e102020bcc17885eb17c2225c9604be18dc2040417982f120192eae91e85eb0bd217745d588f91412284450a841b01260a3a5d5c1a50bd21b4c2ee8291120e24044858095098e3a54429c4150aad1d9e46088a7115a21bc45186f10a6e193c92f42d9887a09f62f5824501f21b8416c806725923f0c617830704fa25142f588f90bd2284420f80930df217942f380f90bba464c50a84cf23920e2c5d5427d8bca179c37090f3111e0a940ea85e90dd21b6c37385dd0522241c42f809510a60acc47f8903066e087c13e87670f1e409418a890d02422f8446e451788ca12f214dc6510bd2241c04a85e70bca217c42e857b0df214c41b186db0bba1b84267841713d6242c081920b1212145c404868d121a4af423288dd097a066427e829a9f8709147e185eb128a133c37c85eb11f2281450491c905fa49127e1c24501f20a4448788ff1a27240432882fd0df217a448386db0bba133c20b89eb1216482c4848517106a19d216cc5e50bce17ac12280f90dc2019c96491bf248e0b64879900d112e15ec15991bd06ae3f0c689500d8bca179c12280f90522217c96042d98bd6091407c900d05b2281417e8a08a01b17a41228291121e245448388ff12020d1417e900ca37f0c1c17c824501f24b5c16cc5eb128a46fc2f485dd2416133c16c52d7860e0be42f482450522243c48a890711fe24041a2900d8db61774267841713d61d8c870890a85b323e45088a09201a0b6450c4ead84b23ab296ac689230a2a9a806d00d142946fe47c8a1f141246fc50952d389e2285a968c2bf05ed4b3e26792b8a59b414431f50dd86f60de445790dd11454b2e28684e2a57705e495d52c9943a0a4448952c7871212f28ddc53123762c9a3a0c68709f2048c3a0529da0b2153290cc4f30246213a8dfc19b24dd46f62e2823aa33b14248ee487ba37e46f23bdc8b9053a21ea3b4c1b5036606dc8ce42458ef61da412251938dc20424035810d16e6223c25e49d98f7a43fa440c4170716464c2a6477b93ca2204369877b111b06948af477ba43244243bd46798cf24a723bdd2190bce17a407c888124161b842f2888d0ef617744f089dd0df24b144e889d911de0e2c9619193a32643fa962c42511e1482e2f385e90dc219ec08192610976424400fc01f073527ae04a84171d29223626789eb0cf62232440c9e5110213344ed4881a416019c440520b8ef648642f485dd247a482c90c88810dc217743bd85e9247a4b1417890f301f222143119090a58b0c1c905523d8bce17a4370923ca4172764477841b13a227644ee911313a9220644092190ef610f494f488193ca276c26689e113a648642f385e501f21b8444082f924160bc487988852583188c2bd4881848a486407c86f90bd2276496089d50ca219d441a87fd11024b0e0cd841f0a994b0644185e70bca22142bd86e102020c1c31182f2848b48643bd8244a43348644f152bf8ade15d42fb474182921d0483052bd88ca2f8295dc1890169116e22d84b89f8f14047e352b98de24ae2356c549230e1fe43fb86c5105e207433886010d5948663bd85f924323ac28f7c2a70ff21fd43c1878d23de09e418a52b983324aa295bc1210672410295ac42f01694abe293815e85e306cc0db82f0a557422c33b52a9868e13fc9548548a4bf47dc3448341248720ec35551378a6a2f3434387e11015420e04a8c3c963717c458d477b8bd61dec4f14d1188363a52479d2610af51dee479877b0bde17cc07c8631226d1dee3bd86d3210634442f985f50dc2276c260923d248537266ef84791b9134463bd86d32106497c2f985f50bba1b844ec8d112292275491e92ab11dd4ab61a3893ea3a737943008de291e7497c033877b0da623cc0d289e50aa613348e948f3a4be17bc2f985f501f21b8489b89e5229223cc4e952ab81263a544ee523d9fd24622479c9d50ca21bdc2d789d92416022c41a87db0f8a48f494e929111e54a7607d91e0a47b48f41238b16a5371f1458b477b93c21dec033925e8ef717bc2f980f9226e1dec26484cf13b618c44f2477b8bea276437d86e111de47243fa87bd0ef62c5a89bc883226d042e25c84b502160e6a930c37b06ee12d2447c1b706f618b42bd488d911a223c2bd525f8bd6278c2f590bf24be49842f985f50dc2264c2d989e113b21dec94d839713ba130c7cf529b8dc24a4608192878c4212e2930c5eb217e3f442f785f301f244de442857aa02340447a1512d8d1a049c26b49f793d6280426189f693d7133c26389f28fab1f5426384c113e11f564f584cd13ed19e63ea882b0cf1447e20d900d81263a527e8c1b5036642a25dbd261041a07fc74e46c18c42190a33dc45b20a519de33d86c10ced)))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c98086bc8d5b1b6c37386e1033a04b41a691af02ae0cbc11680eb01ca445407f927b236119b6033850f1f7206ec37086ad0cda0404879810921c21dde15991c1063a4b5c0e382748cdb019c83893032616066c3be82fd0cd91ab603390712606143c985819b05f219b6982931e8a1f019c98181bb23521ab448a91ab00ce240c47f8fb920e206ec8e086db0dc22374090833921362424488910f0cda13b4279863b121a45bc96d826f03721ddc61790f303da3fdc2874777920623fc838928d0efa465c15387770c023b3a336c0670376470483888ff1206237488789110672048484d89090c9a0d7c37c85311f7217743709185185e43cc08481ed054a3fdc593826f037207247e0850f121a409434687930f2a20343fe866d0a91143e36d850f0c66138c2e1857a9f833f042a587f90ef20b52593cff7054a240c47f83390242426c48486f91f72470436d86e1043a171490e92e9062a4b64275879325ae24343fe867b164e13149845185922223e447f90710df214c4946877d0ca247bc8e2854b121a18142878f48a21f23e448188dd0672048484d89090c9a0d7c37c85311f720be4183877d0ca20a9c319863b1636241c04a81751216040c99250e1a5da09ba356c067120623fc98190710d5a0cec34490e11076418427684fb09e22424887890ca1c323fc48190e10d120cec37c85310db61774370878d23ee193c328890b0efa040c8798109054a3fdc8128319097a243408e8b73080a13aa870c68906761be429886db0bba0be4183877d0ca246148fb890b1076438483051a980ce23fc9818fb90376470437486db0dce1b848d489150d5a0674096834d235e055c197822d01d6039407f9115032649ee02a80a5185e4afc15e46ada0e24c0c37c864d11ba13fc1a38911260a1ab28d4c0670da641c437c8fb90376470436d86e1069e1af413a827109da071c0e4822d01fe49ec8d4864d0a921fe4417933525e643cc084913ea5e741c494692f2a66b0be418392f38cea19443be51a9869e46a431192f2a4f71314265890b24f62422999c19b099e15220a5d303263213fc223911b02421e4c3fe873f17fe02b40a55187899613ec8c3507ba0f64182998c1c904e9492e1c584c7249646ca135c1b5036209aa997c915068e23fa989c6e10971492e92590fea5871be492292c2a61b17741fc83f707120eec703523ba43a09ba8d5c3530db61b4c8d54bf591ba0d044814781a4761e023bed31312010a3e37883610ca20a3c153868906761df2147c28f14ed2ab655684c726191df65fa877d05a90a3e5068091051d29ce19c833b12d90a3e1478a72a61f4c3c2638a3ca65b0cec53f4a21812602445104741868e1d02871c347151117de36981a51d82438c21592bf0bee190a512c299144948b69168a9ea657291c17e8a6e94f31a1c53c52a7945a4a9c51a5329954619ec5565327943e281419d8a0c9d87366c76182cb1c394aa632686f9122a237495488fea64b177437088dd1212240c8cf8339238a2432991c33b14f94c8610d805117c14c7e37c931925524c5298ec21b00c207ea98dc363100a29b432a8aaa99471be432784c519453af648988f9120e243c4858095082e1be475e530fa61e28b2989d31314d54a369468912a61b29bc50f8a97261a2ab298cc969262f0a644a45315957e0a6450f531385322822988c6f5176145ae0cd916aa61f281451c930d147945ae37c842522d54c3604a8d109d2b288c74a841b1529219e432886721214c2e521829914094c26983890aa6074c0c4875307942a0a645545303a6062ada905c4c909862a849058aaaa60b41c49829307099e2ada983c299099e2862982c4cf121d41c6489907115794c0e14c8a18a5cb3fdc8c184a0856b1b8415a82f325ca4242980c5250c8546fe13891c10db64b6c8df82b700554bfe25092fd8c42411a703c6db0dc2381a97dcd81006233a297cc6f115751ec679087b11e854bde1bc837525eb10ec1f34eff8de2318a6f3cde71cc60b2c77f52f38db61b4c1a986bd0a52190a978c22d00f94bbe0d3809d086602d2976c219042a0bd2975c2f3042e0bda974c07725b5445e88b83b69f6318147d852e792ce29ec1a08abaa5cb00a415f4f6d9eda18047b552d7a27e4b5c96d52e3947a28d451f883114754b8631182bca5bf027420652dd948629f419c8968a4d31be455b51d39e8a18047a14e0b9c16474c16592dc9f5f117425c4ebba4d2181c3028fae936326c472f4e9b9d7609e474d52dd9df6180477e52db8b8a090227bc4f7155d4b6600981c721d54b5e01182be961313cc58452c18b360e5a2fbc5630bed497e55f8969068229f292bc05d16e50ad608482b4a46709bc13a834d048147060da81b104dd25f6261897ca37f09c419782408bef15942fb51bd8df217a436d86d30bba1b8435e86430c4213b425e854507121fe43fa882f0f7a19d43288a0921fe298274acaab152a3a545364be18dd21b6c37386d317c1464e42883ea9d7b193c75e50a38c46411a75ec38b07f21f043de87d90fea495c8f0427d99e629820ddc1bb04fa091475e85eb2145403602b839a9d7b09f40dd929e99e7193c1c58ebd095d08868848eb0837706ec1108bab8136270214ec5b51355088613e8eb1087a06ee07c827d037617e4122829d00c6073c5d585f501363f44679877b1342) (ReplayFast.packedGroup 6 0x1dde0cd81bb10d607240a585e92382019c37088bd12362b04522932d21221bd433d8a7f15421a2427d91810d551b3618f819b0a6217dc0a585e90bba1b3437c8793230a1ddc212864f098a1be429890bb0a9a0bf43fa91f714bd1dde53b885714c91b365908aab01f629b22fbc31f051e052c2f481bb0dc20c442fb8307185e43cc08486cd06f622f443388b50db6177429886f9115a229c86e88c1112e193c343880306c64162366c2b323821dda2fbc31f051e052c2f481bb238217dc40088b5157629a41b0865110c628645b385e9152214dc97c85dd0dc24c4c25d838921fe1f0c3668687155e183c2328ccf2121218e400831f029617a45b388011432052c2f48a91154e29042fb8a6905fa4be42ee924a900317dc18f828f029606ec431842503361be42f485dd0dc22a5c5c5888f05fa28245308091120a20044ab488f8bd22e2c0cd86f90bba1b844478093120a4b3c4ab926f12c2467c25d8965071213c4988488f8bd22984328888e9717066c37c85dd0dc228e404989051002253254bc5e914de4cac54b8aad899e4b0a482c6db0bba1b840ce834d20ca04b419784ed203a4b1c5d848638bee0c7c0a5885b084a066c4318a6511cb194417e888f899e1be4938486383361be42f485dd098a42ec2a682fd0ff21fd43ec87bd04f9216e2f485dd261d1e4e2f485dd155917de18f814b0bd2019c0dd85dd0dc22ae448d8ac1152a288c0cd86f50bee1e4c1a6896b100313fc1238bb08f270a3c0dd814b262622f42f385e523824cc4310857a8bef0c7c0a585e91446019c56081bb1572246c36d8a1d155629b41b180fb10021e4c17c85f7203a0cbc1998269264117de18f806715722b040dd814b0bd2246c5558a23143a0d8c53680fb100222f42fb834d0296179c2f281bb23824cc413a82710af6071c1168061237d17de50e806715722b0437a85310bd2246c36d85dd12d617dc5ff83bb0fea13ac8cc931a8f2706ec033814b0bd2246c5118a1d06c629b407d88010dea066c54a86db0bba1e4c197834d12d613fc5c54801833614c408e812d0e4225ac4008bfe8f2729b437a819b054a40748ba87850ffa200c2a58ab309da477218fc067121e052c370885b185e0a3c18f88630bd20c1c8798ff710ce019c3c9486b84ea09bc1ac819d164d1e4e2f485dd0f25218e0a585e9051e216c18f806715722b0448d886290cf1b8492b84bc90c71bd40338905148a1b840dd8c6311ca0674887485b863e019c2ee8913122a243c48188ff12021bc4298885786763bfa18fc14b0bce17940dd91c100ce1b6c3708cb1060e43cc1598d1d069a0c7418f826f0392219c2bd888f0c1e0de4435885b10ae13ac20a91e310c53476998885f0af532c63c0828f00ce06ec9468cb1121e23fc48a9313203a34741a692cf11b9347636d832f025a133c9544cb180ce1e040a585e90bba243c3c9c90b098a3af23bbc77722224242147c14b0bd2177407a810302021e4c68e8b21230a0a3c17e932b14d2297c5308a650de214c40cd835f0d12107c262864f25390a3e0dd814b0bd2040c08087931a3a177407a8b21230a0a3c19a860f082a32c40cd91a9217629928d4c19b0df214c455690bb1dfe29da85dc6f9098a42ec3895195820207240889320851f040407e82b9020617a42ee8275230a183c20a828f19634be453d8abb25aa29a2147c103020217a42ee85310df22ab41478a5f14ca0d7c344864f19621c4a147c1b9020617a42ee828ea30b177452085310df2066c52392a7147228f43fa841f098a1532590cab9158229149968b210dea29fc50e8aab14da0d7c34482a70caa201c40587830f1e4a841724d1d8f26040403385dd122623fc68e8335122a243c48189010de214c477f50e18a6e3bfe34487869a3b05e40c08d1d02ae03b43204d1d80ce1e4c489814b22a223fc48a88dd121e3bfc48147938376052c36d83150bce04443c982690302072496645f79572246c2fb479382024c723c0c06712250c5613a81c7062917de55c896b15822a54511919517fd0c5608080fd03024704138832f045a0af42bb80fe8297052c2fb83148cdb06040c4807d01fd143e98a83472631111e3c082e2862b052c32081758da622320a5c06720e206ec287866d029646ac0dd806720e2143c336814b26164c0c7dc86e12632111c0908339213648b40ba8307020243cc08490e12382171496c863325ad05d628781bb00ce41c4981866d0296111c98593190672048484d922d23821df432882fd054e0c540e4817501ea040c171930905b3131416c43158cda019c838850f261606ec0a593030efa111c98c83390df2048484d922d0c660aec15382fd033609bc10e9185062a34743c980ad0ffa4c142a641758bba14c437c84470ca247147dc86e10c662c6c15382fd06be066c8d48299012205d455851a99422285c049817582ea467c9835185a6160a9c83882fd0dd208742e2824125d20c5403987910f0645d49838119101d44460e4826e82974c0c98586f90a621774370931502960674223833b0d121e1c3be8101221f4384593c6e90dce171412092e900e6064a3c3c35f0ca20bf4153880d0f0e1e54356c2e302d60c620a5d31526160d64138844714e608740a5466d80ce3ee40dd91c10d5a19b41a7827504e2071c0e4822d164e3f0636d8623065e04c48884b278da6)) (q (ReplayFast.packedGroup 6 0x443c7e090cca21f148487090ff007a06c44e08f9b20e601847dc913ca1ff068429c81591ff61b5c2a950fb85fa1df2874c1a10a4210ac2a840578a42435c0d081591f36015a870c5210306068482c852321ae190286ec04d015142ee98588fea0c7265c14c88e8a0b31c142a9502b81d603941b490a7032604ac88a499b933629127cdc369034214e47cd810f205604ac04f8192a05706842908f9b0aa61b4c07580e51efe40a68f9802b214e01441454f9b8a4206847cd8552933716d42d7899aa03707fc1058e789f370684290815903062704095812f025a2b5c369828b1fce01442a8811b0856085c034803f1f36418c1f54fcd83660a327e0c56523453e6e11591a2946328c42504057834214842a884390856154c36b86cf0da2203c8c49053201a015c2b780a922de41f27bfc37906ea0faa77fc56f0c8511ae310846a9d83276c9458a9e9d7b27949418abc803f15cc00f4e9d8c9e131c8f04e9593a6290c14f88fe9c0715bc8064d6f80d2013402984109a3b177c88f49b980a601a2223c9bb0b5e26e20b1c16502c6111a68ac10d17763fe453292849a271b6c367860c999f040417b4cb1800e03c2631c1a517171c142ab40e38176481a06ec0e3000603725b3c5bd04b22ef2511c37714452c8649889af0682267a576c2810f01259627e84ef12c92ab65818b1109f2261a550c4fd09de260a3bbc77713512a5e78983b11e691e4e2c48792952b1be497c445b8cbe116a548c6f724d129fe0d28ec094df178c87f47898b0e1e2233dc65f0cf529b63338d6e94cb168c93a444d86e611321f9c53707e529868be91728b3b16747e64a5f94be083c1048df894bf397c1008e9c9447166c2bd4a218df215224ecc20504223a724bcc209041e37ea48dce771e8e080c7154905920a09941298e02920b34541278cf891e723cc7bf83ab1f0d23ce1d883a31f35223e7ba83af1ea521ae088819290cf0e8c1d883ad1f35216e7288e911aba3ae47d1858304060ad242bca9d12c213cc54d478180a21e02412c18109cd07d62ce81f4900716f42df8ea29003066449847dd8b6a16cc576407180e2486a3d0c29711251e4e2c285811ccd1e162c185870b123e5a3c0c59d03ed12ce25984ea8ef31e845f34777956e0a5c50c46cd819204ea33cc679098e133c4df468d8b0e15fc72f45f7880a40aa2f3c26521b1145e7ad8f6707523dd218fcd4504ca38e218ac12309e625e216cd2730846209215ac24d24450a6e113834f04d90a3e343812309f2135a13ecbff2036446a0a5c14b21e2052c2f281bb23821b8413e8307020243cc084828f25b20a6c15a8023094d0a6e2b4829a851f09f43708101051e06ec1a792ed04e90a6e8e0856703924b5c137427d829617a414d827d16ce0a6c13e8a6914820c540a585e9051e0b640dd831f238222d48488a7b054e2a4417e8a210bce17943708517154e040c4318a9d0d1a2abc2fb8967032e1b322fbc19d06a617da366c339204a458c8d2468da57a11944b3930d0672035c3e0877905ad145e13e8a6914820c540a585e905b229ec1538a1915220bf42ee91750f0a1f141c590fe84fb0a6c21281bb2382052c18a829b05b20c7c28b86f9033617a42f385e50bba1b8413e82fd113e28245308a5f21221a34532810310c6298c265854d0fea1ef43ef90ff071212f4220846514ce13bc896468d829628242f48a610df2066c2ee86cc84fb06ec8e0814b062a0a6c16c831f051e145c2f385e50dc209f40818863099e46f419a83530d1a297c53190e912ad09f626786f9033617a42ee854d0ff21fd43ec87bd0d1a09f4532468d8df2066c922854c8a2f1be40cd85310bd2179c2f285dd0dc2226c51a8a2d1472281442d909106be194420f810310c628ec265854d0fea1ef440290ff0d1a0e2428b8a3e8bef2c9c138431fa32a0c7a16cc29b062a0a3c0a585e90da606ec55c8a95144614c40cd8a7f14da0d7c16c85f7155603ec39087dd21f517de0a588bd037647043708103063e4a1c84842d98242049c4b58ab306a640a214dc067121e1e04033928d062a0a3c0a581bb11fe240448182a711f20b6418f829a85b3194407a810305c60b64485431f8bce0724137931d02322c9a18ac28f029606ec8e0834f266209d413881c7045a0c5445a8800862b052c8a8814b063e06ec147834f04ea1b4c8e09331038e09c411685f70db60c5437c86bd09da4ccc3fa87bd0eee200c3fc882f0bce1794370879310c6133c8de480385fa227c400cfc121211e4e2f4871314ca2ab454647778bd21774370889b1472281442d9091083e43fc31092c68bef0c7c369828f0db606ec1a786bd09da052c99883150bd2470403385dd0dc222f455c891b152a42440cd862124163a542a384bd143a1fd41c489d8863f019c487878103760a3c0a5834f2662019c18f8d1311f10c7e03388fe851f06ec370828f0bee21ac976831e8d9b1314440431f8bee052c2f485dd063e2ae497c8abb148229a453d8a910676438218fc1bb051e17dc43581c9063e052c2f385e523821774370819b0d9a128c3bb87931002218c40182fd10ad218e33d88f29007200c42bca5f14c60cec344918690071be4298926f10ae29d2400c6f903361b8453784252656230432890912652132c93847938df214c42ee86e11136291c95390910fea19ec99984fb1475) (ReplayFast.packedGroup 6 0x5c29b85330a6a105456584b30932147c0d2855717161b44948863c896710546aa83ce89231c04285854e88cb139c367854e87cb04dc23243cfa45a12cc1c38531002e14dc25988c5118614d4566853315a6126422c8385079e29843318181233d0f5661c8c2d09122da200bc4b3082a005c1f283d522d21ad428686448813261c21388e0880b105493743e587ca14cc2988aae87cb005c29985350e0e0f94579842725de24821f2c0170e020f9433583d50da21054259863d245a124c24c929d09710f961ea8017082a101424883e4880b005c20483d50da614cc298841511aa234c5828703160612cc2138925013a1014934875a89230be420486d1020606946aa811b0922414a1f2c01708120f54368841507ca318c6aa870120a6123c259863c881314cc29a853115e21c1457a43e5802e14cc2988b050cfe30941d98c1e834f14640d3855087ab0f542998535154a005c31083e38da2414a1eac621002e1b4c36784150792102c93a875a802f10541f2840924e6005c310861d07c60f5458c84b887ab14cc29883d487c7005c939840907ca14cc29883c907ab19ec57140178966105493983e31446005c20483e50a5e14c446483d494470dec1bc83771c0d0f5658d928d250e495c2bd83d50eb6063c5f886ec87c7005c20483e50a6614c457184992459005e939840907ca14cc298801711aa2b8c46983e314460e5433d84b324d1288e29983e50a62102400b8ae324e619ec2049273002e14cc2988a2307c6234c46a8415163610440c483cb25090f8e20480170a660f942988ae324e619ec204801707c614c429988d311aa2c6c71d43e3882a16341f14e3b8a62005c2048533082a38ec3ad4017a4e610541e4916522b60dec3108459072a005c8b3869b2315005e2f68017245949ce93983e5081214c429a8add0a662bc420a83c922ca124c1f15273881214d429883e515ba14cc2868af08813105490a43e5882a0f942a784090a3e0f92204c475081219ac3204853827243f42378852a4e30d641e490fc9fd704e4429c69f065d102620483e587ca14d42988aa6881315541f285330a6a105493843e588120f9442985330a6238ee04e8925084e3fac581485387ca05ec4294bf18db212c493a440987ca063c2978409232a06240c18475082a0f245f8840b06ee0e5471d865b0dda12e434d84dd2317005c1f1440987ca062437084090975288e2c69282802f16347ea80170af510162f8839508210f961f284050dc24a4437085ed08ea462c916858d1faa005c511440588ea14bc20a875b082210141ca922d06f216347ea801724d10f9620a83e524f510168ca86210c3a062c25c43e58966105420286210dc249842f685f107ca15ea259c58d2459101637092730972101458c43e58db610541f28181079212cc20643e5802e17a437486e108ea14c420a84bb097210147ea855511ae109c43292a11652137c1f252a18af211d40bb8bf10c894a760bc8550a51b15bc2b98395250d1196099802a879f495c232857b079e138a232c4650cbe042a945c3cf25954a1e58d840b08220f540c49285a34615ea941d28318a60e846375283874e0eb46204b198302062458c84eaa4f70f243ad52758306101c2755273896e12d40c486e1082149c66318af4a06306948184ac58a322b128c2c701230949be28c8d54a4d30f2c2bd515b8816103436d915aa2cb138c27286db22c943f609c90fca4b3144c27148c98a1a2322703ce070815495e34b869b0af5492e04e8410a48b090c7ef523b8e0a153a83ec27717b10f0e29b853307851246248907ca45b48b41d783ad197948b662d83b318a50f0629b85330b7a0f021e1c06f07851fb60a1921b0fda140a911c1430a05486e299853501761142905c3c31fc61fa28f7cfe310222d9a8f0c0c500550ab630c82aca38b16f41e34c058b1230127efc0451fbd46fe7d09145a28a12ba8dec6fb0a9546ae866856321cd233e01e8051119d46a63178635163546961b3865d0dd9359e02e91a49aab06942a84d4d9a9a35541d28d66a34b168c1cd51a38cc612ea8cdc3252335466631382baa23718a431286ec8edf095c016820d0edd191e344911b0c8e1aaa309c4370c25465630f861d0dd943d62c786448d2b1a5419946a78d0e13d43534c218dea13ec34490f50a8930766108c1d0325195e32c86570af534563338d14a3230c2c42551858a36153a8c0d0451fde3f628b9c30d0435452632e9148a2c71bec0cd84290a9945462eb9133010d443e0df8bad040632ea870c65b0975418e23484eaa05b15b42ba8471003a0e6a5afd0631355015e29081a121c22d7c8f580570aa20614095842b003e40b4887511fa0e21334888d22d121140b61bb805300ca40b2887c1a10a422d7c2a986d10a72438408191b123d627047cd90591a2a0c3c08d80eb137143fe1cb92c121d3167c3764b5f8a4641cc2908b5f1efe43844e090ff025a0d5c0af80eb022e42fc03092472279407e0a6827496bf2d7c29081a1232243847cd90ff0256407c874923b07d543a601f8fd50aca43aa80fc52121c243fc094812b025e06040d091911f36416480f80ed0da2046c518838521d209bc0308241061e15d415f9258a1d30dd48e0913c96bf0684290905916be03b497f8ad702363f0610c904896bf43a48708521007a2d7c87f812f0256))) (q (q (ReplayFast.packedGroup 6 0x91430648158cce4a623bac5af0ee91db619d82a7231e471c8ba451b8a361c042a9475f87f62df212fc2070c02097c11d875f0eda2d8a3bcc19302320bca393c3fb1acd1b7e32e91908d9b1a0436b8be507ca064a154c5650aea1912139c013007a43aa128c9af05422452036c06d168d022624c8ba880db33040368bad04ca00c413981bf06ca0da40ff87890e961d4c7f0872904762fa490e8bc7190501b603681d7011230cc5a38cc11fbe09a45f481bf04f207ac7f08811048609445de8cba84e733045a382a9175a161c1398365011230cc09e835904a232d4351818b031e05f40c283670286436c5c1918d18120b0c08b8c1c85530d940448c33027a0d541348b4717d21b342bf8cba84e702246198365027a2ff2128c36506d216fc2de8be9243a320a044c089170609440a08b4684a3094419a86df0dae1af4154808917060cd41b28369168e3304017826713a61c9c5d68273201e48743a98c830e522f1a393c06d03ae1c2e24c8b96855302245c182c923fa3022128c08917060cd41b2817d030a2d1c0ab814103b72534539895a811301b40eb808911962eb2044c36506ce4634604806d03ae076c65a83df19822d1c6418587006202220edc06d03ae127c2c6836506ce463460482c70dbe1b5c0be818509da154c12881db0d4a3302128c33503bb1b7c36b86bc83b713b43228a5114ba188427784e714b101b6660836506ce01b48fd8c0880db07745f485bf0b0a0db40df8b470066094c0368727175a094409e89550e461ca47f08753194a07ac0ed81c484a307745f48b470e4e2eb41288c3300da094c01985bf0b0a0db40df8365102a3f8465281eb03b61de486d41db83560aac154874903b61c2a40ac36510222f5c3bcc6a306b1094612882c71fc21d2c8074727968e00cc0ee8be90b0a1c9c09e86cd186605045d08b828d9b094c0df836506b21a8c5eb86cd10211c9e12981bf12aa1c8c366cfe1047709e40f541dd83ba00cc5a341dd83ba30cc1b48365243a320c2c281bf0316063c0be818504762d1c0448bad216a086460e82dd05822f0a044c06f04ce16f4163900f21b61d2c3a98fe30e520f1c04484d106822f945978ca884770774619836906ca48746418b8301720b245a3826700de050439341dd86d20d9490e837d03ba205435d83ea83bb0da41b2921d190606fc0d58b470ef22e0c2de858503ba1b346548621006605f40c28159091e08ea393c0890e4e3fc406c423b8d760d9465d83570c8243d4121866b175a443c63a8fba83bb0da41b2921d0ef22e0c05c8b4706fa06fc2cc8c6d07d61aec40a813d047607740ed88b284770da41b2921d190601bc01985bd0b0a0db40df81ab001e1c2c3d287bb0e460e0459e83c71fb2022423a8ca909a20fbc121902d047522ce1b38369141120561b283588ef3320c36f818517ba13a465a8be51952134c23e87788faf14f4897479181361e1e0cf895e8c271c1c30946cd86da2cf430c90688aaf061c0c28183030205dc2ab85510da2142436684b88eff00ec8f04775899e1bec21192b08e67026c8548fe7032617cc93e47318ac615bc322412586760492396c65d0d010ab605e82ac8e2b055413a470f9e2e3ce42408da48d5306d47e6461b84ca0b522ddcbbb14ca29b218bc70306121a02171d13d02ad0b86848860c83c324147598e47049a35420ecc70f03c1075e8fe8bf703ae2c8c62f83650dd21b5c1b3836918b218343008a0f14160a9c50341d785c6075c0ec8b9b04d230ac8fe8bf70b760b820eccb3703b20da41b2921d188a317c2de82e304860c5c2fd42e1866a2cdc0be818506d22dac0ab82c905c107660df820718b1075e0df86e90dae0d9c0ec8295052e075c53590ed120107661b48365243a311462f8b37246a16f4171824303b20a642fd8b9b04d230ac8fe8bf70c36206439486a90b762daa354c02f0282022230dcc5f05c6090c1b48365243a31142de8bbd18b117ee2c388150f11076659b836906ca487462282e30486317c0ec8b9b0f1200c4891875283b347f45fb82e304d230ac0ec85bb98be1ba436b90b5043231643068c150c0214be1608a4283b330ac1b48365243a311459b923506e20b8c12181bf035605f40c2836716d6055c01780b902824114391870b03b2255a171cc5f05c60c5e3008c5885c7317c59b825f0dd21b5c30689e285c305044a342d780762f040a78ffa85ab0b546f28f9509023eaa16acdc9090e11ec7c7427b8bc6444a0c8c1910a7205fc29f80b5123105ce37a914c82c704cc068412585fa0a9c32886890de214bc3ba882b10760b5c16a92630ce61aac3548035090a15fc0b1879118460c6418b816f024a16fc12787870bf6036c38a873282e3489c3a941638d121bc415382fd0a5e20ec35486ab09da194441586730afe1dd416b9263090a0b5406981630e5a0b6c335878305c20b8c8ba82030b2e05c407a817301ee1e1c2ee85fb0b76133c3bf827b035200d454e8ab711662a9c30686d120a6467c2208aaf0c3613e43a4873101b509ee0d28d550aa610543838067122202bc13d876e8eff26a418786ad834a046a0b1c2fd054e058a297c77f0f1a1ab2259ca65014e359a248c7e10fad119631c86310af50f3e1b485f30dd9005e1e78415245a005c28484910b1a15442a781770e0a119431084930c79005e916858d079e) (ReplayFast.packedGroup 6 0x176a4ddc5630ade0b82419c687179a1bc43ef92428ef30c2c8a547099f9645e22afcfc9133104ee0ce91b0803f04ec2af8053003e45e41cd856f027642b437f87030ac618fa359c20d04163cf2325d0b707d518a60ce864a8b3b16744e584cd136d167626784c91375157e6b3842d0c1d155e8ab9179239912ce38190ac8277007c1b48af700a604ec8bc8a4f239a0e6c5b9818302f6062404d85630ada15bc2cf82872182005401d84b3044e0afc40a855f079e155c490859d0c52467c322459d8d2618dc238455f8aae19fc08d4557861e046a259c053003e293c04d90be8277007c4198053096616747e5855f00d2004c00a803f0276155c75f90be8aaf359c1e490af0b960fec233915706d22bdc8b885570e121acc13a4709821a1de485284b90e12270437647799fee2cb449087088277007c419855f00a601a48ab8fcb08ce16742598af7007e0da485f8ebf0ef20fac13a81510276144c1ac4779821a1de47fb84b88277005400981510275155e1fd85568abf455c7e5801f1ace42bc2ce84b315ee0ddc086855f1ff1293e8bc8b73051520ce01e89b90136068c8668563256a3fa23c2c833076d17563fe91c88abf0da40d180630326032403b902884e7089c1ac8274803f007c2af827310450aae2678a4e84e71e4c8f88a65003e014c034803d0abe4a7c13a85f914a2090c01e803f14c22cbc3c2826f04e648742dc856d14d617547f4806f05562042528c01f253e29942af805300d200f42228111061e119c17b8a23863a09ba4e0d11b0d41157e00f855f16be1c0c3c9860c8c53410c3508bc90c5224822afc9ad003e157c4d488e90df2007c5af8389084a133c8e487f50f7a183c21689a114de265a422d21d07d5157e00f855f16bd1ea627889a68e930d3485545c188ce0bd22afc7930c25136e201840688cf167c3338bc8810b3fec0ac401f803e10bc042429d826a4bc20b3c6fb0b5e133c88b40858346434400fc06300a60ddc00f91cd0736158c2b6859f010a02c404b846723b50216884808507120a744e0877705b2136c548824b099e16d40b383b70f521ef42af8a1b14de2a4a2afc2971616284226dcabd052e287214ed109010a0e2414e4419833213cc84c429d9356265c4d689a1053a106453787c10f560edc2678a5088cf414c233845d1089092e26785b5222d02160298085007a06c42d684db016202cc57b8377168e1702112c705168e1a02042c0850e92307c758855f0496136c05880b30156018c08b811104de08940368a2314a327043bb4a23898613244d2892118522c740eb923100de2cf46264749810a1d22125c08504961d262d684db016202cc57b805306ee018c43c85c18b821b3621791cc8b83248408186cd0235157e60f926a8497157c60f84db00a60ddc1fd801f239a0e6c2b6824b016202cc0888a5b101e01e41ec424ba43e092a2afc08509b602c4059855f00c6045c0888225174a2dd48fe8c0105962662112c1b515ee08940c945ad8b3e196c5e4455f983e092e1378eb0844b2bdc0298377203201dc5e4802b01922482042cc1f14ca29849358445044a02141258a6a888b288c9448a508497307c26d805307f647341cd80b10166018c758826f243e40644074225806200bc08b8d70810b299426d8a6100de02ac1258aa5044a02142ad85930e463fa4155cfe307de0f12125ca6514c2014c0888b2f23020fbc12591cd185212e2112ca6100de014c7d980ab15ee021439587290f4a1d4c11282ab088a07fc632858915ea0e0473f81bf0cfe465433e8bb70dda11e424185c9064a1ac474c8e9f09ba1a82222c2ab088a1ffc5974445966e2eda112c06f0156021439487530e561e943918fe10b5a0894155c3b1176d08967f18fe100de0dc42af81a903fe31942c48e6b0b8208943a483c706220aac2228e6d1fee3a622d6cc4d0b5a16242afce090abe37f260fc43b09b5298660f81ff14c1307e687820d19e11e4e2f48fc289b7068c0298377257602d404e8097003e47341cd85630ada136c01f83870f2600aa26dd2bb120a02d404b809d07ce136c1f64c15982a290a60ec6210c89305647f82a113311ae67ba820d1c69136e26d83d88d6742e435986b90dd930262b2922a97fb390c72c84811b012fde37e864497e3041c4824be98c4211c23c9c65b1f5d0f5e05083d68f0b1e143c98e470afe39125e1c62f0c6a15ea302c6050c0e499a302cf870c0a3e5a5d6c3cb0eb52e861e585cc97072e0c4d64b9b833a40ac08d4b83957a0a844894b6b8542268a540c34715012da67da8f6c880f101c1f34b6384d2074a5a9c6bb21e916fe13491a68497167c32d839e8447092c13c85bf16a600241114b478432480259ec03322a52cde24381171b092cbe5978207041a37fa597ce6703fe3a82591ca13052e2a7a58cca13052a242257ac2d3022e3622579c2c91c312a965528df1040e3912552c20d03fe3a22535ca6b041a07fc7474a6b9c9e081c6fa4a61840e341a411c82314360a54488470d8e1a39d252cc215039d29465118ded040e38b2511c20d2035283e2f5814a94171b4491043d787ae1d6a503c2110416397a4afcff700d5251e04d828a9243040c482c65b09710fce1b183f314dd235617f8a2c9197066c95248c98dfe42b214ec5af0539155e1b481a5101e01e475f80570aad2316080927c9167)) (q (ReplayFast.packedGroup 6 0x647dc8019112e217c048802111820d8c42a836b06ea0ddc1bc837b0bf21bfc1af802911523dfc276852b0a26147c43788af116a065c091853305360f9c21688a7197632943fc87f50ff61ff43de871d0e5e0fe41fb80f5071a0e3c1c583bf077a22b429e8c79097a227c32486d90dc20ed407b88bd0df220248dd868b114602bc0418081110a003c1a7881b0e8e09d42eb85ab06fe06e42c54029804200a4460402187e60fc40b288b5004221bc27684f105450fce1ba83790ed50a6e20a8429083e22e414d88a687e3059445a86f5080a217c0cd854b0fea0fcc45484ab02ca22d442f819b0032225c37a8531082e0d8c1ba837906f60d7c1f38805085a192422688a707e222f44408ca88957101400c8fb8880b059445a86f50a62105c00c889706c60dd41bc837b25ee22e42f0809507ce10bc4538cbb0a8a32643fa88090f7a113461e8cb487e7008443785271efd0fc625f8cc085370ddc1bc8b1c82cb008402b886e80430dd41bc83f1116a00840cb885f08720f9a010c021053622f4378841706be006444b8363089a0fc445a816510161e3c61182a5101a048404a837906f61c8407a84ab115a03ec44f83f3115e142427186d921e60bdc183857087e7006444b8363053622f422686f1082e0d7c1f888b502ca20340108121012a1c841f984ab062204f435184f90ecd0fce1f888b5095622b40108341053622f41bb83790aaa10ac457840b09f220cc369888d115105962998537115e1554453402180422cbc456402187e60594010829b117a1bc41af8019112e0d8c20b844d06f60de445190fd115e14cc40387d91d390fce010841706f60de445190fd115e13e4091829b117a1bc42268019112e0d8c1af853310121ebc26b90df0f8a20341f888b5012a1c8425588ad226e0fcc20288a8895703d43b8402186f2006444b83f1116a0ddc4538021085622e496f829910bd105e1bc837b0d122cf21f8c35f053622f4378844d0032225c1b1837906f614c40cc84ff197615243fa87fd101247dc59e435f8032225c1bb83790bba17842f188b915ea229a14dc095053622d437a84ff06be22bc3438cbb0246300445681990a62006444b83630a9248643fa80fb0fbe227c26b865d232212ac2b88805062e178445c40958032225c1bb83790122025442f88a7085e4b7a1afc35f053622d41bb837906f643f428684e322fa1b6c0c18413114e228c1a084ff027a1a8c1bb837911360d6481b8f5d07e23d8a1afc29b116a066437a837906f622a41af90fd114604841a0868918890d7e454829b116a0dec4578ca909fe066437a84bf179a450c2a4429b8032225c1bb8379053622e460088ad18b222a420b88af06be2f3442f87e308721f0c96f9083114d105e284917d02ee41621afc0191f6d0a6e21b8c6280430ddc1bc85e90862102a00cc89b166e229c01088b5082e0d7c00c886f06f60de414d90fd115e230401091e311690a6e14d80219756008214dc35f0032228c460886f06ea0de445a876b206d0066010910b003222a4014c5251efd006645a835f10de13f400c8885033200841ba83791efe4bd41f385131172105445791bd02461fdc39e889b0686410200cc35f10de22d40cc802106ea0de400c88a307ce0fac20a84ed194a14943fb88a90e7a4adc44d4019813615dc01485690032089c1a7829b050a42540e881e505790d7e3f280210ef63dfc276809b1892228c5b988af11821e1c45c86f3166e229c2ef868906be346c20a853706ea0dec5d58527116a22a4264854519321fd440487df089a20c465a47878f2200823bdc02101361e1c3bd47e586ea0de429583ea8ef71dec03380208ef71dec442477186ee0dec25b476b882a0f9a353c6cf09c51a0e87b8bfe80430dd41bc802107d516a61138270804300842f586e118561424457851f11821a1c290886f0a3222a427688b9184a16a45e68cc08b531f7c41d9054889b0ddc1bd86510c9e227c63c88ac876b469432d889f115a12fc07d904b0a8d00861ba837900420faa151cb0b115d097634184ea804300845d291f10a56230462f88b510be066c59b88a7083e145445791cf0fee207434386f50a4e22a445e91870d4e0cd412e888504e2089c44d833b114500865d28c5f116a217c0cd8b37114e107c4378c6d010201fc64182430bf209dc01081fd23e20a8c3b587710f4642b445e88b5197621bc65287f50fbe1fe43d585770ad21b4437f88c119e216a42d5863d09da215423a850d070222bc1da81230d0e1f941de84d7071e1132678c8b51976430c660d26111590086010801900d132ee1bd84cf098632d645e8ca9924222b2652c4ed17fe151c46084c90a4a22a2636c85f174a317c45a8b37114e107c0498c6c990721bc59b88a710be2e9462f88b5083e024c442808318db47c493688bc98bf1c1c80b4c59834a472a5d2c85f18562e9445c837506f20fac28485210a3e1464457886f118222a40918687184a1bcc622c89b1873035c7e34c2b985630ce1ba837907cd30ae59b843e984b0d1c44d4c1f834a4162600c65b24c12e960cb8f9b10dd2dd61bc837b0d2649625b9c51516152cde2fa8b36967b228c34390fd115d2cde1bb8379014e104a597c37706f62cb608184b6963b17a42054b0b825e45f257ac42d08152a460538fe494a336bc6db84d31b6527062538ff70196) (q (ReplayFast.packedGroup 6 0xb7c00280f12422061c456839108ef2bdc63842df996203c410386d50dc61a0418682de800b061c00285390a7625da16fc187000a14e429d8933136e13cc4da418785be16340c3847f131d0b7e0c3847d08ee31520c3d075030e31442418cac830f41d42c6818724122e020c3d07505bd0016276818702fe00140ac48ad8a7214f42678443898e2b72002c44317d6034c0028b2516ba13b41f589ef16b1110e22184ed02fe061c0ac4443916a22bc069924d115a0d4c22188b8915b493406988b1117613d445a88ad117122ee45a85390a762aba45cc005168922de0028b32916b22c4457853b09f613bc55a835313bd22c629d8a9b11622a8c457835313b522c629c84f1153922be276817f030e0572221c5390a7a14ec4f989f9088627b2456c5390a7a14ec57e8b0708862baa455c01b00d122a660682cb175d227644e8a5c914f1b848f848a589964222451c52123b122863f186108f232d343c84885900e21c2435c077023221aa052c0a1014a2022083c885020e12da44fd01d21f922764a984f914ad226e383888c8eeb0bf43ba48839bc237746e24859833a435c076835e8b17176c1ec4291a3820a442c5885885230234148888291330e8c6ab405b80b62dba44bc7fb02b1224e0cf8527111721a40ac4889814a00aa443c19b230d221625a8bbb0cbe0af2193c32706b109ee5028a39145a09ec51e48818a0e154c0bc919e8923166c87443bd89220ef2231c4630c460342007c00f173521fe0078bc290eb003c4dd4871801e45fa3bfc00f0efd1196007846490df003c92b42e1801e0b821f2c00f07c90b8e00782e290db003c8144869801e44f232bc00f0cad2196007910090c3003c8d4466d801e19b242fc00f227d21760078b1a90ab003c52d484f801e44ea424c00f23ad20ce0078c949047003c8ed480d801e3202405c00f2229202600791a0900f003c82e47fb801e453a3f2c00f20bd1f8e00790908f87003c424468f801e40e20b0c00f02c11776007868e820b003c08240ff801e03fa2bdc00f1f9d00ae007802a887b003c2bd44358b5e47a212cc25704b235421fcc56b0af218fc185889d03fa023414a801f0bba21742b88435087a22ac45283f911611e863d084cf098623423d0c8d9098e23323cdc4fb0d55087e10f83e68f2306fc5d9820917310fce0cc83f285ff194417f478f807230121fcc4c307f1006601c80188d0b1a4c3424787842a46aa2f6c13320c50f5e2f683d68ef7005c5bd4771802e312a3b5c01719411da600b8c9e8ecf005c5a04747802e325a397c01719351c860078277011a429a354c19921311a562638cf286f7130c1bd426b8dea470a10fc3ed0a2a0f62109c1b5036209ac04682130d2a087c354471d813a1d6a135c21304d6220c19b8898842706dc0da8213212a22822c5c08d0522217219fc58b09fe0cfa2c5c87109e221d219fc4f911a5084e0da82130d2a06c40d9858b04261a540d881b5067e1aa67568e00867f09e40464213917e1a5412181b7036a0d2419f821310d91a5613588828d1704bc28890d68bc321e42eec8b7011a09dc3d045ab806625522c5ce691bde093c740408d912606cc0da90a9011915c608190e0883b361c1628e1a811b224c2b8808d083a162c21f441d883a21e444991f30dc21da444e889323e606cc0da90210b5622dc0db86db050a060c19988a1248e226417c830d0eea22ea2d5c08d1161162e0d981b52041107644981b3036a408420e441f8d2a0d5220ec8930ae23f442c585ab083a21a420f88c68b5706c40d98df68b17224c7e8808d11ae0a84432441d811a224c2b8858b083a21922c5c08d112615c42148421118515de7098e25058a35f220ec41d10c10cfe44188bf067e22822b8c0a70bea1aa2046c89323e606cc0da828502f61b4c046855289231244418408d91263f448f981b322f206d4142808d02f61b843b485710bba15e401381b10ae606d42848249238211c4085885910fe2224443888b098234422b8c6d322bd15a61a9815e8a97068428e81588a93080c3cd44d58cb2169225ec03f00d112b61a08a46895734f47b481431b61115e0cc8197121d11364118b5e8877003c0c480a1014a1dfc08d4417953e2dac4844405801e18c431c8c8087f3178c4f543bd8caa0ef21fbc1a50a3e41621f9c4fd256d0fc632e82f482d712b40b59080877f1be42a243bd888649fa1dac19d02ad0bfe2da82ff22d50e8629283ea871f1c0453f438d8dfe283c306437b8bc622021bcc47b1f150dde23b8dc086eb07e4145436b833a055c1afc18102350c5e1d883a31ebd0a8e1d98f82853711ec2438f508527099471a41c38b12070a109c12d065505967c283a1075e3e7a093cf5b074a3dd207bc5350a66115a07ac589042502be72483a51cbd02567c88f9d074a3eb2048c6bb094100a632e8316804312741f540198b123eea007c01906d60dd41bb837b10aa225c1b180211182003c01488b50a6232ec6198415015e21bc0cc80f7048602541af842f16ea024421d88a7115e22e427986fb1f422ec4440884f19321fd41c688ad01ea1ef425e83f70c92196c1de8809117a1a2c26a87ad0b5e3e342c2901281ef221400c88971866003c21d8293117102be01087e51181024601088c116ea22bc007811d0246049c43788a30a560d448ef4029801e008488588c0801f) (ReplayFast.packedGroup 6 0x95444c824306a923d61218233217e09541ab88998346026c031854a853f14fc0fc41998332065c4754107a03a041a119c23304862d341244233853e2324119486d802221b23ebc7d70cc610f2119c29f0bd609dc0468255048608cc01e8215043221c430a8023003a05ec0c4835d1016046a12cc8f5157102be5aa80ae8467090c12a835706ba01841198277011a202c14f825504860d740ce8357064605643078c671f8a0f841d8825884af2cc45aa8257113235241d58d4e96b338fc1d98e4491330ec444c4b5596aa38f41d58e4496ab0ec41d18e4a907b066c44386c510792ad627a8aae89df13bc27d8ab4969b00f410a828701f23f4a14fc24319aa0a7a5a5c7190a260fb25a2c51f087d2d0638c83a0967b12441cd4a2b8cca198421e454b84ee02341b48233064603fc0c944e990de0f94274429f84ee02341b4825504860a7c63382490a96086c0f3827f1f8a0ec412c803f0b1a0e1c5158499033a21a40424b3b8dfa09dc046867d079e21fa2a5c30d053f019c1218ebd18ce0a7c43d866f1f890a7e03382431d7a095410b91071f8a133c266829f1d82045c1c7854b06b90a7e14f8ab684b309648634b3785963b3a59ac67d0cfe11da599c19d01092cc66a68257165f397c72183a51c910a7e14f890e964b0c8c1aa41cf807a073c07c88710516007484b425584aa2c7601e824303a52c6e8f88eb4961701cc0544af79e0a0ec478443718dae1ba43064317862e3d541d58f4c86df0dbc1b88f5690db00744364a4f80a6359c52742b7833a203a12dc2b70879095612a825a90d701cc4354af5823204440c941fb884a2902014c70320ae00a429f81fa95c321a40c94add818600aa551c58d0926307253fce21075638a239ac0ff0e6923d617e8a68837b49544e9404b809606f2478c8f511e1296e1f284e694af0fa403d826e94ab21bc2714a5381fa0342526c02f0e6e1ca46594a33a612130c98149f3817631f24f7d071098e4c224f5c2951409277e137832304e923d6962841b13d123c647888f493773cec0a18d30936b2f4c3c4455984ae26ec2ac89b488a33f8c3e491c5001a11424ddc0ad0062483c4c749b5815a01bc5f7898f806241124bfc3d30055042e32d810a92ef09942de85fa923f247c522493b8b7a4a52313d26f123101d603c80750dc5094e71481ff1ce9093e31382bc849b094c1278d59049a3ada127c24f04ca345a2e3c5c707b124d614a8a149247098c130c2611ad1247e26784c714a923ce47982d105863642479cda105963b1a473ccf51c56050c6ba48e187a2139246fc2cb05a23b22129ccfb1c9a094c70248d9816a2f6c068882291af04d4098802a91a7130c51e48d191e63e12466c19d00be21240c9809710160562463c3670202064a461cbd1065923060508097087d1cb6382872c8d1f067c34748bf8df2066c12548bd86d20674407806510d122ee0d1809b032522e69258d6e916f1164945450b846604d488e8fe689bf1c04285855289bb12c426e84df08ee00147d948b58e02147c2a948b18a024182457c1a5115b040c08d48a98e420a3202cc05900aa064a44bc0cf0c5a324202dc07703250016002805a89230014248486b800a21aa423c005112d20a60029198810b0014042413b800a04ea007c005001d1cce0028732879f00141e742d7800a0b5a3fdc00523291dce00290fe8e4b001486046ed800a4692373c00517811b8e0028ffa8dab001459a4627800a189a347c0052361032600280c88c4b00143fd4611800a44aa2e9c005207d168600288288a7f00142d0453d800a211a29dc0050d1d11fe0029022817f001405f4477800a1bb20c9c005032510660ce8ad70235064614a890a831b001402d839a81e315bc31282f725d6439a002c53f0a7a4734078800506fa174c63840f181e20ec4002c18d000a1b9c36a8611031a10640028190883306340028c9d01e206340028af7075631a20c6c18d18a90e462618ae083bf048c20c4005800a0f845aa418d81e20ec4456417f89324842003ca3f148213c45234005800e06340bf8923000a001c45b4005800e1b8c0c68cb103aa0bd407881df0406001423b925b08fe127c7df83910cde291416183b117f511de00386e3031a32c40ea82f501e2077c1018583000a11d448f82d1240e1d4c05b873714662934311847683bf077c5f5817f000e063408d41df83be2e7c0028007031a05fc24f811a83bf03c429d803703be1c9229dc0f10e4a03c43b981d5000e1b8c0c682f503be03c42c0800508ea0e043d2873906fa22a40a1853b166202e406f83a5058a2bdc60d453b97d60014276853d0a7640bc25048a981b602dc05c80bb14664b84603447f800e2e4222acfe30f92115223bc9f5016e0af45264391800a11d462a8c0d05bf1624161847e800f0b7c0038baf000e0b7c57b8ba3075603c2003c0f1000e080c1c88c7708ee0ecc1d592531152493c1ed897f18d122a657b8c7b11522cea23bccad08ee32741ed8cc51696321c454c5bd0f123ff411c4477875211da1c8c391000e080c16f80d30b06001423a84ed094222b4529847f076222a21c8c00524b6127c1c888ad076211da456c3910a7a14fc8e68c428a7313c449a447f9cae44140e1447d91ce237c27888e085bf086400284ed0a7a14ec5f5858f2092074400a8a30830f16bc2d9893a800b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37841658e5c86ef37741bc848506ed0de66ee837911051a8633f87fb0d410c7e18f8f7c98e33bbc1658e54928f251c1ce4c6d8a4a0fb2447c88f075a3ef2491c3b11ca90a4e53d833b157509861308293124517fe7bb85ff1ee9312e7308de505963bf2433cc4b10cd31a676982cb1b6117fe2ff8f668db7201c146822b14561b6a149c2670525317e1018f788d431a8459a4c4b8046317c0c943d187a22dd24a2c9451c712d2e5a583e6928f410c24844eb87ca13aa14bc085052d22468848eb1048a251a0ddc6e1037521de2b190b0852f023443b829711212e6e0638b9a96ab42fc30a929e965f2d545974bf78ac615bc5fb4c2b83fe3a3260dcc4b133130166028c2a8f63306c3d84c679b5238b41658ecc84e709cc1374c5f85ee04d42534c55851242a2628c995057e0ca41384b31a5c2188c06580c716620aea625ca43052e2812624c26f04ea0d3c90e4c458c4619122e1c5c30be21192230c50d08c1310e12290cf1d61171e2e38b790dd92bce4a28af31c71067e0cf874895db014457686ed053d0d261a48a46987318d429d45c98b92171459a4c339756129a60dcc1b1e320e8c7914c1b87560ec478740398072306a602c5b5180a2af2615cc05135521b61b3886c984b3da46af81411bad1c2638491ac984735940a08de0980330044b44bfb84562fea610c6a5028e454260ec2a1121d2c8e59189a296bf00cc5af4c1b806200d46704a5580a63eca49cc48f07d9117e22f8a54830f061c4c685b51271281e5039010981b21742084c07900e0a2a602c5b30b5e26b2600c931052e2522144d1f900a2479c04d828897f707c421e4bbd945621924a2c94505a60b1c6cb49459db20b2c6dc48e1a5f600bc68140af86fa02ba224c5410891231628092b2917f0404968479b8dea1e6a202cbef080910ee0bd843a85c7084c1714345868a231245bc425117d03c631680f0886b1bdc21a4871a3e621c2459c085116520360428bbc8f872fbc406462b97de1f0a190c62b06411a6e37b89448a171a6c45b4137826e238204fc09f0a1522ee1b488ba8f1f10848644697810a1e3a2f6c6970bd92fbe7e882908a7f075429f4beb8a6a45b20ecc1ab03b1092e37c824a97a70d1c61c473386d21cca0b3c42302cd17ee13285fa97a30cec610485f836e217a122c0850489096e10582111cc504c6098825a97870674842873497632ec46ce847b1e29255e884829112ad2f0603980770dc52ec623c84871b452c6658c89a2975f14341f648ab802622aa52fc62314bd2e965d28aba85e726941c589a085e32a5437a8ac0820b0bcc1788104975709bc18e8274974b29041a3896690cb0bc44324ba3869e3fdc0484b9f84d23042198c23104dd096e109825b06612e6e0658192973300cc574d04522664012221c44315d12e461098822892b008c09a8494933b26b44ce899f135e04944cc4b8192ce290419c8a7a96c32d84540cdb51c6a0b2c76a425b845e096c19744ad895a28d2539ca73150115ee2bd84b892af1f8c4ab4b7b80ee09025bac4a1019228c21c8c4c9099e0e4243ac65b1729168692386ff06e2479443a85a110fd02ce05980b103251f5e3eb847696e71c0c43a48c5a55a279a0fbc8c50346016445d81f694bf18840684a0186022792190c3210575094e52f82528d1f0d743478356914b1be495588a48117022c4ea49ed93da13242668a00927b24f470e8def041238e249ec93d041e080473f4b6f819211c24f8c131109d107e20f835c8a7f06fc29f49ed93e2133c4f64b6b96fa2daa12ac49104a92dae53291d1072d26f68518ed8927b39bc1018f0c9267084c0ae815f007621a246cc9bd126523460c0807d02090cf61a2894c865b0cf44a6424f866204c4127832c90cf0d9c082802b0326032c17b44fda5762362151c4fd09f624f20b9c4ff02e5059646882a302ca3e041d48f928547219c1d382a296bf00dc66b4b5d875a40225a6ce711c3e080c78c4b378412083c6f8446988d2176a598c3650325157e7e4855e963b084c43f49239a06248c6a0496d8ac615bc31e48d580f20f941ec40bf81fe00ac05f811a84c33ddc1308e608abf157c46a8a44868b0d0c1a2896c85570aac5224b11945643ca4c1c05706b925ae37c908d2391257e28a862892af173421e423f80ee08fa4a2c6f90de22c42461c96b129a0bf44ab4449889213fc2788982834f10e40d341bb8db2230a042c1bb010a090c94f81bb010a442493541bb8486257c0dd89451661257e58e895f010a0c34014c21b00a200a24a2c06712be021496484cf0c262512598c24319aa3f12014c21b24821b94014495f810a090c0338eb491871734515469f8d3e49da36dc5a5087919a6035915684af257c7fc4255800a0e72054c023015108ce3fd86430ac619a207cd2250579021604280f9204242f4467824881f308cc0428277011a095412190bf219e42a436986db01f206ec29e88070c5e095a436ca2b08ed095e1ab82b31185073e1b482871fce015414f40a3803621b2042c23304ee023412a8243010a42b437f80a304fe0144598835d033a231c4248869007a095a051c5eb046609dc04682430516428405181cf04ad2cc61218051213e2cc41198257803e12f412b4b31a212021247ace2f166e36aa042c243046642fc04d8277011a0da447a81a3166214ac42480849663) (ReplayFast.packedGroup 6 0xecc5d28944867f44248fe8c9701361ddc2558c00813b0cfc04e83790766379a04ed10923fa325c04e82d8867f3da46eb82d31ca50c863d0806300be04441dc830d2092126460f849312420c2c33f8187093e11d40d1835d06b216cc1908a2300c6068c27e83791bce06cc2a4432186b247741b29109067e13f405a8321063a026c14f85390eef343c3bb4539a21202ac6fb885b0eee300429c84c3159d0cfe1fc833f10f91e8608883b9061a41240c381a30f42412441b41638932124c8ee919702c520e609a89f0906f09d456647a1a2120d741ac85b3016a026c60d45b386ca277c05941638926127c90181a3106e058c42743b980ce0ee22bcc9d313ee2a021dcc1870b1a18fc33d84990926127c0d390492212163431f861f0af228bc17c837d00be018c52d83b9123e19e42b48de712fa16cc57f4569930a2c042638afd10722bc21dcc867130a0ee444e89b10b6a46da1dcc3b90891061e24c8493093e068c31b851b030e019c2b4830f196a04044fa83670f4223324fad10900da0a5c466418780ce061a4bec6790b662632433c37913363eb20c3d049221218dc4be81870346146c3198493093e16341878cb50202017c03189c70f42219c18787a100c6068c584910904de13f43bb8bfb016211a24e3c30f221229044e381b710cf0b9c174886701361dda4e3d1091362382c4e485b5161d263657c84c7161d25f624c84930d26176c27183db17b5061e0d1851b0c6e1264249849f08ea0e140c3454987661522156c4cf12f9061e2c681a322120444801805f00ce0c3c65a82db131a061c4cd891f1bc63ea472f8efb18ee27d481d82ac830f061c1bc8de715fe18046b5498d861e06dc17382e910ce026c05883e918922242433c36710cd0ee621185af077219da0c3c187131a133c705498d92fa382a0c3c98d099e26c42da818709e6271a584c08513ed2636584898c92fb4944279897c9ad739946f482cb1e0127ae4f588fe9ad31bd42a64d65921a243c27889149abf08c4138497b804611742bd41079776041a1a4c08513c90cf61a4833c8e2743e44bd8712959b02144e949cd8a6214d429b8acc926f14348b742a3854624dc4e64d4f852a28722a4cdd71f4e394c74985491dd932860ff8e9e879f21fc32b83ce858f3c2c71582c71d95317e06881770235309601181310481301e23c8d7e97d7353c52048fb832223ea4f5c9eb13312f065e0880896e709fc5854a779cfa317c71b496392c60ce453b4b139c6e0b2c76b4223840e088a431ccb110c511a65f78c06826704cc234469b8a821a6a586c70519412b7624e8ba88b8b15cc5b942838b8a0a0a4c8c1b715b92626378867084671b44119436186c22faa452c4cb114925ae267896a9287280c4fc84f9128526165868989132213c44c2495b9ab2051c0a28cdc82bb21a40ae433786860cdc4ad4b0d962613fc2798b0c895712ac6124d599b363c2c0a18d289aaf0af415d80cb20cd0cb651a832d13a50a0e1418f989aa30a644814cb18da232c26a7c19b11fd19360cd864c9a930af409882ba9a3701043734d17825601f2206c75b081a17c41ce44bd80a212f20f9cfcb152207ca670cce1005e00d467f4ce19afa00c467244ab99c212aa128c251157d0ef651a8a3f145a0ef451e428183ce0a02688c1e71065324632f905297eb2fd41874127862e049c7a94759992215bc3ac4d0f8846112267dc22919390c9e1ac8365064d2f6600f8fc322f2052a5b5ccb317b10c9e0c9832708ed205640a8b6a99e74c5448a4cb3a15e32ca315c62b21de3272659ccb31ace158c7ff4cf182f6154a44fc89f057533860a2814719c9333e981907109964442634cc6905a60b1c6c84c9f8286051c6dc42a38546236264ec72105090a06140883292bb257419c90e29627327458946758df219d2054cfed0dce02a4079450fa176143c64f41a1834214840ae906516f533168ab8ff917b129d651d8a75067225825faca2b15f52c8692f8b2104a20a845fa4cb3a15e359c3158e0305092e1e142844c94e71c847f3429d853a0d6228ed0530dca32ca256c51d170d07d61648d7c83b712b453981da83e729940f981f500aa104a256c4ad03b533067df901d094132ee212842311d92c56293917a8d371a6c37a86fb16292226050888895f7333c187439188860e4426684c115f5054e2f682b8829f054c0a78192936f05046b548d991b226da65ac9211ff20c3a659c10309721f5e36887d6956b2ad455d47d78db21b843eb492392462d624aec98b06762572658c6d90dc21b943eb44438722110a656ce371aee050c67b4a019402264a654c97501062472560d32b158124de280893684b30964520469d8df219c2308c61119321a72652ca2b1095016e039805a8d3b184434e4ca18cb61a020fdc1fb11fd325632c8c94993f4cbc46e475d80661d72468c18911a1327627c8b048a7313fc29c4c9b8c6618ec21e4c99845e10f25becd6716f9325e5cd82bc8043127c01049bf82062eec8d181f8936726cc4df84c1136d26ce26184c91365280650089d296fb29b41cb8b7d0b3e0bd2643c5f5190d325632d839c990f029c146469d8d3a10f24abc3d312ad320e152806a9903237c6d24c7d89f2249263dc65b248131e615e901d17e131de05c80bb1de51fee3fd8dc291070b2c76847fb9c860b2c76f43799df2)) (q (ReplayFast.packedGroup 6 0x306c3d88b2f05a20b0c6c98d8b08f236520fbc01f0f6102ce03b80b3022e019c03c81a3221202d404b809b03ee0e1c5cb85651d6208860cf90ea83ef0884059c11100ce01dc88480b30bc221220e5c4cd1489053e0aa8b91029d063e362867283172ec4387407780f2484403b8220813b161c2f3878880ef442403b8369013a019c758409d80ee062c03c81a300ce027408d920d00da1b5c85a87910b3a154c5ee8274813b018c03c9119168e01dc0c586e9031e1b5c3728369034609d419386bb088d01de058806300ee01e40d1809d0206072a04ec6cd0162019c0d18231013a040c4078bbb047d0276058806300ee01e40d1809d0202072e373811a813b02c4031807903461b9c03b80b10462072c20a81a3023603f40c0806700c601e48848b31013a457482b8eb110e207dc5fb86d4813b44240c08641058e0272118c0b100ce4424118810323122cb432f85e106b50cf6033806300be068c5f7833c846301dc05884f7082a09d40d1807900c61b9c08d8101166203f4033805f058e457482b883302c6479c31a862f09aa4704137843d046202fa163d109062e19045d4927d0d6e431422282c68867157c3d8433d817e08a462a4289972a191203bc0792422019c03b81110166045c0d1833d042620e404282890ef208fa144d027022e02c403c9109061e16c414489ed0faa10cc68a8a4f17750a2672f8f750512378a11fd109052e08fa19ecb25067910e688489c286cf12441ce40778872470405881a30222064c27b827504de01dc42780c900ce2e6c42a883906b21aec35883670b922cec5bd4367996a044408b806300be01e40d1910909fa0d9c22189b1147513f688482d506ee424c43386011542271a27bc0672401111e62483ea85f728ec17d8a62883f35ac3008de687a316bc33b43b99b123a642408e8886cf1f74223435b80f2068c42a8b6e867b44246214233846611da190c2fb13a90c5e2b18efe853b13dc4b3407980f2139c031805f00f203b414e91c111250a7e3a180da853b01e41908079022202c402f81a301da018c171806722121a3c076852909f908860338090830b0d1414f4099910638c2048c01f02c901e603c8189012206141098099012e20240d1811a80f3019c9008078813f2f243d8407980f2061413a409da0da0a7203cc1850426027404881a30202046c463805f00c60d9c05f807900410276033902700ce0274081883f112102760c2805f0426027404f806706d22f0462a409f80ce088204ec1850346019c03182130122027408d80fd01fe4b8404291091d62155c04f829d132618dc7fa83170d710a7e19e89d2853b157c14e8c671d860cdc2d8429d93360cb4786428985a60cb20c2c2890122061402f81a30312025c08d91c1101106161448067012202740d1818506d21b9436b86e90316046c19383a10c7640cc6244185834602d414491c100c6017c0c28091013a1b8c40780bf053e0a741ee83d0853f14941e883a0849b23cc2bb41e1849a34641d181e08513061404e829f06ce04040598288853f0a7c031805f030a02440d180b52576025c08d8809132206d420f429f80ce018c0c2809d0346442459580b31d622fbc39980ff113201ec1d0835a851331b41ae4185830a019c5ed90cd0aca06c441c806300be027421788d507420d620d3c2011d1106165ed842f00ce06140c18181013a44242f0883910aa0d541ac8b4104dd02465a38090826f0eac76d4091826e09d404e81370222045c8e0826f012222ec0d3835906ca2eac14480b31271069e1a786bb1089024609b809d04de470408b81a3030606144ef807706b2213c0648090826f069c033811122120a7c1dc82130a92045c185806700c6017c0c1883907ca04dc2478cb5010a27dc44882e70af22d84196413786ce02740d184a1026e2dd22a4c3b900ce0444884829f0426019c11fc839047e22421dcc09d06ba044463680b1077114e64eb8339127d0a368ab828d190e4b0219bc337065913f62f0888a89cf149c42c43f99e8e36a40a18d36858f157c163425b84b6246a1dcc067034644241aa836503260a5c41c4379a39a3fa43319052867f0bf4533432197b62bba163c9a9100226944d68c0519450a7e45d8eb08513018c0d184fd107202ca12ac35d17560d6211fc06723ce41dc14488bb0ada08fa0c3c1871942398a0c3c20d040e37ea09bc06700c6068c22e8bbb1046213c407813500ee32cc68a409d893e126404e8419093e027424c8493030e095403181a30236084c07f8137034e040408180fd00ce442490092e10abe0c8463382c716c20ab44be425b9cc6080474f4255830e163424f809d034e068c08d8101020603f40c5818100ce018c02f910924024b842af825b0d6e1ac414f82550642319c53f84450cf23202190c99b123e3d0a12dc0fd02024b8431f861f02c5061e24f809d00ce069c0d1811b020203f40c08499092618dc900905725c2139c0c3832f03b609d40428993067e096c7854187a0ae018c0b1c18106ba0d6419981b5045a03fa04ec09d030e126424f81a300be018c033888b07f221e204ec1870932127c0d183b9061a18c41858c1f02221e84190821302c602720fac3ab1eb10276824809d016209d4042834503ea0cfe4a0894283eb30dc6db8c9716250276884809d067e2d841bc8c691c2607d471943799a1e) (ReplayFast.packedGroup 6 0x2d141f3411f81c20d9461d81db03ae03840df8bed19a2161437486d70c1a0da41b2921d19162d3c0378085027a449408f872308ea3f8c1548fd903420fbc1f3823d80be10fa0dfc21d037e09e404280e106d209c44e8423b80c2019401541eb8b1200cc7dd874f0e361d2c7f081eb056903860eb8085169e03845ee8cc704762ecc19980f5090601b211dcbdd198e00cc04281bf2252334411e82690b0a2fb411d87611fc21ca43d188110b560e0428085d88b37017c2cd40e1837e075c4198bb30d2e1d4c39b8b8d169e02141b291fd181e02e416580e106b21aec5e78cc681c3075c019813d0fc20382419c1d7169e00cc04281bf06ca33541348cd117da161411d87611fc21ca4408895524262f5a414c145127d07ae800829903d515ee658857a8d83124c3604145828a36ec67781471bd1209e29291469047329c06d481b898a28820a2c81b028a05046b6481b9a8e050c7bd4815902a05140a18d44902b26dc7bc471987da0fac21687189003287c4d7829512291f860eb848700d91afe4dc8126831f1afc0c747dd807e15aa3ebc01d002a01a23eacbf11ff20af22f3c2130bcd02762c3809c8f431614802428d814e0a323c8c01512f5117e2b7845e8eef22445aa452981fa14a2151c37d0545015602a8b728c9b017c32646db97de1b6a308c2130c21093e1b2824e8197032c628445f8ace117a277c4ef15691d368fc8aec84cf099c6104743834a45820aec213033a057238ec0ed0e691c4e88482910dfe18cc17045f1810a111a2cfc95b1ab234d40a08da68ae712e425b859f0735069e0d38e448a37086c034440ba4de0e1a050c5f10e3a103c050860f0899028630785f10eb6028420583950e3a103c1c485a30b3e15cc0bd856f0ac6190c4f7856f0ac618fc28d8c2f0e251cce74d88fc8ae705ec2b9856f061a086c5ca87e521e91c4e984930320e21df42cd87128e2f415c8ae85cc8e1f099407a46e387f63fa2246cb2d091a47aa04ec06f0f1224ec2de826503b213e404e46d59022206c7f187551fba4972366c27719891ae601f80688d230f745484153a03a227c87e81528d1f086c29f931c8ce734bc0a18da08893112455645fb89fe31f22fbc97b0db21b842e68cb08a9728945734549861a190223dc5ef0a91110e4b4931711b90ee602f930326121314838437586e20da41a8c05f08990cce08b879085070dc422641d5837e075410d423da4723342100c36502ee060c0968d1a83db07b4652411f8066047a0c4c44317f90556100820f077101ce0aa867300e504ee22182d10586362c23c8d9280e706740aa877900e6415c08d81890276013c8ae812d06ca017c1b5835119aa45dc1548731047a152c98e8724847b004c0328375047904ee09685fa80e717dc3478155022204ec09683650cfa19fc1da80730666344c23d407380e60a0a2fbc155022217dc09d468f8c460c340ce81550ef2017c0cf82bc88f70c340aa847b0ce706743a44155822e055224ad00500de25620aac0ed01ca04b41b2819d02aa19cc03a8495214a19741598d63051112561b2812d033a0394339868f20ae414424a468f833a0d9409680e50ce605540398b328ce7017c148862482ab04b40aa867320ae3efc197467381d603940968365033a017c14886df118e016439088891616415c8d746638aae46b22fdcb31066517de1a691f488e32cdc5a643e587ca11c22f3c8d720cd178602f819f08e117268a088268b673fa40b245b18fae12d22cec17b0312046a1a4c0850692133c4f0459ba0e243ec85d457991a206ec17a457780be26e22b5c05100d1156e3c485fb0e9a156c91745538dfe42fa0b0d1470c860584310857a89b328d426c8a3e8a931a448814539842a09d2294c0e50e2d0bee17d89a283470d4c0d1452386a6413485a81a289fb18bc170428d851a2a420ecc031177e0762141d19b050611da27bc03b023511ee02f90be84b7246c4bc825a888f057c05a893e8887110c2438c068887390423d8d78887340748ee919686b7091458d41b383aa06fc0d98c38867b0de4596416b906a1f6c3d7816a866f1aec60f432d834a22d2119c6410d6208ca193c7e121010b1e2158c6285730ae437d89ce8573272437b89ca854700e45af429d89922f4214bc26f04ea08b41ac423f85462362118c01b002601a602f80688443141c22c88810aa61b648ea41e388ee0ba441441d980623eea0d1c52b02bd067e00a801d00d106361ca8862829f299440a40b5816a27f461140b59b6a35040a18f728167259414e409b8b3617da04bc6071f6101e619b8539065901de02481d880cf2e7c1ae40638b2e078a02fc07900ee017c0318067216a045c036920d0f221904291859c80c7017c033806d00f2442490881d700c6121c1d88b8c80c70da4591405f80c6017c03b8079034602cc04b810f01ca053c49988cd029a15cc2b58b29031a0e1c0b24097812e02cc0d180b500ce10e204bc0770166068c05a809b012e017c03182e300ce01e41a9920105520882059c05f00ee01e40d180b101661b8c16b814d126502ce059807700f20e1c1f0856b15ae2332059c05f034601dc03182e30162019c03c910901660a5c424888b118e1aec3989077112102ce02f81a300ee018c17180b10166019c03c9109033e0d4c08d80fd0206040415c833d24021cc48358bc91646))) (q (q (ReplayFast.packedGroup 6 0x14cc29a8531139a0f2457844318e5e142c21886390792273231cc4370e5d142e39784370a6214dc397842d092e1d442998ad323ba2a142858ff914e2442414886391962344c3f046398a6e14c431c863b14962b640928ada886314dc29985350a622bc42188aca8ea30f74397474786823f1a397c2030ed60ec43974503874a080e1e08203242e140c3bd92110a6614c423a849909261da43f687468a07485c1f083db0a06484461484750f961edc3a88b928f9714cc2988c8916ee1fb463f47b7878616f43dacfe30ee320444064751999a22046494593990a09946614503a42e33245c78c8d19a622041328475172e2ed2233c085178d080e62d820318c1082636787e08407082423a87b518ae1dc41e085330a62080c3e687ef0a06050c5b68497189e314c5f383ab17f2310466088930e4e119c08b884a84071dc41e085370ea21edc7ec8c470b262e743c482031796314c39383ab1881164e1e088170afe1ed462b858f010a180480085d717be1a946168269197d1416042876684131ed462b83c118a60eac620820918c22d1c5ce877114aa1f2c1fd87270dc640545e5856f04061e243a987f10a0a30b432186450d6220e2104cc53075631043b883c10a6e305c33788910fd21fac7f1871118c215fc7ec8c470e4e1b8c5e5859304122fca448cc53075631043da8c570ee20f046308505185a224c37188910d621adc24848938f6a0faa448c7710e621b8a3dacc61078214dc4488c471fb216f47f188110f6922461ee87708f97099462347b5901a316a132c5371fb23f8c40887bb0eaa1cac2c382650f12263c15090048ecf0f0c7f78bc68a0b14cc29881470d4a14121e0c3c1163e224c90b8b3881ef186405e80f687830f044498b388783224423a84931686486c3e587b50ece2cfc1e08b568ecf0f6c3b34891969248444488b3891272d24448c3b116a1222e62e83c0910714dc29889cd08b22b1a2a5d0af0a95220603785370a66482c2998531244521f61e190071899219e4d4829514311dce7ec8fd70f4113768299189034a1c1460f84dd18c51b763448a78872f0b4436e4005800a0e5c3b9812d20851b7601a86dc8e43017c14887210452219a43ccdbd0756371a09dc18b031204ec16188df1b2921ae02f829100ca01842c4486781fe064a002c0050731105e02f841690b7229c92044f78206067427b858890b3161c86c8fba90ab1c0484e431982420c62238c93f032e23ba0d3cb4d08e2069a036c06d15e901d6036807480b701b402d423380da08ca2d8c06d0b61078e03681e286cf01b41b3484f80da2f02054c06d0151212603689468d4301b4350484780da2dd205fc06d017d20fe0368b3c907301b459a42b780da0ada26ec06d09b901660368058800b01b4002449180da124241bc06d10d520ce0368846904b01b459942d780da0b5a3b9c06d0ee51c9603687248dcf01b4373480f80da203a064c06d0191189603686248ba701b42e9453b80da14ea23bc06d08ed064e03681928fc3467c22c88248f8f0b0c1688d971b160e946c647a385860b446cb477785860b446c541338046451c321813307b11d86036805b04811ba665d88eb084e2722372cd5721291b5e02f8eb48ceb0c2c32e92410ce91a6601d82ae8d2f0d7403983568ceb017c85f91491d6918ae1e48a908bb30c2c39645c98026008c222458580261612070c34d01c116ae036805b017d1626036819d15c116160118cfa8a5f06943f244459a2221c2108c101001d041600a82b10209081e1ef8d54840b00fc2bb41ff80da00f402f8291033a06bc087880b00b609c20d7c05f05222f0a0c3c05f13d5011e0fe801f040e08145a38211176e011c1d18aa4808f01b41028b47007e16347ea8499030e11d40fe8069009a011c08c805f0e4a30a40cf801f040e08445db81170eee0e9c6fb83db13be298453584a700de11140ff80311cda06bc74c444580de361470c8e5b005e06ba108cc2b1c9508160fe84452092084410281fd03ed08460fe8207003e39e47448e8d07462762103c207041a08440fe801f0a5e081c10681fd1bf23a2c1d290491d0d14be1d583b11be639cc7e08e82878f0674171438185b64b821bac1b5005608b47e943718c4618fc3f191f082fb44a41b8826902fa3d3a1b8ceaf1a963e245728f8704be3a121b4c05f217505f685a83350426086430786051e2605f42978edc82fb2b9485a8219225201042c78623206a05f47df43659b720d946d88dbb0c0215fc042832b1b5a0f6c1f08daf19be16f4802806f10223f8c1e38c2914a10d961d98db486673f843ab8222865736e41d88db4856b084c21e82410d323092154c7c711ed0a0e66f8cf705a234a20eec2cd05820b3c6b941d7844e18aa0eac05f163106fe02f89088343017c888417d845e08b45de40e1844e0cac0c185c880db017c1b4828301c2068402f8369061a01b41b8911e81c3068402f80e10dae05f4372836906ea0c34036837120e227bc2679053240a4c0a0d0c05f06d20a0c0ea80e103420dc40eb8b9700be0da436b86e5111a1a0498181bf20e1075e186805f06d241c40708b9700be0da436b888d260606fe267806c83434124070411f8ca219d2070c0e103ae0ec403640e183ae03840df8bed169e0da41b2921d1916021437486d719a218342c2811f0d46077460c83ef00be) (ReplayFast.packedGroup 6 0x14dc2998a8e8107080c04180f7091232da07bc08302162e12041c10b0406121c2418b8880670adc00b85090066005c39785370a6610ac56240338066005c39785370a6610ac29089708067005c39786c70a6e14cc0b781690d8600cc35d842b15aa2f4c52440338216080c0198b8507622e3a019c203078205042438c34802f042c3978203078214dc2998531029203dc5698981002e0dfc23a842f124a020c0198147095214b4351814f02822ddc60c8b92829f14dc61f8c191861051e15b803381ee14cc2988203002e05244c0872f07820f740198143090e32da019c0f70a6614c4101872f021614dc56983fb16e20e945c740178a6614c407b8149130214dc569810b0e5e0f0400b83fb0066050c5b88503171d005e00b814e80671cbc29985310a6e03dc56983fb04060f7463983a3196d005e2998531029203dc4c083c10282050c571820306fa1b1c36181470742005c58390b3103d005e2998531029203dc4c0853715a61cbc1e082030066005c36586c3085e10b44928b0301060a84304829913f203d44458a27174e30c413490ae828f080c1e08581076221f464240f78e5e0f04363853702de1b0c29880f709da0f742868513028e43f41108265158e2bac0a78a87085e10b40a0891d0d5620ec3c6831b043a152a132c0f70e5e0f7408583c104ca2ddc5c983c30b7a3f8c408880d171d09960a382030902121c6554221828e03dc289850d0e5e0f740a483c1040600cc29b853112e625d44c58221085a261c2e883e30ece120463f414781ee144c286872f07ba052410185370a62051c4b98975131610b41b68986828f188407b85130a1a1cbc1ee84ed02920f041018033002e1b2c36386c30a62051c4418aeb085e10b448e8ca915ce0a8407a814f02821aac420882104ca222c43e85810c1109966188b53174d053e08583c1040600cc5bb888b1725051e07b86210a26143439783dd02160f040a38b771726099487a8b5a828f080c24380f70c42144c286872f07ba43d404281470b260f020a3c3c1040614dc5d38bb90ee618045da40f789ba44242fc814902161cbc10183c10a6e14cc29a8531085a25cc48b80830862053c07b87f30eba1e742ae87c9089e2dfc0a18cae81ef053c29b853102921374397842d12e60f048848917010610c40a385f90216080c363816f02d21b0c07b8adb1f8e14042408cae81ef477429b85310d46175c52589c11022035c5b287c901ee2dfa0a7c20306fa137429b872f085a14c40a489730782442448b808313d2051c4e6810b11060f5426f8adb0dfe0d3c5258ff7150a035c5b290ad171e0a9c2818a7116e2199c08692eb029d137e29b8531029225cc363816f02d21b0c26f44dd80be13720a3c10b078205040a38b888863042c21883c089bb1cbc15b83c9087d10c65c9814319990ade101837d07d505260a4872f085a04f410185330a620adc1ee85150a56149c5818b0715c60db61f184870782080c0198cc306da32121f1c10b0782080c0198b7717260db62e88766856f1cbc0a4842f085a042c101837d0a6614c456b83eb07fe0f245818925054221ac4e242218216080c5c98487198505260a485330a6214dc569810b0e5e0f7431441498a6614c429b8ad304060df428a83ea821710c41f182210e5e14c41b6862120de031426e90f509c210bc2168291056e042c1ae8c3306ba0d6434f82272605042e1f1836d0c4210c483784e10e5e10bc14882b702161a647f5410b87c60db4085820306fa0fac270872f0c4210c48378221085e0a4415b84dd0a62052497383c1040600cc2828c30856f031409782b689c31374110810b04060df429b853115b60fac2988431044214dc56383e30d8e05bc0b486c30a2a25cc26fcbd3149513761f1810b04060df428983ea856f0adc075888886db042c101837d07d60f8c08590fd0862088439783c1040600cc29b85310a2614540a4897510e625cc4c5842d130e1414101837f07c6042c87e918306da31fc6498c0301ee18642e787cf0e8a169c646414987c6144c27684310442042c069872f07821b1c29b816f02d21b0c29884dd02921cec39f878d10861aac56d8a89085e0c6c497821d0106280c289826f04e243d42f68bc489bb0f8c28a8513044214c44ae8a3704420f8c28a85310a2625741a08a5c8863042c01043e38216008411085330a622b8c11085310a6614d45788be512422c1408583c11ff23efc2668c851956302c1e18fdb01ed088629b85330a6a0694218822117ca2b2c49090530da222d444686408443042c26e81a507c61884837822109be19021f1c10b09ba10c4069850921fa015c8da84e307c61b6482944dd893a125c3538742886310ac39742218cb61372085c72f021610ac11043e38d8e14dc0b781690d8614d4561896f15a21d1c5414221821608843a885370a6a10c41f191eb151910c602b8fec87c7307c18b839a82171cbc1f1805f087e10c429985310a6e2b4c1108ac70a161b1c0b781690d86292c3498adb0c821cc45e9810b201a25cc27082b68d271bfc34984910dc510c628583e30a62088429b8ac70a6e14c42b88ad9099a31bc2818cbc87c70f8c1e48be487c71cbc1fd8b2d0a15088639784970ed208841fd8b2c84431cbc24b84310ed208f41f1888c8413088436882088ed3142c31cc72f0a6e14d42158a8c8a17)) (q (ReplayFast.packedGroup 6 0x30a42c6921108ea0f6c43d83c3006a06dc2c38087040a07f4949874f0e36071416582d303b23b14783801d0c4628bc3ea915722e507662c3809d086240120dbcd391e5a3cfc7a480bb07a9021e1f08c29242211d41ed83c3010e34d46968d311a6634ac26984a508a22044083cb671a6d021e1f08c29242211d41ed83c30b0e21ec11c808713763c9435981d8810f0f84614858d242211d41ed83c3047221ec0e282d3059600bc2c380bb086e10e41308f271e3a3b1478384a5036e00745178107053e021c4aa80ab1d46332c18e819f01fa47ec1b883f103ca4c2214fc02f053d10e679481d9041a3d1a21bc239059604f42cf81431d96007412a41c5847200bc2c381c50ea629344f989ba87870f0c71344318c023d1a1f1c02f178d0f6601783d5828609821e1c239017621ec7158cf511ce388c017826087431f74023423999ba0f0c1d082391b410f4e02f8290874310541d041ed80be0a442b1856d03d90f0e6ce8da90762369211ccda91b560f6c1f08d9f1b4e16f440688111fc608e46148da2878315ac02343a19b5236841d98da48497017c12542ff81461ae2125c24b048a47c485f424b810a27941e0808511de015c4f0819b13260e8420a85b504960bfc1c489d5177627740a78ca2878302141d090bf078210dc4f043c187421054042893f08e227944c985b504960e240a791ed194619243b243a18c1e42fa1cfc4231f410e5e33e82030c5e18d440343858d5e1ad423b43778c761c4a1afc17706bd0db6433890e864311bc536901c85db010487a814701e50bae02f86e885d31a4421f42e18db2196c1b342bd809a104a063c275018d0aae231863e8397072c15542b18562130c1b642bb803a28ba15bc1130b550ac61b684c715710aa6042827502be20a2130c4550e462f1a124c47d0bf624a4279892e84670ffc86e41e394be18fa0f0ca4512a613144a841cd9a9e26b20ddd0bf089a089c136417b933224c419c899e8267008c1588240818f0984223401d80be05ec00e80c7069e19d2063c0c7036e188c0bd86350d6e1ac400e86ed10ba1aec31b813307d500760bd86350d761ac431b8623057a00547ea91fb069e074c35b801d203a3fcc4828367063a10e47df814703760ddc0f089da8377008c8c9883905521ec20bdc6bb0d6e188c0bd82bd0872008c0dd8643228e16341f590b910a2041c11941bb82f61aec0e68cc082f71aec35b824902f6080c17482ed05d606ec31d858d0b1e078c0a385c10d320adc84e8390856f11bc01282a9965e353404a8dcb05a2050c4a7861b127d078e31186bb049206ec31d858f0b1a15f40bd820305da0ba435b86b104860d3c8c182bf016e00741b3811b034a0e440128b2f1a9a02546e58143072d06ee0dd81cd80be031a0ddc17b040606dc35d86230c864b9418e81bb05621adc35881cd036e21b4032806112fd073635d86230c864b9418e82b702f6080c17582ed05d207342e081e30f6105ee124862300be031c0bd8643056e09120bdc0c70c46265435d863b08de176c0bd8623057e008c15483ea856f0d3c8c18ba2839b163c0e690b520922e8a124c66704063fe40bd8ff683c707840a741338d761adc31182bf138204ca0bdc34f0489031e311824905760c8410180c705d61adc35881e3057e007400a851b0b1a06dc7e98269056e06ea063c6b70c46092415d86b10b1a0c84101866505d61bb432181e31fee3fe417082bf018e007400a9183028e0e7c1c7811b087e24640bd83550db6146c13489ef06ff3e8c7488eb91f4a097c6ae436d954e133c555432185c2188c12482bf00461aec4e08320863738a47a08f451a66027479342e18c46163435b81b705c1092612486230b1a06dc3f1913084930c6c00a858d04923f52146c6731e6509261b682030d760c6c06780c7003a0d3c7ef831d0b1a06dc31b828d230a06dc1f48385049227dc1bf438599620f2c2b9437f9d76278a146c015065a0f6c21f85f7051a3ad21b6c623132a1aec18d80cf0bb6008c190c58d036e21745bc832107d10c6e1bf86230b1a06dc1b6885d06420c6a1b6c31b0c460af418e858d036e0db21bfc31b0c460af418e858d036e1f8c1b6c20307b606ea18dc6230b1a1adc0db88a10d76188c15e83e906360d3c2c6899506da0aa42ed86750d810db631182bd069e0c742c686b70d6206dc376820310da451c175838511523ad218dc58d0c461aec35b86b1036e0c6c29f82eb087a080c23f885d06420db218dc34f0d6e1ac418d84910cca09142d2431b8c46163435d81b7087a0c6c1b6c3d307d10c6e0db86230d62163418e831b087a0f4c2e6885d06430cb421f431b92ae10f2099c02307b2171c2b28132856f06dc1e58a2a8553188c0db885116f2163442e426581da0e420a4d10905221f8a046c277011a201a0a3c1470291005e00b91f68443005c40242038d6e1ac423b414d879610fa0a3c52b02de080c0a6852b01ca067402f8291028e20cc03a83ea840703ac295806102b907e61548425084e27fa0b7cad7033a05640c1886a82d303ac2c4414f9402274c33a83211325016602c81f88293148c02f90bf0aa622ca0a3d2170c164842085c085127d03de2b9839881071c0c31a9109052213f2019c66916d5005e019872f07ba005c041872f0a6e10ac07b810b04122a2a085c639002d03de39780170856) (ReplayFast.packedGroup 6 0x2d402f89191416490205ad2110012124c1bc80da8093484424f80092422012424983788093167401f80490b1a48442498499020e11d40718069009e014449e80b50d5a19e2071d211009216342498499020e11d40fe80b502ba021c1ed80e3078502d61b28f771c6a00947b780b50d1a0512071c66f0092484402f80e3255e1264249858d02ba0d7c1ed84e504ea05d444d8ebc82eb27dc82d82ad041d0576004840b01b6183c16c4107842612d413285b0809301240048c2906f1012602f804907c20f6c1b2800924220214083815d1eea3ddc05a8d411ec215fc300802f092905760ae843f091a27ba0aec89b23ca4624158410795ca18541458175087d012602480db9ed607d47b3404980124844307926f05b1002608383e100123de4004810707c201241ed8267085e10b41f792110426036c5728f7d1a8a3d948bc8fd9010a3ad43dd82710e56213c1b28c9f07c5036e01f806903fa0f0a004c03f020e0f8402483db04ce05741f781ab0012036c0428275127e050c90b8364828b0b4451440dba422041c1ed83e1085a10ac0248267085e00fc1f781ab00120e0c6a3815d04260214300827513fe24fc75a84f3152245e44fd85a309d1002601f8049020e0f6c133806903fa10bc21683e107de2b947e09179028a15fc06d8d291a7634342de86010b2e2034408881321761d5c7f18711078a16dc00482fd00c5051601f815d2422084c75a8271109e051422140db820e00fc02483db04ce2b941f783e10356057421692110426036c73d860104be3aa44278365028625a206dc3ef01b506ae7bd8d431ec6036e2de87b51fb1012608383ef2422084c37086d308020ff42f4836f075221741f0842b0c2e117c319831f15ca3f043408049162a0f347bd8d431eba3d8c73e857f0b2a16f47ec81ab0f7101269088f7d1a8a3d947bc8f5f1cfe3f642cc80490f661e9c1c984a3242e036c7ba92af193e07821e6c4490b5e26121e1cf7d1a8a3d947bc809d1c710ea61c19210863f09d41224265a26a3022083c2651f82084c2c8803f242212641f483cd15ca0f2c5de83c90372485c08392af24de183c5b49179063e112431b859a863f3dcc7b483b31ef10996908838304c907e602f81f884cb00fc18d83c907be4844109831f040a01a445c804f00a21b4c2f4907910ba170c22d854f07860ea495782650a2d0f0e7b98a770cf10ea622485690bfd0e962c3855a863f0c6c1ef921104260c7c199c06103a10c7e1b2815f010a09d408580c7127e0ecc40a431ba42212641f4410b82be12ac08542eda2ba1352141c30d0409083e7b983ab1eb9038e6a28d2919ee083c2c19217242230a41b2828308ea038c69f42bd86ca3b0c16882c51c1d0a7e8dc831e84cf014c15e4253887e0f34209409986ca2bcc5b083b1013107fe052859c83ef031431082ec83a301d4404413f82023fca06dc0db027e3c3416882c5137a38e209fc2c9059e0b4c76690a31c59036e11c8365059a0b046c290a31b2d02ae326845712cd02860128a9716ba0ecc78c4025804a02ac05080db00a204fc0e886b903fa0a7a0e8c0250156036c09f8e2901423c5c7a18f45010a281c8e983a500323c843a787270e361e84793413f807a296206dc0db0156086c12540db8156009465f40a18142402c78b40ab80be04fc78b900b015638a409f8f171e8a090c50380190e9e1c6c0e88f4301b62d9c18d41d183a202ac10d41d183ee04fe05580a1053e07f425e82528143183c05040db9e8602ac79083a91e620a7c3d840ab8156074480580a11e2d02ae69991d31e863d142bf81d1048604fc75282691e12036c05582671e820f841ee8f1717323c9a09fc57f004a40044088333027e39d20e8c03d004a074430791e52482283c89881410f6210b402988770735050690b808681b700f401281d104d23c2469981b1048601840ff92dd044e0dd446b850f016e1a8c83685d7019e030c40c8239010e1cdc01781410316036a050cd331e863cc40128607015a028402f88ed219a281a050c1fd248e017c798803f004a02843138fd481430fbc7988f430c0e34cc056808511ee00fc0128fd507523c84029840b12560f0c793840f0142156447e8bc91c52063446783d70e1a20241348106878700fc1e683c907be1c74493844b1e810ee601d80f286e3318c48c431b8e4e3c9a14fc3e107b60c6a147c62b087d09861479139162d08262838208844709d412540f7880603da0ecc69b0a99074e1dc80b4838b1ca439b81431045034602d8a72802b0054068852911ae0d620dbc03d04e9041e0438107172e4abc385859f0c1e4a044b44107810a08e47128cf51c3a09d40a08245127e057c29091f507be017c3ad88f0810f08e41f09211185211d41ed8087020e00bc0e28085036d0716614803f047207147928f291e56021405d81430c02074c40685d710061a945b18f0683a700bc91441c5847200bc614803f0b7a07147a380850afe18044068ae9102220640558fe10eae1ca44678bc71cee167c11181d304d23a9a0e2c5bd005e050c0e281d90176491413041d9901a3cf20e2c8190e52119a083cd351a5a34e46988d331a6e16f4269880d10223f8c2288c8f094612941f791cd1a55021e1ed921108ea30a41f0823910f60f0c01a81b70b0e021c10281fd25261d3c38d81c5020e34b20e2c23907c2)))) (q (q (q (ReplayFast.packedGroup 6 0x16440228fd515ca164486683e30926126424f8fdf200601140d8805f00c20d7c2ce8aef0c1e074c20290570c6e248452d809704d2143c00440978c1e0cf4124809726064c2426184250e650cf6519837e83a7164424f90030b3a2b941af8fdf15de0f9431984690c1e017c1f18493093206c41f4833d03a609c435883f083a709a40e9844287e306c42c88493219a12647ef9003093e0d7c57783e507d20cf457286330c1e01841f182710d6e0fc219ec33d079614721f8c05f0b22400c0d8836707522464158837e87cb1644517863f0c3e0f821f1c4992476153c2a884ad230a1b3c0bb90a307c3070c033832e87b312841f584590b9642e21ebc6e30ada42e21eac35903b6049a0e1c35903850f3e5068d5114f90f3629383c487031074717434b85a20b0c6cc433f822600ec08b805f052201d41ff80be8643218429d430992620a5446e4031806226d2182c0bb07b10c0e51f833f15650b8e02d826e85b707a48bc41c383b6002207bc05306cd0376351864081b303940ce806100ca0b8a031c6530b3212ba006cfed0dce03cc06280f68017002c01b873901b2003406e84870eaa1cac900808518ca4494681400b8eaa07f40e180370e72036405b800b01ba120424383cd17c61e5c3c5871f060a397c72c8e1706064b8444b82db00c637e2181c75503fa070c39c80dd090e00dc5f1871f0f161e5c1e6848101b2002c05b83051c2e3964012901d05b60c0a182c1fd08ea086410a8309060a3bcc74b838100c50c1604280250b1e18841908ef916a63b541a583050d4619ac31e43098b1e3bec7d483b90c4641ac32192e1061221d21e6c48901b90f16072816e878742a48bc8287050a10fc3698cf08773163c62243b58d762cc40b143a983fe30321b5c0e507710d5e2f785f308c907be008801b03de2192185c6d124290a6e2ef86fb18d508ce01d815181ca0aba095c57505660902094c601010a278a075c19301920f92074c03b021e0ada066c073028e0d5a02cc0e500ae033419a8a4101d21f9c3ca805900e629ec075895f155d03ae812918f054a4294534405980b2039420c8057157203a43ef883b019a0cd4276852b15764184343812881d3015c119805701d22a7409584ed01d601cc53d8129106244b45538441124103ae095851500ae2ae4066812b09da290402c80e9153a0cd4557815114f6015c07580cc82a31a1c830883b0f1a0494418902514d2320c553412b80ae03a454e86a301ca06740ac8629023a04b455784ef0dba135c53d883108822a9c490864082531454557405980ae03a4072819d1482051c02c81590c5204a40968a7b15760be4320830b025629a202cc057028e03a4066819d02a21904398830b061a26a402c804682572abc5f4829a81d70d3407340e98a4e015c1198057033a03940ac812d14f603ac55c84e714821a8c0928c0914d20c1c095819d01ca056409680e9094e060c314805f0522211c25e858d17e904ae02b84e7033a03940ac812d14f603ac55c8a41024a29a418386a3181218a40958bbb196a30a489340eb80ae139c52082f901ca06743bc8073028e0c345348a7b157626a41b58629155e1db40758aa686d7015c0a38abb00e629ec0ce80e50ef229a4288848f155e0a6e490876d154d0a4e0728418819b015c520814700ae2c5454e80e5076a04bc0ce80cd21560a4c1b2836b00122fa42538b4705362d82119c147157507d69918a4281db13148d9908b103503ae426804681cb07d4076826f01da07d407280eb033a08cc80f872084670ea490b823310890ea6076871503e903b607690b485eb157c012423383ea0d3413881f5025a03940ce805f052208b431241f5849603b608b80ec82d307d417a40ed846645748f880ed00ae017c1488061021e4844405816900ea23041f3439387f60faa119c0ed028e19020aec6fd02b902c60588232854719643404039854600e2082c0230209009e013879083ef125c0fb41ed860e07b2014c4b300510dbe57f898c86ab24d447d432b97de22120dac1b5109d0c7e8bc844c84930924213844885c31f1c59742ad80be2e0a154c357028e0d52133c48f17d1099616882cd0655083e2128ab683eb423c330903483c3282450282fd143906ae2f5913104e5057631a83ce828b017c60a414384de092a001c5630ade19641444001835607d415180390002050c614921109320514001802f1a0a05740f083db19fa16f426987b5238907860fa81e10285000e0fa814302ba07840fa8143054600e490884991b06335c23a8c29028a000c1ed8d7b0b7a11543b841f5806a00c41518039000233b4614921119ce126467581f507b633bc67184d323de47120fac035006233b40f0c3b319c106ae97d803511c105d60c2835d00110576684802f1b0d05166bf802f1a01050e6c2802f1a0d00e601c8cf9005e35e2085c05f1d7903be02f824b01de0c3475e40ef80be3a5402f80e7010a23bc0cd89e30852092c18388e513a9039e04289e081a32fbc077880901ce0342083c8272269038e37e82e10365036e37b89e2816b02144f340498de2413c3554009a422126424f815f06ca00247e0822304ea02142f881fd127e0aa440a8cad0b0e4a4c3a7871b06ca2d9c1d9810b07b634ec0a18f628013017c02492110932307c0048049016a216c21f40b5a422002402484992476) (ReplayFast.packedGroup 6 0x17c1488003008312740e883ea8007485c894811704e201ec0018b950b5a049a001c04101ca00f407980c120da42d4894858f022e017c148807b172a000c31785a10cae41fc23d8443079e0ce485d407b81ca00f407980c10046010485a92170b1e044c572805f05220e3418b816100f62f248bc8165116a10fa014c0290c82123c061402998521884109802919aa48042c790f518f6123c22e823b0172357c0c6402984ea00a433a80b68053017c0128085029e00a433a901d03863a52061d2fd018e014c97e80b700d6095c1a481b710be09b205cc05f087e0fb205bc0b71ace086c11140b7a03a02dc61480b90c82123c32540b98962407405b81c3185202e431d80c3070a1abc35a8a550bea1a3c04840c390aa072a05cc2130c42407405b83950c8610f422e822304364c7411d823716d502de43a90571852188405b8cd515ca00f42c790f5091e11741af832b065e211413840b798f6017c0e1825e8167125c062404180820542052c1290015026e884836c812b163431f408fa0f6448203dd1470c8241b412040718166215a037c01d049900de18d83e6801700dc1b28d451efa002c71c80091eaa09d412581fd0e1e121c7ba400b80162d1c7864037812a002e0388365001600247aa82651c72163c1628ed91efa0be409a8213007a2b9466a8d4504e200dc1ee807b0b9620545de83f5019900de6a2800b00123d5403882651c720d9466a824315ca011c73f8f7d006e3dd424387ff0f3e1c6c3d2872b0f3a3f8c3ab8f6507d601bc7ec92490626411427691c50c060a6434386ab21964a6c421400b80123d5403883651eea121c005809b1c71002e2c78d4500e20d947be80091eaa00dc7ba84870ffe1e9439c80df01723b6405b808f1ee218b415f8311001604d40e088151d560f74247826706521a146224071801200ec06182f90276085473f81fd00123d5409a810f024e02942e08f7900e2034476c413b83fa00247aa8135042638e46a28f7d053e07ac10d81271d5601440878d6708060ada09ac009111e3daa062c0c506d5030e02f86be80e304d410f80c3008203940798475111e01c47b541359c7202141198475093603d47aa40719eaa049c01d805307ba26440878f650226016c6a28eab00e21fcc7be407180e21e72052c0531eea120c01d80e5022e084c09d8ed91f7e460c157899116fa04d40e881b5014a01f209dc1171e1a00ec2bb810f05be38e410a8e7f0b82034616e805f022e00ec02980870226039452a810f001a03443be40cda03a3dc204ac1171e1901c67f18fe1010a06b4038827907de359c73f40558c1e10b48f28d13082a021c032806100e643c4884829123121ec402a8ae50392212c1ea8ac104b2235c0eb82b1118609ec27f8347012a033409383dd02a6019a02ac0870f6247948c4860f085a1054032806100e643c48848291043609d41378b2f00aa03a414b827307aa095401582b1020a1f1c13d40e9852203a2066cac104b2230c13d91e30605021e307842d0f2644c47f483fb10ed01ce043807300c24424148806510d202140ce80e50276055c066914b037904ee03980e5079a068c8f292410c81021e307819d01ca10b404388ad2399021e07280870f6101ce14983fd033a0394039914b0abd01ce1fe84010a4e1454884819f07f615c4236817f00e6039490084a7214a04ec17d44018966061a1fed109115603940ce90f105220d7c2ce811b004a1cd42e984f722ee2b5c01f83910a561454381807310921ec21fdc5ad24810fc60438044856f00ec15b43e9a3ca1a0215dc58d0575012e0258d6107623572141c03d1371026e0428ade8097352c0228cff0136339414183e900950a0e67f8d611a96163404d8ce51aba0b4416582d31a5e348c69e82bb07560a0c6a9404b9a96026c67286eb00950fa605d8d5b1852352a025c17d010a012a1b8c68911610c7e380842b0a9d0b260728628857b011c1058ae5165d07761488ca483870af40a1c1dd04720b4c1648e0c8087188c3178066800b485c02f804f061a05fc60f8005087e010c85283db03e60c7a002c04f061a017c22681c3009e0c348248043214a05fc60f837d00be0a443848371182a092c0be81431356089c33f83971546382c932835907ca48fc49089b307560b2c577812f000a3b920e1c04f061a41241114163872e09ca027d21702fe017c02182910236167420c804f007e02fc88c863720ae05d40e181631825010e1f4804301ca0abc24f83e987d21de459843e987d20c342ce43e980be060c01f872487cb31c46ec43e3869a16a21b8c41506e10c964918e50859f230403e40db81b6279212fc2751d2908a64378a5a8137485c04d421f893608ca0e9c117043505f60fe83a1013504ae0958c99057d026e3078605013602440be821903a605946598227045208ac0488275042e45e45a5821f06b105f604d81651f0e352c659827702fa1dbc71f417d83a609a47898f4f02fa290a04dc25f03a609d412f8e3f02ca017c0e983ed07ce09bc04d921d17560c9476e90bb05960b0c6df8f1310722b7212fc2cf04be3d3a167c3e300be42ec0be82191e2505f6167817d1b7d0f8e0b28a65008e0f8a12fc1d30f0e09a47428f891f0e352c12f8eae87c718144d5437f80be3a520e9cf891f0e183c09441b18cf6063442e8bac812f076c0eb850e808b)) (q (ReplayFast.packedGroup 6 0xaf40cc41cf8496457482b823f0e0a015c3968681039e08ac0ae813b0b1e09ca11fc0a9047a094a0ccc19903a2267c11f86471261094e00f915d05fe059208ac04505422aa2054c7030c1a17a42f284b30b8a0534200825300760394054811507d1094e12991ff049609d413787030c1a17a42f284b307d2044408c88370ec2070c191806c84a74804381860d049612cc00985e50b8a0534129923303aa24c406b801f007e0032129c0470b8a12cc873420f841e01ea015c0e5132200ac0608c10835b48441f5418d831a2ada074c249035a0da4068812501fd017e02f80e882c70f4c0b1422987a608a2095c3d3025506c61e981b084a30f4c190424d80be0c22124c05f079d090e1e9835684770f4c11d424187a60ea211bc05f049103ae1e980ea8467017c49641ff87a607fa055c05f0155089602f92a2802b0f4c00a421f80be0ba210ac05f051d084e1e983968377017c0dd421180be0db2100c05f08e107ee1e9821083ef0f4c29741eb80be20020eec3d310fd075e1e9857a83a3017c12841cb80be0d6a0e1c05f21b9070602f8d64836f017c5f5415d87a605720dac05f06a906be02f8408835b017c67941a380be333a054c05f0151067e02f8b0a8333017c590419580be07ea0c8c3d31935063602f8c1c817f0f4c05f417980be06620b4c3d3162105861e988bc82af0f4c39a415380be06420a8c3d30875003e1e9800e829f0f4c3bf414d87a6119209dc3d30cad04c602f8ec0820f017c6b740ff80be1df2079c05f2611037e02f930281a3017c83840cd87a62172065c3d30fc9031e1e985dc818b017c47f402b87a600aa061c05f11d102e602f8902816f017c46d40b180be23e204bc05f120d01f602f892a80f7017c488407580be2402034c05f11b9019e02f88e2809b017c47e404580be242a021c05f121d010602f8912807b017c48a402980be2432010c8f506960e02006cdcb10f20e8c1d88dcc800700845a3915d19aa47c4001803d001a06bc2c78ae50b3a0a2c1af805f2176110c01481a5044a1c1400286590b5a18440938339079d00a602f800d168e2b94001859d00424574145802923e24c2401e81af088642ec98184c300822e5431b85ad172e444406b8dca808300845a3915d19aa47c4001803d001a06bc2c78ae500be010404b80098012049a020c02900062d1c01e800d004233540d7858f15ca16748ae828b0dbe017c1c480870efa110c9849303012e33cc22b865501f6130c004888f228a35a2014cb470042003400188af10ea24840148570804348045a380030b3a0d7c01e8ae500be163c66a8041008a41c401088af14da4c0c2cd84cf00490086572803d00062d1c1af859d2402163c66a804500860104006805f0042212c08381dc808b017c14884690b0a03fc52f823a808701040018b47007a003466a81af0b1e4804030835f15ca017c1488641181221dc82390a3012e218c1ce861f07c2049a020d201071a48046898003168e00f40068cd5035e0d7c85183e100a900360208003007a017c1488b4706be167482b920122ba01845b191f1008a15bc30e80430c62089443584f70e6a345c5cb800d0099011601e8041168e2d8c900806120ae000c2ce835f15ca1b7c02f8291008a05e407f806700ae0ed460f4067a2ba47c40bc8005020601a486a8398808b010401e8b4722ba48048f88b630b1e2b94001859d0516018482b835f0dbe017c148811b10d606540d28067008a2e5c1ed8c29087e105431b84eb0e2e01f42bd8413071201d2033c03d22ba47c45b1858f20ae2b9402f8069071232545ca828900ce4b8463c805f00f60cf498184250846244203dc05f082a118403ad30921761df4221930319e6195407d84c323c646fc5584069a2ba47c42c7905705220bb40b2843d174210fa020c03d15ca017c02091a70432400c2df81190222067c2b38c9d0e4a032c226830f23ca0bda020c0030b3a00f4572805f052201ec020806900ea05e40d2828b26061b5c838844d04d2072426780250b3617040ee8579029a0592020c07b15ca01cc8f2884b0082283c898805506b901ee001859d06be00f4572805f05220fc40228591172e41247ef83db04d215e403e82850cda166c11d814b22620aaa03ac2450dc201a40bc8ae504d201d45ec84ba80eb2b94001859d050a1b84425805f004101a6001835f007a2b9402f829102361c9407f8069048a16140a540698006046c02f803d15ca0d7c2ce880f118e03f44388020809b2f240b2400d8ebe094a001c03d15ca017c001807b001a01a465c804d04d22e1a006d217001900862cd89ef00490036087811701620184001811301ca00f45b18cb3016e0fb40068075004102de56e849d178a2d4c82b80c1008502c60308003022e039401e8ae502ca02dc058905722ba2d8c7df828700ea0fac35d849d06b208040334075822e044c02f829100e902de030807b0006045c02f810f007a2b9414892ed05de05a415986d1063a05444c889950666223416740b180c2059403d8003022e044c02f803d15ca0a445b18add07860fac03ac075016202fa03dc003022e00f457291e5248244a49008b63242e408402a814b0405010602f8283209210ca001c0e5007a163c0fb9129242e000c02080f30c8a1cc430f8c9102622f241ea4041a16a018402f82910081000e85a8061242e) (ReplayFast.packedGroup 6 0x1e60bb818103060b5c08d40718c6a1abc37e847702761bb435d862f028e01e437282350395004631a8637028e1bf406380e101ce004435d807112c229d41a180e313b501c600886bb018e1bf407384770c6e196c41c86ed001601c40bf8af680e305fc17d806106ce049a008c3f70c6a031c37e80e708ee18dc32d86590dda038431781470d7a0cd400e801105f601c4001806106ce0e1c170407181a641bc7f6809f00e202ac0df8a9d01ba03a439e87f7084a151a074ca9909862a7204fc03b0451004631b80c70dfa039c41c84770c6a196c32c809f002200fc64a87b0813f3f5404f40e78c6e18bc31a808d02920682071c6ed08ee093c117813a81c318dc51d40dd953a2a6c18a8960818f18d406386370146344c18681a103d2012206dc34106e102e631a8250816b11d406e40a981ca055a052c51f063d02663078350812b028c1564091829600f2045c383081500be01781c48047008c15a404f809e022c0bf83c4809f003c045804f060e025c0a38057033a0394088886b0122059420388770b65024611e80a70e9203a2045c097028e022c02387dd0122105404a4097861a028a04ac30f0116003c17c8057009e0d4415681d1031a011c2da84cf05ce19dc070883502c61ff43b188cb01d9022e00782f900ae26ac05189ad057226a426783d10186175441a406f847a3aea007c08b001e051c037408b861a02a2007c00f01ca057a007c0e502de03940ce808b02b2003c04a87030966000c13792e90c19025604582c9001e039418787d70462000c04a86d104de029404c809700a226fc3ee83d8814b0b2438c87d70fba0e1c2b388be812f1f5c51887dd01310256072830f001e022c8568d150fae0d4c164809714621f7404c8661012902662538afa812f022c1a9864081170aa4007c0e5033a04b40ad834d0013022c007824b009e0c1c08b806100ca04441e3824b0432183c8f28245226206140ba8009085a473425c901d01322b32045c00f0496013c1229131061a0d7415480e5033a04b40ac806f8a4e1902027c24b001e03bc02b830d021602144f185af009e06141ae800a809f003c19680ee801f092c05c800f009207a433a82450116051c37e81b30db2013c19a8079163a08d4127404f801e09141258049017207a404581b303ce038c8f8837f010a278c02781f9012e02940b292171fbe01ba052c23d03ba0f2c5484097a26a087c5b4404f834a0cdc02781268117003c12291f106fe02144f18697016a022c49f81851f6a002c3008097034a2c34382804f20ae03dc093409784d6039a045c00f04961a5c06c400f812e02e404289e3001e051c10080a501ce042c267808a814b003c08580850172092c1c78131009213340f281bd0049022e073808501b6042c045908b073d022e1258085009216bc0f281bd0115003e1bf808513c6003c08580a500ae0d142d7800a814b003c085824b01ce133c06c80b5010a24fc1a28201014a05ca007c0b9049602144c18121009227dc0f38103001e0d72090c0e7016a049404289e3066a07e408586fb0a8a1fe441785af02421b1434e412589da092c04284ff078a24fa090d07b077d02e636b8097848a021c039913106ba061400440758b5e131c8614067835e108c21280668093000c10d403d8006088c0c380a30496053401e8147069a025c14a81eb0172010409280751a2a053404b8153029a025c125803d01460a54020864f028e07ac1a680b906021a2419a8057098e0124076c4ed0592070204bc24b007a0d340a38351029a0cd4051907304220bc405881cd033607ac5068301107a04945098a091a2a06d4076868b25a500f61a8814d066a028c125803d052a025c1a78949039a283409081bb21360ddc5094097829a00f414a8949029a00f414a80a3012e287204dc8351086063c8304097829a0c0401e829506a207ac3788097257208448188199142206d420d85b507161e140e74097829a0d440f58301098e05740da403d8162092c04b809b069e00f204dc0a306a201040bc833506b2026c05c41bb865a084204bc0a3008205e40dd86f1029a0c041b1835102a6193c0e7883510561f6c3e284c7257208448188707012e178c34a8221082a1a1c2a785090051073e26391b2837705340bc8351060205760ae8199a47a184a0bcc24d016d05361a880c3029a24c405189ad066a051c4d7824b069a267c34480570422221c0ea819b152a26740398d1505f2269434587a901d905360a68351033205e410880a3135a133c0e781bb1349073e2dd82f48377028c4d686f9132e0dec307842d134106668788350829b028c0a689af01ba05344d783511136028c4d682f902bb4b3c108414d81460d444d6833504960d3c4cf809b8242439404d909b06ee0752051c0a906a20574054824b0332028c1a681ba814706640ae824b04de08ac45180a302ba051c0a680a9003e059410a823d0bea1a820cccb470145058e0a281f50676267c15080b882bb028c125815d168e09ca0aec2130c6a400c13a414d81464124054824b000a06740b182748147415c12581cf215e08ac8bc815d0e9a1b440a680a30e11053611581ef03e242940fd814d077209ca051c1cf22f242bc125822b0bea1d34377815d058e089c10e80a7015207cc7e5857101460cfc83b856f06be1ae43eb821f042a1ec441284730942))) (q (q (ReplayFast.packedGroup 6 0x3e7a06fc0e7001e030c21380950cd603347d1842b1342005c1c48b170f821eac1db4017820612ec8f58b2d0cbe142428c85e0801f26a407380950cd6033426780c303361a8c21380df0ff220bc37b800f0f5a1b24338400f9352039c04a866b019a133c0618299132e02144c9819b0d46109c06f87f7103a1fd437b85fd022a24c41f1899f0d12005c324864f134a003c19a888713464184278910d134d003e007800a822b26a407380950cd6133c0618299132e02144c9819b0d46109c06f87f7103a04544cf8227215e01cc75d411589fe0452091c39300e5048621491e2823f0bf408f41158d120d0482a410b84e209d40e481c706e9041e8a3858b0c8103fe1f580fd879201ca07cc5270c9503de14d85df0776097411040f3833a039408d400f801e058a077c00f022901c60078070800b003c00240ed801e0922074c00f153d039e00789aa81c7003c09440e1801e083a06fc00f03b10376007859a81a3003c0c640cd801e3012063c00f06dd031600781a2817b003c20b4095801e025205dc00f01fd02e600780f2814f003c06f40a5801e0342050c00f210d027e0078a1a8133003c549407d801e01f203dc00f00f5024e00789688123003c55e408d801e2ac2026c00f0099021e007894a80f3003c5544075801e2afa039c00f047901b605e84550e9501560e1806c801f003c04f8055000606ac01e405f801a2cbc16587fb026e3b8202ac00f049500c62ab803c801f00c4001800e8063015402f84b3119200c202fc0551192017c001807304e60022007c00900aa2324007827280bf0154464800f0132003c0ba837724210156004805500c201d4001826f2262183c03c8073085a067c02f829704ea08ec12a8c29002101e602a806100ea000c13a826f2262003c0888119022e016c12a823b1852005202ac075000609bc13a91f12262183c02a800f0222046402d835904760c8c036842d044901d6001807904de09d42f285e923ca01d4879831d0266129a03cc26f04ea17a43698d130d1e01d6088806102322c9c0cf83230325016602c894880df342c1658cd880cf06e413a8008806301540044027804e000c0508e1f1e323c6c3d8801f04361c9c6b38f1107de16f410680850daa2032013c00300de05040138031006e019c3078037040a009401f820700ea040c25d86e1020e0b6203ac0750cd60e4203ac20505b207fc8d684110f020f7c1c183c905260bac120825b0c6608da018c025028201bc018807500f200fc043808d0bd2041a046ca0b248243c41194087810e0f7c6aa82d8810f08148d6803c80eb01bc018802500ea01e61d98f2a80eb0504033c3df004a0ecc1d38f23010e0f146aa921707f2019a018c02500620ecc7164031806200d60fe83a08063021401283b31a6e161c0184027806a3cd401283ab004e3c7a01ace2502fa00941ef8f33242e08e401a8485051a01d40b880bb18523cba03ac789009501be7a581411e6e0ecc012402780a600fc90b8c290b1a44642ce837903621032003c007065a01e40378a43018a009c4a68197148e1bcc1508999000e177c04983ef00ea307c38285d9061a1424516806120ae28fc41f8687024615c41b08a3c80eb01d43204083861a2c3203ac0750a32001a03ac075000f01bc003407580ea0e3c5234075804e253404184f9147e082403a4083811a01d604180c500f2024c0378a43147a30f43e087ab084201d2046c07900de290c0628027129a082451f812323d6427408183890da212e458b8441064e1efa041cc1f148901e651c807900de0b1c0034079947201bc003802700de290c52285af06fe0da48aa80a508560d640ed8134804f015c013406fa1e229040488a47032a183c2168a39004e25340418bfe804f027c003ca41028a0dfc1b48007099e234c2648a450cb628ec013824300ca1112003c36906fe290403c8195036e153403787f514721f7c8aa90af043a02344a68147028a0da41bf917903ce455405382db02c2198c1ce8215079a001c971408d946a290c0ca81b7148209f45238001148a059c1c491ad152208541dd8a3f09e61362037c3ef011a01bc521408d812202344a6809f809e01ca048d131000217ac048408d827a0232041ca41032a04f404289d30fea1ef403c81b70132020a046c08513a6023404cc00304e502365208079032a06dc2a687f50f7a020e502837b14de28f41c491e5231101e637c86f5148a0004523407182320012000c0970001004607e8c5e8003020c31a863720ae00441c381650c6a18bc31b82890276000460f823d079606b2000c6af02fe000435d812700231bf42488fe90b5a02e2000c62f0c6a00040a4808d019a1b8431b80110a3e08f2008c099061a0a22000c6350d5e1bf423b813b0b72196c32c88390dda1aec008862f0c6e1a8c06380710dca172c11a885308d605fc03c818b05aa0cbc00180f9031200040aa826310b101c628f86af0dfa11dc32d8071028e28f437684ed013e0042063c6af0dfa11dc32d8071028e1bb441c8fbf0d7618dc03c832f147a13b4008851f013f2e0425f8513077901c635786fd08ee196441c86ed0d7618bc31a80711a92027c0018142813f18dc3578839028e004437e86ed0c6a1aec03880e308ee19643178d490cb6258c0bf906f0006027c01284bf0a3e2e0204fc2cd0582385c70884791c29) (ReplayFast.packedGroup 6 0x1d3c38d8041810a004c2eb80b501e900f60038777004d008e011803583720076311813f003a03cc12a40318372312c1d892968047004c33580850372001c010858700723eec63a801b83721e8c633401383fa002a006c00d0046284c28c801b065a287c0588541183e016450e8197000e004c3a08a168047006c006832d143e027c2a080230062287401a8a15086a20d441687af0fa6207402c8501179a036c2458a1701da11048ce4035801a150401a813d00b100d60188a1d001a0cb423a8023143e00f44a485010a92040c00681a5013e16bc058842708ea006c1968a1f0de600f40308065006a20d433886490ca246248298a0916fa03c40a880ea806b1e643e983b709160e2422084b68063008c0068705013e02c401e85d9061a0b1c0308a09054628441cd8d1d0ae22852011c00d007a13342608a1d0106285200dc01b142600342a0805901ae001a00dc0d3001a006c62c8a1c803700342a08059065a287c0098a1709f2027c2d7803d111a14643688fad098e28544579053060e000c80e8de7000d004e04f800d016200f43a182090d9e28542638555126e28440fb8d1d060e2822006ca19001a28740098043008a001c1a780ed013e00f43ba8a09060e095c04f8a190162066c0068a1d099e0e7c3fc882f0b5e1bec8f48a14801b00340008a1e801b2864058809f0852010c00986a300360d344a4800717fe1fd43de800d01ae284c01190d30069008e04f80b1142201cc3c783bb006d003635180430026286400d834d0162027c21489490df60cd40ef8a1709fe008c869800d0a1a01cc90b8dd68047286404f86fb016210a402180130d46006c1a6894909fe0cd4354816d023a077c50b8bff0fee20743fc87d10fea001c509879b09921b14462844124e203dc50840139432004c351803d003603644a48023142600c40588007068e035c01a83651f7e3faa018c0131432010401e830d00861a8c00d865d0212041408540239432004c0208043007a008c29c86de804728640098041141200c401e830d0d46006c021905700460a9406c8949013e02c42148bff0fee1cf43fc87830fb213fc0cd8895000e0d1c06a901d1242285407d865505ca130c07d8d4121f2018c03f808100ed008e609832f02ee032a009ca19002603b404f8a1f0002287400380230eea2822011c013143e28640768001143a010c0038023142600f429291350a7230ba011c09f016200f426591630fee1cf41f980d91291004e50f8a19000200f450e80471426132c02180070162027c8b187f9105e047c504801303da0c1c1388275045e0724011812b02d1011e021803d009a011c504404d9432001c0008a1d013e02c432882fd0b5e45aa023c271045e07b40c840298002000c14b823a8037287c076801b0052013404384250d0500a6076804700522522023c0ed016e108c341401b81da00f400d804d079a001c50984230539006e04f801b142613ec81e87f7103a03b434493270f35006e1e6803c8027004c00d822d0bcd011650f80418162010450e4043810a2742020c09f00861fe441785af0081010e26791628083133c02086f50ce219dc328864f05f202ec05c810d01e501060209317010d0106003834709fe066c2a080a5013e00d4214903d251e023c3fc87fd0c021b14417898901360ac4062915903c100d604f8121142d00c60fe803c805310a4341402589b6403200bc12307d9003e0ce9177009e046a006cbaf0a1a03fa005c0a30016003c068800d0016005c21480e0802f00340cd8007001e025418080cd194603bc8b588b70c92091a006c0410016010c26780cd001e001c180800d0052005c5648068802f010400383010086133c0278024801b003c180807b0016010c211800d009e04bc79a8aef0a2a03f40d6400d801e0c0403d800b0086108c0558069194649e445280450c92443405e400b8146002c01880410542003a005c047006a0df4118800b001a082428c926f002e0f5c1f5400d865a1902005c32d0c8211d41be80570fae08c400180cd065a003c042851924de28c421591cd001a02bc56f830105a60f543d8800b02720d741398054808f003c01d83c0806b003c00181a5006a1c1400285d9008e045c82b853d034d011e3eb8c590bb206940028b8b25c2001c001832d0e6210ac7f4805e806b003c01a80cd001e01ac02381171b8e000c72287d700a2001c16587591dc101ae06680031c8a003c1058026806300c40468509183e033404880570126155404c832d00ea01ac074820900f2131c1c591cd1f3d01ae28084cd1f5900c603580cd01220cb403a8057012613e401880e909a214649378fad0856131c1188079002e08147f4856d224d01ae0188c5901d100c6051832d00ea13d423a84d10122033437884cd006201e405091e90c9e05aa018c32d1f5a1f5c4b6801704ce3fa4829842b0615003e04a866b0186039c0668427001e26bc19689a9099e0a6446589970ff21fd4042882f0f1a264c01889a5028e24c44b583d10d8a0be42af806b054a037c0058319069e267a06fc3350b5205ea018c0e7012a003c4d7832d1352133c061842711961fe44178434801f003c04a80c301ce00c426684c71346269402b8017111a0824937893107121b444d3842b20a6268422082608063003c06f80c301ce109c04a866b019a3e8c21582f30062)) (q (ReplayFast.packedGroup 5 0x4640158016801b00340a0803f0092000413a826f06be30a42c682bb14a608ec022833102d2011a006c049000209d40028d670e4e0fac5d486bb091e03e4366800c801f003c020801b075e0062000c0a3061a0002002c003007900060018065000a00048ae804b01520032002c00304ea01840248029006200b432c8203009e001490b819d18520a5c00e8010809f012483e803c8053429401480050002067412a4029a14a0404024803d0d9a03cc06780288023004411d4041875a0102007c00f0649013613b80ec801b09cc006404b8b920032023c27701b90116140800c808709dc6244041801e2d6201ec00f165d00e62ab800c806b09dc05d403184ee4c72017c277014d00b613b8be0804f09dc0524025801e2f52011c00f247d00863e1800c803f09fc006401b801e397a00cc00f1c85004e70b800f80ce006490b81b90032006c00f803f000e004c88c8c2902fe11d4010800f07b6008c6768deb1bce02746e94023800e004c011860101ce085c012802d074a25dc3a58d8f1ba2373c3e48452804b160c0d48cdb00de339c6758ce30b2e0dcc30c8c270b7a1582011c1b919de36646b58dd51bbe01b4016400f804200640dc801b003e05fc01f9119000e499400789b119da379c1f280ad0a86022c03e400f8372001c00c801b003e00840118025001e00b2012c04b076633a2011cc4b1bb60ecc6f54021803206e400d801f007e446423a817f185202140038013059600841ed80230b0e4a4c0128d251dea379c1828ee8804b1d3c38d875316ce34840178ee68047349c77b8d6b060a3baa010c007059600640dc801b003e05fc04280130042161c94987530e52003c6928de7246e0f92007c74f0e3600640dc801b007e05fc88c858d010a004c071860118ea295c07385d70cd61a8c0078359022208ec4ef81e28043312c78183b31de1007e03882ba8037006401a80130372001c010801b0c020df401382c305a2365433783a519b500660428007002606e401181170072025c00f801900621d3c38d80f5008211d47058ba90906107a00fc0230372045c003803900be007c02980970012044408c826f002f016c11d8025065a1aec00b402590ee005401280c88073008c0dc800900572eac61991fb060e1f5a011c035004600ac56e81b9021e044c00482e30166039401d808500260fac1f6803901ea11d41b586e701820ffc0834039800e004c01382c31dc63b7c68f8ee10cde18041d2402b8372008c087811300120b8c072803b006a028c85280610196415c00083590e6200ac113931c804700d400381b90042008c00d8601007a06e400380210b0e021400980391f76) (q (ReplayFast.packedGroup 2 0x1c0118c29000209d4044858d04de00fc52b80370b96075c00780251aaa031a007c001179200e40218876801b003c003c011000e09bc13a800d000230a42c692110576044408c830700c2016c11d801514a60cb4319834f030600840138035009a00bc15384cf002500461378275001a000400280530222) (ReplayFast.packedGroup 1 0x2400580030002485c00240038006001c000805d0076045c087811305c626440a780bf00661b3400f40078006074c000c003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29994 : (runProg 6 (evenMask 217) (s29994,get4 s29994 0) p29994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h32 h36 h68 h70 h76 h88 h90 h96 h100 h102 h108 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29994 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z972,Z5413,Z972,Z972⟩,⟨Z2009,Z6418,Z2009,Z2009⟩,⟨(R u24 Z2872 24),Z7191,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z258,(R (R Z4269 u32 32) u96 96),Z258,Z258⟩,⟨Z1168,(R (R Z5662 u32 32) u96 96),Z1168,Z1168⟩,⟨Z2145,Z6608,Z2145,Z2145⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7351 u118 118),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4827 u32 32) u96 96),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1409,Z5862,Z1409,Z1409⟩,⟨Z2367,(R Z6911 u70 70),Z2367,Z2367⟩,⟨(R u127 Z3293 127),(R Z7628 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z747 79),Z5183,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1737 u38 38),Z6148,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2544 49),(R Z7048 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3574,(R Z7736 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,Z5484,Z1044,Z1044⟩,⟨Z2040,(R Z6476 u108 108),Z2040,Z2040⟩,⟨(R u122 (R u113 Z2946 113) 122),Z7229,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4470 u32 32) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1201 24),(R (R Z5736 u32 32) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2184 u108 108),(R Z6643 u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3175,(R (R Z7395 u116 116) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),Z4889,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1480,(R Z6032 u70 70),Z1480,Z1480⟩,⟨(R u102 Z2389 102),(R Z6963 u70 70),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3345,(R Z7655 u108 108),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5260 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1819 36),Z6198,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2635 113),Z7111,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3637,(R (R Z7794 u116 116) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1075,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1075,Z1075⟩,⟨Z2083,Z6535,Z2083,Z2083⟩,⟨(R u122 (R Z3014 u90 90) 122),Z7251,(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4552 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1289,(R (R Z5752 u32 32) u96 96),Z1289,Z1289⟩,⟨(R u36 Z2244 36),(R (R Z6682 u108 108) u118 118),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3233 63),(R (R Z7486 u116 116) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,Z5083,Z688,Z688⟩,⟨Z1510,(R Z6075 u70 70),Z1510,Z1510⟩,⟨Z2454,(R (R Z6987 u70 70) u108 108),Z2454,Z2454⟩,⟨Z3458,(R Z7678 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z887,Z5300,Z887,Z887⟩,⟨(R Z1892 u38 38),Z6244,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2719 49),Z7131,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3683⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z4018,(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨Z1093,(R (R Z5600 u32 32) u96 96),Z1093,Z1093⟩,⟨Z2116,(R Z6563 u118 118),Z2116,Z2116⟩,⟨(R u127 Z3057 127),(R (R Z7285 u108 108) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z484,Z4764,Z484,Z484⟩,⟨Z1363,Z5841,Z1363,Z1363⟩,⟨Z2339,(R Z6891 u70 70),Z2339,Z2339⟩,⟨(R u127 Z3257 127),(R Z7594 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z5141 u32 32) u96 96),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6112,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),(R (R Z7019 u70 70) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3524,(R Z7707 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z940,(R (R Z5369 u32 32) u96 96),Z940,Z940⟩,⟨(R u102 Z1961 102),Z6312,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u63 Z2815 63),(R Z7163 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,(R (R Z5432 u32 32) u96 96),Z979,Z979⟩,⟨Z2022,(R Z6430 u108 108),Z2022,Z2022⟩,⟨Z2880,(R Z7199 u116 116),Z2880,Z2880⟩⟩,⟨⟨(R Z272 u38 38),Z4286,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1179 u88 88),Z5704,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2154,Z6615,Z2154,Z2154⟩,⟨(R u63 Z3128 63),(R Z7359 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4852 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1429,Z5866,Z1429,Z1429⟩,⟨(R u102 Z2376 102),(R (R Z6915 u70 70) u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3316 u96 96),(R Z7638 u108 108),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z751 79),Z5188,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z6155,Z1765,Z1765⟩,⟨(R u49 Z2551 49),(R Z7065 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3585,(R Z7752 u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1052,Z5500,Z1052,Z1052⟩,⟨Z2050,(R Z6488 u118 118),Z2050,Z2050⟩,⟨(R u113 Z2955 113),(R Z7233 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z349,(R (R Z4528 u32 32) u96 96),Z349,Z349⟩,⟨Z1241,(R (R Z5740 u32 32) u96 96),Z1241,Z1241⟩,⟨Z2204,(R Z6654 u108 108),Z2204,Z2204⟩,⟨(R Z3199 u58 58),Z7436,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z645 79),Z4897,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1490,(R Z6040 u70 70),Z1490,Z1490⟩,⟨Z2393,(R Z6971 u70 70),Z2393,Z2393⟩,⟨Z3378,Z7663,Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5264 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1824 36),Z6208,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2655 36),(R Z7115 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3652,(R (R Z7834 u108 108) u116 116),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1079 24),(R Z5561 u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2095,Z6540,Z2095,Z2095⟩,⟨Z3018,(R Z7260 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4658,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1294,Z5820,Z1294,Z1294⟩,⟨(R u36 Z2253 36),(R Z6691 u116 116),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3241 63),(R Z7573 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,(R (R Z5091 u32 32) u96 96),Z694,Z694⟩,⟨Z1520,(R (R Z6083 u70 70) u108 108),Z1520,Z1520⟩,⟨Z2477,(R Z6992 u70 70),Z2477,Z2477⟩,⟨Z3467,(R Z7683 u118 118),Z3467,Z3467⟩⟩,⟨⟨Z903,Z5307,Z903,Z903⟩,⟨(R u102 Z1899 102),Z6254,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2744 113),(R Z7135 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3697⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z4038,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨Z1107,(R (R Z5604 u32 32) u96 96),Z1107,Z1107⟩,⟨Z2128,Z6576,Z2128,Z2128⟩,⟨Z3068,Z7296,Z3068,Z3068⟩⟩,⟨⟨Z492,(R (R Z4773 u32 32) u96 96),Z492,Z492⟩,⟨Z1371,Z5848,Z1371,Z1371⟩,⟨Z2345,(R (R Z6896 u70 70) u108 108),Z2345,Z2345⟩,⟨(R u127 Z3261 127),(R Z7609 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5145 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6127,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3542,Z7714,Z3542,Z3542⟩⟩,⟨⟨Z950,Z5393,Z950,Z950⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u118 118),(R Z6330 u108 108),(R (R u102 (R Z1974 u70 70) 102) u118 118),(R (R u102 (R Z1974 u70 70) 102) u118 118)⟩,⟨(R u127 Z2840 127),(R Z7168 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z988 24),(R (R Z5456 u32 32) u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2028,(R Z6440 u116 116),Z2028,Z2028⟩,⟨(R (R Z2909 u88 88) u118 118),Z7217,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z4302,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1185 24),(R (R Z5728 u32 32) u96 96),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2169,(R Z6622 u118 118),Z2169,Z2169⟩,⟨(R u127 Z3152 127),(R Z7378 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R (R Z4856 u32 32) u96 96),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1447,Z5870,Z1447,Z1447⟩,⟨Z2381,(R (R Z6930 u70 70) u118 118),Z2381,Z2381⟩,⟨Z3320,Z7644,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z755 79),Z5192,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1783,(R Z6160 u116 116),Z1783,Z1783⟩,⟨(R u113 Z2577 113),Z7100,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3593,(R Z7759 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1059,(R Z5515 u90 90),Z1059,Z1059⟩,⟨Z2064,Z6503,Z2064,Z2064⟩,⟨(R u122 Z2994 122),Z7238,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u68 Z386 68),(R (R Z4538 u32 32) u96 96),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1273,(R (R Z5744 u32 32) u96 96),Z1273,Z1273⟩,⟨Z2229,(R Z6664 u116 116),Z2229,Z2229⟩,⟨(R u122 Z3210 122),(R Z7450 u116 116),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5062 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1497,(R Z6052 u70 70),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6976 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3412,(R Z7668 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5289,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1832 36),Z6220,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2665,Z7121,Z2665,Z2665⟩,⟨Z3661,(R (R Z7849 u116 116) u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3885,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1085,(R Z5571 u90 90),Z1085,Z1085⟩,⟨Z2105,Z6548,Z2105,Z2105⟩,⟨(R u63 Z3025 63),(R Z7273 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,Z4686,Z455,Z455⟩,⟨Z1302,Z5827,Z1302,Z1302⟩,⟨Z2295,(R (R Z6702 u116 116) u118 118),Z2295,Z2295⟩,⟨(R u127 Z3249 127),Z7578,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z707,(R Z5109 u90 90),Z707,Z707⟩,⟨Z1536,(R (R Z6091 u70 70) u116 116),Z1536,Z1536⟩,⟨(R Z2502 u108 108),(R (R Z6999 u70 70) u118 118),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3493,Z7691,Z3493,Z3493⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z5316 u32 32) u96 96),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u102 Z1906 102),Z6272,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2768,(R Z7147 u108 108),Z2768,Z2768⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4170,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u118 118),Z5628,(R (R (R Z1126 u70 70) u88 88) u118 118),(R (R (R Z1126 u70 70) u88 88) u118 118)⟩,⟨Z2134,(R Z6584 u108 108),Z2134,Z2134⟩,⟨(R Z3092 u58 58),Z7333,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z503,Z4791,Z503,Z503⟩,⟨Z1389,Z5853,Z1389,Z1389⟩,⟨Z2351,(R Z6901 u70 70),Z2351,Z2351⟩,⟨(R u63 Z3265 63),(R Z7616 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z735 15),Z5167,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6135,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z7037,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3550,(R Z7720 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z961,Z5401,Z961,Z961⟩,⟨Z1978,(R Z6344 u118 118),Z1978,Z1978⟩,⟨(R u127 Z2849 127),Z7178,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R (R Z5460 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u36 Z2036 36),Z6458,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2932 49),(R Z7224 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4378 u32 32) u90 90) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1192 24),(R (R Z5732 u32 32) u96 96),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u122 Z2179 122),Z6632,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3163 127),(R Z7385 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z4880,(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1470,Z5918,Z1470,Z1470⟩,⟨(R u102 Z2385 102),(R (R Z6941 u70 70) u108 108),(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3324,(R Z7649 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1813 u100 100),Z6186,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2610 49),(R Z7105 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,(R Z7777 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1070,Z1070⟩,⟨(R u102 Z2071 102),Z6519,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u122 Z3005 122),(R Z7245 u116 116),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4544 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1282 u90 90),(R (R Z5748 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2238 u108 108),(R Z6676 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3219,(R Z7469 u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z660 79),Z5070,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1506,(R Z6063 u70 70),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6980 u70 70) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3420,(R Z7673 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z864,Z5295,Z864,Z864⟩,⟨(R u36 (R Z1844 u4 4) 36),(R Z6227 u118 118),(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨Z2700,(R Z7125 u116 116),Z2700,Z2700⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3986,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1089 24),(R Z5580 u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2110,(R Z6558 u116 116),Z2110,Z2110⟩,⟨(R u127 Z3049 127),(R Z7278 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4714,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1313 u58 58),Z5833,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2319,(R Z6885 u70 70),Z2319,Z2319⟩,⟨(R u127 Z3253 127),(R Z7585 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z719 u70 70),Z5126,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6096 u70 70) u118 118),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2510 49),(R (R Z7007 u70 70) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3500,Z7698,Z3500,Z3500⟩⟩,⟨⟨Z934,(R (R Z5365 u32 32) u96 96),Z934,Z934⟩,⟨Z1923,(R Z6282 u116 116),Z1923,Z1923⟩,⟨(R Z2778 u38 38),(R Z7155 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4210 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1130 24),(R (R Z5658 u32 32) u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2138,(R Z6594 u118 118),Z2138,Z2138⟩,⟨Z3096,(R Z7340 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4802 u32 32) u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1394,Z5857,Z1394,Z1394⟩,⟨Z2358,(R Z6907 u70 70),Z2358,Z2358⟩,⟨(R u63 Z3270 63),(R Z7623 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),Z5178,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6140,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),Z7043,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3566,(R Z7727 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z967,Z5408,Z967,Z967⟩,⟨Z2002,Z6411,Z2002,Z2002⟩,⟨Z2859,(R Z7183 u108 108),Z2859,Z2859⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z974,Z5414,Z974,Z974⟩,⟨Z2010,Z6419,Z2010,Z2010⟩,⟨(R u24 Z2874 24),Z7192,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z261,(R (R Z4270 u32 32) u96 96),Z261,Z261⟩,⟨Z1171,Z5681,Z1171,Z1171⟩,⟨Z2147,(R Z6610 u108 108),Z2147,Z2147⟩,⟨Z3124,Z7353,Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4838 u32 32) u96 96),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1415 u12 12) u32 32),Z5863,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨(R Z2370 u38 38),(R (R Z6912 u70 70) u108 108),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3295 127),(R (R Z7630 u116 116) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z748 79),Z5184,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1755 102),(R Z6150 u108 108),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2545 49),Z7049,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3575,(R Z7738 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,Z5486,Z1046,Z1046⟩,⟨(R u36 Z2047 36),(R Z6482 u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z7230,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4472 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u24 Z1204 24) u32 32),(R (R Z5737 u32 32) u96 96),(R (R u24 Z1204 24) u32 32),(R (R u24 Z1204 24) u32 32)⟩,⟨Z2189,(R Z6644 u116 116),Z2189,Z2189⟩,⟨Z3177,Z7426,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),Z4891,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1481,(R Z6034 u70 70),Z1481,Z1481⟩,⟨Z2390,(R Z6964 u70 70),Z2390,Z2390⟩,⟨Z3372,(R Z7657 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5261 u32 32) u96 96),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u36 Z1820 36),Z6200,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2636 113),Z7112,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3639,(R (R Z7824 u108 108) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1076,Z1076⟩,⟨Z2084,Z6536,Z2084,Z2084⟩,⟨(R u122 (R Z3015 u90 90) 122),(R Z7252 u108 108),(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4634,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1290,Z5817,Z1290,Z1290⟩,⟨(R u36 Z2247 36),(R (R Z6683 u108 108) u118 118),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3235 63),Z7567,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z689,Z5084,Z689,Z689⟩,⟨Z1517,(R Z6079 u70 70),Z1517,Z1517⟩,⟨Z2465,(R Z6988 u70 70),Z2465,Z2465⟩,⟨Z3460,(R (R Z7679 u108 108) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z888,Z5301,Z888,Z888⟩,⟨(R Z1893 u38 38),Z6246,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2738 113),(R Z7132 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z4032,(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1094,(R (R Z5601 u32 32) u96 96),Z1094,Z1094⟩,⟨Z2119,(R Z6564 u118 118),Z2119,Z2119⟩,⟨(R u127 Z3061 127),(R Z7287 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4765,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1364,Z5843,Z1364,Z1364⟩,⟨Z2342,(R Z6893 u70 70),Z2342,Z2342⟩,⟨(R u127 Z3258 127),(R Z7595 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5142 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6118,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z7020 u70 70) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3525,Z7708,Z3525,Z3525⟩⟩,⟨⟨Z941,(R (R Z5370 u32 32) u96 96),Z941,Z941⟩,⟨(R (R u102 Z1971 102) u118 118),Z6314,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u63 Z2826 63),(R (R Z7164 u108 108) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3774,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z981 24),Z5440,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2024,(R Z6431 u108 108),Z2024,Z2024⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z7200 u118 118),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R Z273 u38 38),Z4290,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z5725 u32 32) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2159 u58 58),(R Z6618 u116 116),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u63 Z3136 63),(R Z7365 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4853 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1430 76),Z5867,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2377,(R Z6919 u70 70),Z2377,Z2377⟩,⟨Z3317,Z7639,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),Z5189,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1770 36),Z6156,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2567 u58 58),Z7097,(R Z2567 u58 58),(R Z2567 u58 58)⟩,⟨Z3587,Z7755,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1053,Z5503,Z1053,Z1053⟩,⟨(R u102 Z2058 102),Z6494,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2956 113),Z7234,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,(R (R Z4530 u32 32) u96 96),Z353,Z353⟩,⟨Z1242,(R (R Z5741 u32 32) u96 96),Z1242,Z1242⟩,⟨Z2205,(R Z6655 u108 108),Z2205,Z2205⟩,⟨(R Z3200 u58 58),(R Z7441 u116 116),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z646 79),Z4898,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1494,(R Z6042 u70 70),Z1494,Z1494⟩,⟨(R u102 Z2394 102),(R Z6973 u70 70),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3380,(R Z7664 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5265 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1826 36),Z6212,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2661 36),(R Z7116 u118 118),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3654,(R (R Z7835 u108 108) u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3882,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R u24 Z1080 24),(R Z5562 u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2096,Z6543,Z2096,Z2096⟩,⟨(R u63 Z3019 63),(R Z7262 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4661,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1296,Z5823,Z1296,Z1296⟩,⟨Z2254,(R Z6692 u116 116),Z2254,Z2254⟩,⟨(R u63 Z3244 63),Z7574,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z695,Z5099,Z695,Z695⟩,⟨(R Z1526 u32 32),(R (R Z6084 u70 70) u108 108),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2478,(R Z6994 u70 70),Z2478,Z2478⟩,⟨Z3488,(R (R Z7685 u116 116) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R Z911 u90 90),Z5308,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u102 Z1900 102),Z6255,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2745 113),(R Z7140 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3701⟩⟩,⟨⟨⟨Z194,Z4048,Z194,Z194⟩,⟨(R (R Z1123 u70 70) u88 88),(R (R Z5605 u32 32) u96 96),(R (R Z1123 u70 70) u88 88),(R (R Z1123 u70 70) u88 88)⟩,⟨Z2130,Z6580,Z2130,Z2130⟩,⟨Z3071,(R Z7304 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z496 76),Z4780,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1382,Z5849,Z1382,Z1382⟩,⟨Z2347,(R Z6897 u70 70),Z2347,Z2347⟩,⟨(R u127 Z3262 127),(R Z7610 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5146 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1659,Z6130,Z1659,Z1659⟩,⟨(R u113 Z2529 113),(R (R Z7031 u70 70) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3545,(R Z7715 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z951,Z5397,Z951,Z951⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z6336,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u127 Z2841 127),(R (R Z7170 u116 116) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,(R (R Z5457 u32 32) u96 96),Z998,Z998⟩,⟨Z2029,(R Z6442 u118 118),Z2029,Z2029⟩,⟨(R (R Z2910 u88 88) u116 116),Z7220,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4326 u32 32) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1186 24),(R (R Z5729 u32 32) u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u122 Z2170 122),(R Z6623 u118 118),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3153 127),Z7379,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),(R (R Z4857 u32 32) u96 96),(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1452,Z5871,Z1452,Z1452⟩,⟨(R u102 Z2382 102),(R Z6935 u70 70),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3321,Z7645,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5197 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1791,(R Z6163 u118 118),Z1791,Z1791⟩,⟨Z2594,Z7101,Z2594,Z2594⟩,⟨Z3595,(R (R Z7760 u108 108) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,(R Z5516 u90 90),Z1063,Z1063⟩,⟨Z2065,(R Z6514 u108 108),Z2065,Z2065⟩,⟨(R u122 Z2997 122),Z7241,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u68 Z397 68),(R (R Z4539 u32 32) u96 96),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨Z1274,(R (R Z5745 u32 32) u96 96),Z1274,Z1274⟩,⟨Z2230,(R Z6668 u118 118),Z2230,Z2230⟩,⟨Z3213,(R Z7451 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z657 79),Z5066,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1499,(R Z6056 u70 70),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6977 u70 70) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3415,Z7669,Z3415,Z3415⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5292,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1835 36),(R Z6222 u116 116),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2666 36),Z7122,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3663⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3886,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1086,(R Z5572 u90 90),Z1086,Z1086⟩,⟨Z2107,(R Z6551 u108 108),Z2107,Z2107⟩,⟨(R u63 Z3035 63),Z7274,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z459,Z4694,Z459,Z459⟩,⟨Z1305,Z5828,Z1305,Z1305⟩,⟨Z2300,(R (R Z6703 u116 116) u118 118),Z2300,Z2300⟩,⟨(R u127 Z3250 127),Z7581,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z710,(R Z5111 u90 90),Z710,Z710⟩,⟨Z1546,(R (R Z6092 u70 70) u116 116),Z1546,Z1546⟩,⟨(R Z2503 u108 108),(R Z7002 u70 70),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3495,(R Z7692 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5329 u32 32) u90 90) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1907 102),(R Z6274 u108 108),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2775,(R Z7149 u116 116),Z2775,Z2775⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4173,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1127 u70 70) u118 118),(R (R Z5655 u32 32) u96 96),(R (R Z1127 u70 70) u118 118),(R (R Z1127 u70 70) u118 118)⟩,⟨Z2135,Z6587,Z2135,Z2135⟩,⟨(R Z3093 u58 58),Z7334,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R Z510 u90 90),Z4793,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1390,Z5854,Z1390,Z1390⟩,⟨Z2352,(R Z6902 u70 70),Z2352,Z2352⟩,⟨(R u63 Z3266 63),(R Z7618 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z737 15),Z5168,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6136,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),Z7040,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3553,(R Z7723 u108 108),Z3553,Z3553⟩⟩,⟨⟨Z964,Z5404,Z964,Z964⟩,⟨Z1989,Z6402,Z1989,Z1989⟩,⟨(R u127 Z2850 127),Z7179,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z5461 u32 32) u96 96),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u36 Z2037 36),Z6460,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2935 u58 58),(R Z7225 u118 118),(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1194 24),(R (R Z5733 u32 32) u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2180,(R Z6635 u108 108),Z2180,Z2180⟩,⟨(R u127 Z3164 127),(R Z7388 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4881,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1471,(R Z5942 u116 116),Z1471,Z1471⟩,⟨Z2386,(R (R Z6944 u70 70) u118 118),Z2386,Z2386⟩,⟨Z3326,(R Z7650 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z767 15),(R Z5232 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1814 u100 100),Z6194,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2632 113),Z7107,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3620,(R Z7779 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3873,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1071,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1071,Z1071⟩,⟨(R u102 Z2072 102),(R Z6522 u116 116),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u122 Z3008 122),(R Z7246 u118 118),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4546 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1283 u90 90),(R (R Z5749 u32 32) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2240 u108 108),(R (R Z6678 u108 108) u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u122 Z3222 122),(R Z7479 u108 108),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z669,Z5071,Z669,Z669⟩,⟨Z1507,(R Z6068 u70 70),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6984 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3451,Z7674,Z3451,Z3451⟩⟩,⟨⟨Z875,Z5296,Z875,Z875⟩,⟨Z1871,(R Z6228 u118 118),Z1871,Z1871⟩,⟨(R u49 Z2701 49),(R Z7126 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3996 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1090 24),(R Z5581 u90 90),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2112,(R Z6559 u116 116),Z2112,Z2112⟩,⟨(R u127 Z3050 127),(R Z7280 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4753,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1341,Z5834,Z1341,Z1341⟩,⟨Z2326,(R Z6888 u70 70),Z2326,Z2326⟩,⟨(R u127 Z3254 127),Z7588,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z720,(R (R Z5127 u32 32) u96 96),Z720,Z720⟩,⟨(R Z1550 u96 96),Z6103,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2514 49),(R Z7016 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3506,(R Z7700 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z936,(R (R Z5366 u32 32) u96 96),Z936,Z936⟩,⟨(R u102 Z1951 102),(R Z6286 u118 118),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2779 u38 38),(R Z7156 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4212 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1136 24),(R (R Z5659 u32 32) u96 96),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2140,(R Z6596 u118 118),Z2140,Z2140⟩,⟨(R Z3097 u58 58),Z7345,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u15 Z531 15),Z4807,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1396,Z5858,Z1396,Z1396⟩,⟨Z2360,(R Z6908 u70 70),Z2360,Z2360⟩,⟨(R u63 Z3272 63),(R (R Z7624 u108 108) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),Z5179,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6143,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),Z7045,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3569,(R Z7728 u118 118),Z3569,Z3569⟩⟩,⟨⟨Z969,Z5409,Z969,Z969⟩,⟨Z2004,Z6412,Z2004,Z2004⟩,⟨Z2860,Z7184,Z2860,Z2860⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3769,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z975 24),(R (R (R Z5420 u32 32) u90 90) u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2015,Z6422,Z2015,Z2015⟩,⟨(R u24 Z2875 24),Z7193,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4272 u32 32) u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1176 u88 88),Z5683,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2149,(R Z6611 u108 108),Z2149,Z2149⟩,⟨(R u63 Z3125 63),Z7355,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4847,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1420 u12 12) u32 32),Z5864,(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩,⟨(R Z2372 u38 38),(R Z6913 u70 70),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3296 127),Z7633,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z749 79),Z5185,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1756 102),(R Z6151 u108 108),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2547 49),(R Z7050 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3578,(R Z7749 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3831,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1048,Z5490,Z1048,Z1048⟩,⟨(R u36 Z2048 36),(R Z6483 u116 116),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2952 113),Z7231,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4522 u32 32) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1235,(R (R Z5738 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2191,(R Z6646 u118 118),Z2191,Z2191⟩,⟨Z3197,(R Z7429 u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z630 15),Z4894,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1482,(R Z6036 u70 70),Z1482,Z1482⟩,⟨(R u102 Z2391 102),(R (R Z6968 u70 70) u116 116),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3375,Z7661,Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5262 u32 32) u96 96),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 Z1821 36),Z6202,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2645 u116 116),(R Z7113 u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3641,(R (R Z7825 u108 108) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1077 24),(R (R (R Z5540 u32 32) u90 90) u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2089,Z6538,Z2089,Z2089⟩,⟨(R u122 (R Z3016 u90 90) 122),(R Z7254 u116 116),(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨(R u65 Z441 65),Z4636,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1291,Z5818,Z1291,Z1291⟩,⟨Z2248,(R (R Z6684 u108 108) u118 118),Z2248,Z2248⟩,⟨(R u63 Z3237 63),Z7570,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z690,Z5087,Z690,Z690⟩,⟨Z1518,(R Z6080 u70 70),Z1518,Z1518⟩,⟨Z2475,(R (R Z6989 u70 70) u116 116),Z2475,Z2475⟩,⟨Z3464,(R (R Z7680 u108 108) u118 118),Z3464,Z3464⟩⟩,⟨⟨Z889,Z5303,Z889,Z889⟩,⟨(R Z1894 u38 38),Z6248,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2739 113),Z7133,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3686⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z4034,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1095,(R (R Z5602 u32 32) u96 96),Z1095,Z1095⟩,⟨Z2121,Z6570,Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R Z7288 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4766,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1367,Z5845,Z1367,Z1367⟩,⟨Z2343,(R Z6894 u70 70),Z2343,Z2343⟩,⟨(R u127 Z3259 127),Z7598,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5143 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6119,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z7027 u70 70) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3536,(R Z7709 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z948,(R (R Z5371 u32 32) u96 96),Z948,Z948⟩,⟨(R u102 (R Z1972 u70 70) 102),Z6316,(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u127 Z2834 127),(R (R Z7165 u108 108) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z983 24),(R (R Z5443 u32 32) u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2025,(R Z6432 u108 108),Z2025,Z2025⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z7215,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z300,Z4298,Z300,Z300⟩,⟨Z1181,(R (R Z5726 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2167,(R Z6619 u116 116),Z2167,Z2167⟩,⟨(R u63 Z3140 63),(R Z7367 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4854 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u76 Z1440 76),Z5868,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u102 Z2379 102),(R Z6921 u70 70),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3318,(R Z7640 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),Z5190,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1771 36),(R Z6158 u116 116),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z7098,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3589,(R Z7756 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨Z1057,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1057,Z1057⟩,⟨(R u102 Z2059 102),Z6495,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2958 113),(R Z7235 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4532 u32 32) u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1259,(R (R Z5742 u32 32) u96 96),Z1259,Z1259⟩,⟨Z2212,(R Z6656 u108 108),Z2212,Z2212⟩,⟨(R Z3203 u58 58),(R Z7442 u118 118),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u79 Z647 79),Z4899,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1495,(R Z6044 u70 70),Z1495,Z1495⟩,⟨Z2397,(R Z6974 u70 70),Z2397,Z2397⟩,⟨Z3392,(R Z7665 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5266 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1829 36),(R Z6214 u108 108),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u36 Z2663 36),Z7118,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3656,(R (R Z7843 u108 108) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3883,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,(R Z5563 u90 90),Z1082,Z1082⟩,⟨Z2102,Z6544,Z2102,Z2102⟩,⟨(R u63 Z3023 63),(R Z7263 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4678,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1299,Z5824,Z1299,Z1299⟩,⟨(R u36 Z2256 36),(R Z6695 u118 118),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3247 63),(R Z7575 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z703,(R (R (R Z5104 u32 32) u90 90) u96 96),Z703,Z703⟩,⟨Z1534,(R Z6088 u70 70),Z1534,Z1534⟩,⟨Z2479,(R (R Z6996 u70 70) u108 108),Z2479,Z2479⟩,⟨Z3489,Z7688,Z3489,Z3489⟩⟩,⟨⟨(R Z912 u90 90),Z5309,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u102 Z1901 102),Z6256,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2750 u118 118),(R Z7142 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4146 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5606 u32 32) u96 96),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2131,(R Z6582 u108 108),Z2131,Z2131⟩,⟨Z3081,(R Z7329 u116 116),Z3081,Z3081⟩⟩,⟨⟨(R u76 Z498 76),Z4781,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1383,Z5850,Z1383,Z1383⟩,⟨Z2348,(R (R Z6898 u70 70) u116 116),Z2348,Z2348⟩,⟨(R u127 Z3263 127),Z7614,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z5147 u32 32) u96 96),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6131,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),(R (R Z7032 u70 70) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3546,(R Z7716 u118 118),Z3546,Z3546⟩⟩,⟨⟨Z952,Z5399,Z952,Z952⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u118 118),(R Z6338 u116 116),(R (R u102 (R Z1976 u70 70) 102) u118 118),(R (R u102 (R Z1976 u70 70) 102) u118 118)⟩,⟨(R u127 Z2846 127),Z7176,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R (R Z5458 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2030,Z6454,Z2030,Z2030⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z7221,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4327 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1188 24),(R (R Z5730 u32 32) u96 96),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2171,(R Z6624 u118 118),Z2171,Z2171⟩,⟨(R u127 Z3154 127),(R Z7380 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4858 u32 32) u96 96),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1468,Z5872,Z1468,Z1468⟩,⟨(R u102 Z2383 102),(R Z6936 u70 70),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3322,Z7646,Z3322,Z3322⟩⟩,⟨⟨Z758,Z5205,Z758,Z758⟩,⟨Z1808,(R Z6164 u118 118),Z1808,Z1808⟩,⟨(R u49 Z2597 49),(R Z7102 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3596,(R (R Z7761 u108 108) u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1064,Z1064⟩,⟨Z2066,(R Z6515 u108 108),Z2066,Z2066⟩,⟨(R u122 Z3002 122),(R Z7243 u108 108),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4540 u32 32) u96 96),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1277,(R (R Z5746 u32 32) u96 96),Z1277,Z1277⟩,⟨(R Z2236 u108 108),(R Z6674 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u122 Z3215 122),(R Z7458 u116 116),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u79 Z658 79),Z5068,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,(R Z6060 u70 70),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6978 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3417,(R Z7670 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5293,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 (R Z1840 u4 4) 36),(R Z6223 u116 116),(R u36 (R Z1840 u4 4) 36),(R u36 (R Z1840 u4 4) 36)⟩,⟨(R u36 Z2667 36),(R Z7123 u108 108),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3930 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1087 24),(R Z5573 u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2108,(R Z6552 u108 108),Z2108,Z2108⟩,⟨(R u63 Z3037 63),(R Z7275 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z465,Z4696,Z465,Z465⟩,⟨(R Z1310 u58 58),Z5831,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2312,(R (R Z6704 u116 116) u118 118),Z2312,Z2312⟩,⟨(R u127 Z3251 127),(R Z7583 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z716,(R Z5114 u90 90),Z716,Z716⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z6094 u70 70) u118 118),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2504,(R (R Z7004 u70 70) u108 108),Z2504,Z2504⟩,⟨Z3496,(R Z7694 u116 116),Z3496,Z3496⟩⟩,⟨⟨Z917,(R (R Z5341 u32 32) u96 96),Z917,Z917⟩,⟨Z1911,(R Z6276 u108 108),Z1911,Z1911⟩,⟨(R Z2776 u38 38),(R Z7150 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4174,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R Z5656 u32 32) u96 96),(R (R (R Z1128 u70 70) u88 88) u118 118),(R (R (R Z1128 u70 70) u88 88) u118 118)⟩,⟨Z2136,Z6588,Z2136,Z2136⟩,⟨(R Z3094 u58 58),(R Z7338 u108 108),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z512,Z4795,Z512,Z512⟩,⟨Z1392,Z5855,Z1392,Z1392⟩,⟨Z2354,(R Z6905 u70 70),Z2354,Z2354⟩,⟨(R u63 Z3267 63),(R Z7620 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z741 15),Z5174,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6138,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z7041,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3563,(R (R Z7724 u108 108) u116 116),Z3563,Z3563⟩⟩,⟨⟨Z965,Z5405,Z965,Z965⟩,⟨Z1990,Z6407,Z1990,Z1990⟩,⟨(R u127 Z2852 127),Z7180,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5462 u32 32) u96 96),Z1023,Z1023⟩,⟨Z2038,(R Z6474 u108 108),Z2038,Z2038⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7227,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4426 u32 32) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1195 24),(R (R Z5734 u32 32) u96 96),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u122 Z2181 122),(R Z6636 u108 108),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3165 127),(R (R Z7389 u108 108) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z618,Z4885,Z618,Z618⟩,⟨Z1478,(R Z6030 u70 70),Z1478,Z1478⟩,⟨Z2387,(R Z6959 u70 70),Z2387,Z2387⟩,⟨Z3327,Z7652,Z3327,Z3327⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5236 u32 32) u96 96),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1815 u100 100),Z6195,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2633 113),Z7108,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3632,(R Z7787 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3874,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1072,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1072,Z1072⟩,⟨Z2076,(R Z6524 u116 116),Z2076,Z2076⟩,⟨(R u122 Z3012 122),Z7248,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4548 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1285 u90 90),(R (R Z5750 u32 32) u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2241,(R (R Z6679 u108 108) u116 116),Z2241,Z2241⟩,⟨(R Z3227 u118 118),(R (R Z7480 u108 108) u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z671,Z5072,Z671,Z671⟩,⟨Z1508,(R Z6070 u70 70),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6985 u70 70),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3452,(R Z7675 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z885,Z5297,Z885,Z885⟩,⟨Z1885,Z6234,Z1885,Z1885⟩,⟨(R u49 Z2706 49),Z7128,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4006 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1091 24),(R Z5583 u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2113,(R Z6560 u116 116),Z2113,Z2113⟩,⟨(R u127 Z3051 127),(R Z7283 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4757 u32 32) u96 96),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1343,Z5839,Z1343,Z1343⟩,⟨Z2327,(R Z6889 u70 70),Z2327,Z2327⟩,⟨(R u127 Z3255 127),Z7590,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z721 u70 70),Z5134,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1552 u90 90) u96 96),Z6104,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2518 49),(R (R Z7017 u70 70) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3517,Z7701,Z3517,Z3517⟩⟩,⟨⟨Z937,(R (R Z5367 u32 32) u96 96),Z937,Z937⟩,⟨(R u102 Z1952 102),Z6310,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2806,Z7159,Z2806,Z2806⟩,Z3724⟩⟩,⟨⟨⟨(R Z244 u70 70),Z4250,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1155,(R (R Z5660 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2141,Z6602,Z2141,Z2141⟩,⟨(R u122 Z3101 122),Z7349,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4810,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1398,Z5859,Z1398,Z1398⟩,⟨Z2361,(R Z6909 u70 70),Z2361,Z2361⟩,⟨(R u127 Z3291 127),(R (R Z7625 u108 108) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z745 79),Z5181,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,Z6144,Z1712,Z1712⟩,⟨Z2541,Z7046,Z2541,Z2541⟩,⟨Z3570,(R (R Z7730 u116 116) u118 118),Z3570,Z3570⟩⟩,⟨⟨Z970,Z5411,Z970,Z970⟩,⟨Z2006,Z6414,Z2006,Z2006⟩,⟨(R u24 Z2863 24),(R Z7185 u116 116),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3771,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z977 24),(R Z5428 u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2016,Z6428,Z2016,Z2016⟩,⟨(R u24 Z2878 24),(R Z7197 u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z271 u38 38),Z4282,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1177 u88 88),Z5689,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2151,(R Z6612 u108 108),Z2151,Z2151⟩,⟨(R u63 Z3127 63),(R Z7357 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4851 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u76 Z1428 76),Z5865,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2375,(R (R Z6914 u70 70) u116 116),Z2375,Z2375⟩,⟨(R u127 Z3298 127),Z7635,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z750 79),Z5187,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1762 u100 100),(R Z6152 u108 108),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2548 49),(R Z7051 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3579,(R Z7751 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1051,Z5499,Z1051,Z1051⟩,⟨(R u36 Z2049 36),(R Z6484 u116 116),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2953 113),Z7232,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4524 u32 32) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1236,(R (R Z5739 u32 32) u96 96),Z1236,Z1236⟩,⟨Z2203,(R Z6648 u118 118),Z2203,Z2203⟩,⟨(R Z3198 u58 58),Z7430,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z634 15),Z4895,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1483,(R Z6038 u70 70),Z1483,Z1483⟩,⟨(R u102 Z2392 102),(R (R Z6969 u70 70) u118 118),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3376,(R Z7662 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5263 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 Z1823 36),Z6203,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2653 36),Z7114,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3644,(R Z7827 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R u24 Z1078 24),(R (R (R Z5541 u32 32) u90 90) u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2090,Z6539,Z2090,Z2090⟩,⟨(R u122 (R Z3017 u90 90) 122),(R Z7255 u118 118),(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4638,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1293,Z5819,Z1293,Z1293⟩,⟨(R u36 Z2250 36),(R Z6690 u116 116),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3239 63),Z7571,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z691,(R Z5088 u90 90),Z691,Z691⟩,⟨Z1519,(R (R Z6082 u70 70) u108 108),Z1519,Z1519⟩,⟨Z2476,(R (R Z6990 u70 70) u118 118),Z2476,Z2476⟩,⟨Z3465,(R Z7682 u116 116),Z3465,Z3465⟩⟩,⟨⟨Z902,Z5304,Z902,Z902⟩,⟨(R Z1896 u38 38),Z6250,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2743 113),(R Z7134 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z4036,(R u76 (R u68 Z184 68) 76),(R u76 (R u68 Z184 68) 76)⟩,⟨Z1096,(R (R Z5603 u32 32) u96 96),Z1096,Z1096⟩,⟨Z2122,Z6572,Z2122,Z2122⟩,⟨(R u127 Z3063 127),(R (R Z7290 u116 116) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z489 76),Z4767,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1369,Z5847,Z1369,Z1369⟩,⟨Z2344,(R Z6895 u70 70),Z2344,Z2344⟩,⟨(R u127 Z3260 127),Z7608,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5144 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6122,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),(R (R (R Z7028 u70 70) u108 108) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3538,(R Z7713 u108 108),Z3538,Z3538⟩⟩,⟨⟨Z949,(R (R Z5372 u32 32) u96 96),Z949,Z949⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u118 118),Z6322,(R (R u102 (R Z1973 u70 70) 102) u118 118),(R (R u102 (R Z1973 u70 70) 102) u118 118)⟩,⟨(R u127 Z2837 127),(R Z7167 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,Z5451,Z985,Z985⟩,⟨Z2027,(R Z6438 u116 116),Z2027,Z2027⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z7216,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z305 15),Z4300,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u24 Z1183 24),(R (R Z5727 u32 32) u96 96),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u122 Z2168 122),(R Z6620 u116 116),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u127 Z3151 127),(R Z7374 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R (R Z4855 u32 32) u96 96),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5869,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2380,(R (R Z6929 u70 70) u116 116),Z2380,Z2380⟩,⟨Z3319,Z7643,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z754 79),Z5191,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1772 36),(R Z6159 u116 116),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z7099,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3591,(R Z7757 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1058,(R Z5514 u90 90),Z1058,Z1058⟩,⟨(R u102 Z2060 102),Z6500,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u122 Z2992 122),(R Z7236 u118 118),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z375 u4 4),(R (R Z4536 u32 32) u96 96),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1260,(R (R Z5743 u32 32) u96 96),Z1260,Z1260⟩,⟨Z2214,Z6659,Z2214,Z2214⟩,⟨(R u122 Z3209 122),Z7446,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z648 79),Z4900,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1496,(R Z6050 u70 70),Z1496,Z1496⟩,⟨Z2401,(R Z6975 u70 70),Z2401,Z2401⟩,⟨Z3395,Z7667,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5267 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1830 36),(R Z6216 u108 108),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2664 36),Z7120,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3658,(R (R (R Z7846 u108 108) u116 116) u118 118),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3884,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1083,(R Z5568 u90 90),Z1083,Z1083⟩,⟨Z2104,Z6547,Z2104,Z2104⟩,⟨(R u63 Z3024 63),(R Z7269 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4681,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1300,Z5825,Z1300,Z1300⟩,⟨(R u36 Z2259 36),(R Z6696 u118 118),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3248 127),(R Z7576 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z704,(R Z5108 u90 90),Z704,Z704⟩,⟨Z1535,(R (R Z6090 u70 70) u116 116),Z1535,Z1535⟩,⟨(R Z2501 u108 108),(R (R Z6998 u70 70) u116 116),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3491,Z7690,Z3491,Z3491⟩⟩,⟨⟨Z913,Z5310,Z913,Z913⟩,⟨(R u102 Z1905 102),Z6260,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2755,Z7146,Z2755,Z2755⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4148 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R Z5607 u32 32) u96 96),(R (R (R Z1125 u70 70) u88 88) u118 118),(R (R (R Z1125 u70 70) u88 88) u118 118)⟩,⟨Z2133,(R Z6583 u108 108),Z2133,Z2133⟩,⟨Z3091,Z7332,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4788 u32 32) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1388,Z5851,Z1388,Z1388⟩,⟨Z2349,(R (R Z6899 u70 70) u118 118),Z2349,Z2349⟩,⟨Z3264,(R Z7615 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z734 15),Z5166,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6132,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),(R (R (R Z7034 u70 70) u116 116) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3547,(R Z7718 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z960,Z5400,Z960,Z960⟩,⟨Z1977,(R Z6342 u118 118),Z1977,Z1977⟩,⟨(R u127 Z2847 127),Z7177,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3814,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R (R Z5459 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u36 Z2035 36),Z6455,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2912,(R Z7222 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4328 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1189 24),(R (R Z5731 u32 32) u96 96),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u122 Z2172 122),Z6631,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3162 127),(R Z7383 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4879,(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1469,Z5890,Z1469,Z1469⟩,⟨Z2384,(R Z6937 u70 70),Z2384,Z2384⟩,⟨Z3323,(R Z7647 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5211 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),Z6170,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2598 49),(R Z7104 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3604,(R (R Z7766 u116 116) u118 118),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,(R Z5528 u90 90),Z1065,Z1065⟩,⟨(R u102 Z2070 102),Z6518,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u122 Z3003 122),Z7244,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨Z406,(R (R Z4542 u32 32) u96 96),Z406,Z406⟩,⟨Z1280,(R (R Z5747 u32 32) u96 96),Z1280,Z1280⟩,⟨(R Z2237 u108 108),(R Z6675 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u122 Z3216 122),(R Z7459 u118 118),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u79 Z659 79),Z5069,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1505,(R Z6062 u70 70),Z1505,Z1505⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6979 u70 70) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3418,(R Z7671 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5294,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 (R Z1843 u4 4) 36),(R Z6224 u116 116),(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨Z2669,Z7124,Z2669,Z2669⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3980,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1088 24),(R Z5577 u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2109,Z6555,Z2109,Z2109⟩,⟨(R u127 Z3045 127),(R Z7276 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z478,Z4710,Z478,Z478⟩,⟨(R Z1311 u58 58),Z5832,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2318,(R Z6884 u70 70),Z2318,Z2318⟩,⟨(R u127 Z3252 127),Z7584,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z5116 u32 32) u96 96),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z6095 u70 70) u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2505 u108 108),(R (R Z7006 u70 70) u116 116),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3498,Z7697,Z3498,Z3498⟩⟩,⟨⟨Z922,(R (R Z5352 u32 32) u96 96),Z922,Z922⟩,⟨Z1913,Z6278,Z1913,Z1913⟩,⟨(R Z2777 u38 38),Z7154,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4190,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1129,(R (R Z5657 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2137,(R Z6592 u116 116),Z2137,Z2137⟩,⟨(R Z3095 u58 58),Z7339,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u15 Z524 15),Z4796,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1393,Z5856,Z1393,Z1393⟩,⟨Z2355,(R Z6906 u70 70),Z2355,Z2355⟩,⟨(R u63 Z3269 63),(R Z7621 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),Z5176,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6139,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z7042,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3564,(R (R Z7725 u108 108) u118 118),Z3564,Z3564⟩⟩,⟨⟨Z966,Z5406,Z966,Z966⟩,⟨Z2001,Z6410,Z2001,Z2001⟩,⟨Z2855,Z7181,Z2855,Z2855⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R (R Z5463 u32 32) u96 96),Z1025,Z1025⟩,⟨Z2039,(R Z6475 u108 108),Z2039,Z2039⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7228,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4428 u32 32) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1198 24),(R (R Z5735 u32 32) u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u122 Z2182 122),Z6639,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3166 127),(R Z7392 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4886,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1479,(R Z6031 u70 70),Z1479,Z1479⟩,⟨(R u102 Z2388 102),(R Z6961 u70 70),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3328,Z7653,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5247 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1817,Z6196,Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z7110,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3635,(R (R Z7788 u108 108) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3875,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1074,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1074,Z1074⟩,⟨(R Z2081 u100 100),(R Z6527 u118 118),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u122 (R Z3013 u90 90) 122),Z7250,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4550 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1286 u90 90),(R (R Z5751 u32 32) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2243,(R (R Z6680 u108 108) u116 116),Z2243,Z2243⟩,⟨(R u63 Z3232 63),(R (R Z7481 u108 108) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z682,(R (R Z5077 u32 32) u96 96),Z682,Z682⟩,⟨Z1509,(R Z6071 u70 70),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6986 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,(R Z7676 u118 118),Z3456,Z3456⟩⟩,⟨⟨Z886,Z5299,Z886,Z886⟩,⟨Z1886,Z6242,Z1886,Z1886⟩,⟨(R u49 Z2707 49),Z7130,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),(R (R Z4008 u32 32) u96 96),(R u76 (R u68 Z172 68) 76),(R u76 (R u68 Z172 68) 76)⟩,⟨(R u24 Z1092 24),(R (R Z5587 u32 32) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2115,(R Z6562 u118 118),Z2115,Z2115⟩,⟨(R u127 Z3056 127),(R (R Z7284 u108 108) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4763,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1344,Z5840,Z1344,Z1344⟩,⟨Z2328,(R Z6890 u70 70),Z2328,Z2328⟩,⟨(R u127 Z3256 127),(R Z7592 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z722 u70 70),Z5137,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6106,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2519 49),(R Z7018 u70 70),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3519,(R Z7702 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z939,(R (R Z5368 u32 32) u96 96),Z939,Z939⟩,⟨(R u102 Z1955 102),Z6311,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2814 63),(R Z7161 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3733⟩⟩,⟨⟨⟨Z249,Z4262,Z249,Z249⟩,⟨Z1167,(R (R Z5661 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2143,Z6607,Z2143,Z2143⟩,⟨(R u122 Z3110 122),(R Z7350 u116 116),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1403,Z5860,Z1403,Z1403⟩,⟨Z2364,(R Z6910 u70 70),Z2364,Z2364⟩,⟨(R u127 Z3292 127),(R Z7627 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z746 79),Z5182,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1726 36),Z6147,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2542 49),Z7047,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3572,Z7734,Z3572,Z3572⟩⟩,⟨⟨(R u24 Z971 24),Z5412,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2007,Z6416,Z2007,Z2007⟩,⟨Z2871,(R Z7186 u118 118),Z2871,Z2871⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29994 ok29994)
