import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s29241 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539313) (lf 115454627168336) (lf 155653)) (node (lf 30239321546759) (lf 963856090218020892) (lf 30239321546759) (lf 30239321546759)) (node (lf 7315529803) (lf 12817956876) (lf 7315529803) (lf 7315529803)) (node (lf 16846332147) (lf 74772696924168) (lf 16846332147) (lf 16846332147))) (node (node (lf 900803498022609028) (lf 14631067738) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 102816619602099) (lf 138550143057966) (lf 102816619602099) (lf 102816619602099)) (node (lf 16376365252) (lf 945860936248999974) (lf 16376365252) (lf 16376365252)) (node (lf 16846250171) (lf 127550597431308) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182836929063844724740) (lf 837748699823554576) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136281) (lf 8264979113515059462196) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 1004413780731969604) (lf 778327) (lf 778327)) (node (lf 141304157569248) (lf 8560280133385698639910) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 85837127663781805736280084) (lf 1134990677303099416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 8855401038958056620110) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 134148204101727) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440961) (lf 101160975990840) (lf 3440961) (lf 3440961)))) (node (node (node (lf 73733) (lf 3416479) (lf 1099005860212736104) (lf 73733)) (node (lf 8486322024707295297670) (lf 14630469672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315431437) (lf 12818513932) (lf 7315431437) (lf 7315431437)) (node (lf 13724918087124272316468) (lf 5905743884) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9887580933094851559428) (lf 123158725419104) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538661834773) (lf 12214796342) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332287348761) (lf 105014769614890) (lf 53332287348761) (lf 53332287348761)) (node (lf 139105067049149) (lf 103359462211604) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429905047) (lf 8265105194513416765456) (lf 14429905047) (lf 14429905047)) (node (lf 12416630936) (lf 8043708257722201391158) (lf 12416630936) (lf 12416630936)) (node (lf 843877) (lf 1004418178912763974) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 8560118010396182773810) (lf 3490065) (lf 3490065))) (node (node (lf 778263) (lf 1008889887468552216) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 9298167937122211463254) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 891787497707831304) (lf 7315742795) (lf 7315742795)) (node (lf 3359055) (lf 882808886963765308) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 89620398735384) (lf 4765048839) (lf 4765048839)) (node (lf 129205167055019) (lf 1135009369000722472) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998018190) (lf 107764957872148) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986798679) (lf 990893079265738764) (lf 7986798679) (lf 7986798679))) (node (node (lf 13892706443) (lf 684626312492679184) (lf 13892706443) (lf 13892706443)) (node (lf 134152768102578) (lf 13826064462) (lf 134152768102578) (lf 134152768102578)) (node (lf 121510733373595) (lf 122607492759602) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 7248478228) (lf 974959) (lf 974959))) (node (node (lf 101715094462601) (lf 109961363652632) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001260044443) (lf 13422755904) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 14965997648) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 97862441107506) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627507527822) (lf 10469507100) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023060679) (lf 122609640030271) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584210991) (lf 6936741458422261956616) (lf 7584210991) (lf 7584210991)) (node (lf 3342681) (lf 8117513251714218213436) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9739988966106397196292) (lf 13087211560) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452263) (lf 1135024762163740712) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 134155384815636) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955258445950812216) (lf 1098986069003108364) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3422724115) (lf 963849490866176016) (lf 3422724115) (lf 3422724115)) (node (lf 135801968320663) (lf 123159932829786) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 122607895412792) (lf 6510321693) (lf 6510321693)) (node (lf 1958079) (lf 7231970444888118886438) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 10201530392) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 1008919579651211342) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443547845) (lf 1099000918718709842) (lf 16443547845) (lf 16443547845)) (node (lf 3522863) (lf 846777890384609336) (lf 3522863) (lf 3522863))) (node (node (lf 15100813457) (lf 963856087936139292) (lf 15100813457) (lf 15100813457)) (node (lf 127556839309448) (lf 882780300131205128) (lf 127556839309448) (lf 127556839309448)) (node (lf 13577380161132323242088) (lf 846751502642413576) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3228003) (lf 990899676335702084) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 7248478288) (lf 1106053)) (node (lf 56628540137479) (lf 9298167905236374257692) (lf 56628540137479) (lf 56628540137479)) (node (lf 5033730061) (lf 105015306240012) (lf 5033730061) (lf 5033730061)) (node (lf 16577880243) (lf 990866690986934280) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033287691) (lf 1335416) (lf 5033287691) (lf 5033287691)) (node (lf 133602810945683) (lf 13423247412) (lf 133602810945683) (lf 133602810945683)) (node (lf 47834326425623) (lf 990896932522786854) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732084797) (lf 846774590507466772) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3691192343) (lf 79172890787856) (lf 3691192343) (lf 3691192343)) (node (lf 31339638497305) (lf 98964100087860) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827031) (lf 1004418178778546244) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 828755795293700138) (lf 3285391) (lf 3285391))) (node (node (lf 103364831715482) (lf 1008916277895102488) (lf 103364831715482) (lf 103364831715482)) (node (lf 11806492703664705601592) (lf 981897976518230094) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860044900) (lf 828737101985054728) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3547567) (lf 1098979471933440056) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174537) (lf 16912449576) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 122610311200780) (lf 1695823) (lf 1695823)) (node (lf 139104664576181) (lf 91264834125836) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3154255887) (lf 1080977171206242382) (lf 3154255887) (lf 3154255887)) (node (lf 4094107701) (lf 123157785346106) (lf 4094107701) (lf 4094107701)) (node (lf 1549291054346977304) (lf 1004403883919212594) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 139104664395965) (lf 1098981670956531732) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 31337759301653) (lf 1008885489422041104) (lf 31337759301653) (lf 31337759301653)) (node (lf 33539064422427) (lf 8265123229802647207990) (lf 33539064422427) (lf 33539064422427)) (node (lf 843843) (lf 1044943972181205062) (lf 843843) (lf 843843)) (node (lf 3293461) (lf 9002857882564526833714) (lf 3293461) (lf 3293461))) (node (node (lf 1319055) (lf 837755296490520604) (lf 1319055) (lf 1319055)) (node (lf 15369543813) (lf 1080983765390327898) (lf 15369543813) (lf 15369543813)) (node (lf 16040943787) (lf 1044909887320129544) (lf 16040943787) (lf 16040943787)) (node (lf 3539279) (lf 891816086218522684) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208302727) (lf 89620666974236) (lf 11208302727) (lf 11208302727)) (node (lf 1053944579064422562) (lf 8053588008) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62128917192783) (lf 122609103093780) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781975) (lf 882808885621522444) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 8855121781696298680336) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 16107765872) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191345281055680184474) (lf 882806688410271800) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 1099005860212703252) (lf 2105595) (lf 2105595))) (node (node (lf 101165808427158) (lf 1134990677302902808) (lf 101165808427158) (lf 101165808427158)) (node (lf 9224227824150619963546) (lf 113257751363648) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 127558314950736) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 1098976173398556722) (lf 3309861) (lf 3309861))) (node (node (lf 6509830173) (lf 119857237147676) (lf 6509830173) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 122604673400840) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194347) (lf 765686710691774472) (lf 16175194347) (lf 16175194347)) (node (lf 3490139) (lf 103361341489212) (lf 3490139) (lf 3490139)))) (node (node (node (lf 84122371432583) (lf 12080930868) (lf 84122371432583) (lf 84122371432583)) (node (lf 1966254) (lf 1135030259721961512) (lf 1966254) (lf 1966254)) (node (lf 14698569875) (lf 860288695038050342) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 990902974870536204) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 98965710602256) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 15033368672) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218715) (lf 1004411581171810364) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067569) (lf 8560136018197622521894) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 7896017195049270280216) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 1080981571735781462) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274535) (lf 127550328922200) (lf 7047274535) (lf 7047274535)) (node (lf 3359031) (lf 846777892263657528) (lf 3359031) (lf 3359031))) (node (node (lf 1466531) (lf 1134992876326354972) (lf 1466531) (lf 1466531)) (node (lf 50033081278475) (lf 945830694914506760) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132188991568) (lf 9002857859474782650376) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3178857) (lf 107759388000324) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138823) (lf 3408249) (lf 127550597431376) (lf 1138823)) (node (lf 10847144912192706764806) (lf 11677319208) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6241787973) (lf 107758515421196) (lf 6241787973) (lf 6241787973)) (node (lf 9224480056519836713138) (lf 8560280116893024223240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476885643) (lf 102265520652346) (lf 11476885643) (lf 11476885643)) (node (lf 6863008549520194945170) (lf 12080578612) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 105014501408806) (lf 118211661586583) (lf 118211661586583)) (node (lf 68726792364093) (lf 1098976173398310932) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268893331) (lf 1008916277358231568) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023593) (lf 8265069185507607035956) (lf 66524816023593) (lf 66524816023593)) (node (lf 106390194929471084095537184) (lf 990899676537126980) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3178761) (lf 882798990822244394) (lf 3178761) (lf 3178761))) (node (node (lf 120958896808090) (lf 8265069170114444247064) (lf 120958896808090) (lf 120958896808090)) (node (lf 565315) (lf 9298167932724164952142) (lf 565315) (lf 565315)) (node (lf 132506789388489) (lf 74772696367112) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293509) (lf 8560280143281303289912) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 7046766601) (lf 963869282075574312) (lf 7046766601) (lf 7046766601)) (node (lf 100949364644900102929465358) (lf 14966161420) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549813) (lf 93463857414156) (lf 16980549813) (lf 16980549813))) (node (node (lf 3154239495) (lf 1008926174237950042) (lf 3154239495) (lf 3154239495)) (node (lf 7852236853) (lf 1638464) (lf 7852236853) (lf 7852236853)) (node (lf 51133398278219) (lf 1004410480989077554) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606779068) (lf 108857020432404) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 48929945329673) (lf 6862891440528599253016) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916399648939) (lf 1135009369000771642) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925349) (lf 111063492919370) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 9002902918560800620594) (lf 3391773) (lf 3391773))) (node (node (lf 1269903) (lf 981870486713860124) (lf 1269903) (lf 1269903)) (node (lf 56630687883271) (lf 1135030259722158176) (lf 56630687883271) (lf 56630687883271)) (node (lf 1126030764498567338) (lf 6936723444023752441864) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3293523) (lf 909830486070214716) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208417415) (lf 1134996726765027356) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 131954818023464) (lf 1433647) (lf 1433647)) (node (lf 6510223377) (lf 122609640030228) (lf 6510223377) (lf 6510223377)) (node (lf 66528440295513) (lf 1044938474622779404) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10035389073414974177288) (lf 6862891436130552741904) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107957911) (lf 123159127523406) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 101161445752888) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 6936777503711955402790) (lf 2105535) (lf 2105535))) (node (node (lf 1269787) (lf 102264782405656) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 117655797940288) (lf 35738222026781) (lf 35738222026781)) (node (lf 860261) (lf 134148203995216) (lf 860261) (lf 860261)) (node (lf 3162411) (lf 990889780731117618) (lf 3162411) (lf 3162411))) (node (node (lf 4362346513) (lf 138548935098396) (lf 4362346513) (lf 4362346513)) (node (lf 128106595147973) (lf 122604673466376) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943823) (lf 6936804508817045258248) (lf 16040943823) (lf 16040943823)) (node (lf 3408225) (lf 1044938474891575356) (lf 3408225) (lf 3408225)))) (node (node (node (lf 110510650499205) (lf 12483584058) (lf 110510650499205) (lf 110510650499205)) (node (lf 1966224) (lf 98967723868206) (lf 1966224) (lf 1966224)) (node (lf 14832787653) (lf 882810541465698342) (lf 14832787653) (lf 14832787653)) (node (lf 8255135803) (lf 120952453726220) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161436819) (lf 117657408552976) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813353) (lf 16912449656) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980386013) (lf 990895278490615868) (lf 16980386013) (lf 16980386013)) (node (lf 8658034785) (lf 945847186716491814) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537051025429) (lf 7600878297068635340824) (lf 33537051025429) (lf 33537051025429)) (node (lf 1135011022429913244) (lf 119860190183514) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15638257863) (lf 134153237332056) (lf 15638257863) (lf 15638257863)) (node (lf 3277113) (lf 8117450199120411656248) (lf 3277113) (lf 3277113))) (node (node (lf 160535408967720) (lf 1080973872201596956) (lf 160535408967720) (lf 160535408967720)) (node (lf 129207314768011) (lf 122604674023432) (lf 129207314768011) (lf 129207314768011)) (node (lf 1990771) (lf 7453376393276635529224) (lf 1990771) (lf 1990771)) (node (lf 3342697) (lf 1098986069003436100) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335435) (lf 3539321) (lf 120953527566424) (lf 1335435)) (node (lf 819750800901554310) (lf 524328) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6241787917) (lf 14965932044) (lf 6241787917) (lf 6241787917)) (node (lf 68727597867061) (lf 1098953083654602760) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944059559947) (lf 13087211584) (lf 15944059559947) (lf 15944059559947)) (node (lf 8929061901273685835922) (lf 13423263798) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1108007568553951382) (lf 1099000915765919782) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672121417788) (lf 990893079265738772) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 8043708236831480463376) (lf 12282159251) (lf 12282159251)) (node (lf 101717107974297) (lf 100063611715638) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709958095008) (lf 122608700719172) (lf 123709958095008) (lf 123709958095008)) (node (lf 3244301) (lf 1098971775352045610) (lf 3244301) (lf 3244301))) (node (node (lf 778273) (lf 8855401009271242670104) (lf 778273) (lf 778273)) (node (lf 1614019) (lf 981902374564741206) (lf 1614019) (lf 1614019)) (node (lf 128108541542600) (lf 765686706262409224) (lf 128108541542600) (lf 128108541542600)) (node (lf 3260743) (lf 9003056044246666379320) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764803079) (lf 1008895936393117712) (lf 4764803079) (lf 4764803079)) (node (lf 1342130966965370923) (lf 109963377033256) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 131405532717199) (lf 122606686879764) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147507) (lf 882806686598234124) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956871) (lf 684626310882066448) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025331) (lf 15033172032) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510733439179) (lf 105015306551346) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 7248412692) (lf 1056879) (lf 1056879))) (node (node (lf 84628054252200188107210772) (lf 9297861658262689251352) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001394393259) (lf 113263120072768) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 115455096930384) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 8117477217419641045042) (lf 3408159) (lf 3408159))) (node (node (lf 1564823) (lf 1134992876326158364) (lf 1564823) (lf 1564823)) (node (lf 12027736550504384708614) (lf 122606687084582) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1957999) (lf 8560036922513145774088) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 1044938474622943292) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 13086752808) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 1080977167783411752) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668972421186) (lf 127550328922132) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528305946681) (lf 107758045659148) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9731956873) (lf 9664004112) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669463) (lf 123159664394326) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369947) (lf 122607895248952) (lf 8389369947) (lf 8389369947)) (node (lf 2023663) (lf 828753596270444582) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 117657945423896) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 131949449314368) (lf 68723570860061) (lf 68723570860061)) (node (lf 958565) (lf 122609640079442) (lf 958565) (lf 958565)) (node (lf 3326251) (lf 990889781804892210) (lf 3326251) (lf 3326251))) (node (node (lf 10805813393) (lf 8264952078723155656732) (lf 10805813393) (lf 10805813393)) (node (lf 127556839325892) (lf 860288693024784392) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040714415) (lf 8560117987306438590472) (lf 16040714415) (lf 16040714415)) (node (lf 3514795) (lf 8117477227315245695044) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7379382255801213173892) (lf 1638563) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 63225878454323) (lf 13423198254) (lf 63225878454323) (lf 63225878454323)) (node (lf 134155184259268) (lf 1004411579695415334) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980598971) (lf 120952453791756) (lf 16980598971) (lf 16980598971))) (node (node (lf 29138736029701) (lf 810727102059282448) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737953558553) (lf 8265123225404600696878) (lf 35737953558553) (lf 35737953558553)) (node (lf 1135030266232520860) (lf 891820484734795844) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657838145) (lf 91266713518118) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129237020685) (lf 927825091357048856) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 1135030264822464608) (lf 532543) (lf 532543)) (node (lf 16577781959) (lf 122610311331932) (lf 16577781959) (lf 16577781959)) (node (lf 3244349) (lf 909828285167910968) (lf 3244349) (lf 3244349))) (node (node (lf 1368103) (lf 8265069172313467502620) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 122604674187272) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986896979) (lf 909801897425715208) (lf 7986896979) (lf 7986896979)) (node (lf 3375473) (lf 990902974870585418) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 155655) (lf 3178869) (lf 1044950569250865232) (lf 155655)) (node (lf 56627600613383) (lf 8265123215508996046876) (lf 56627600613383) (lf 56627600613383)) (node (lf 5436432397) (lf 6375505932) (lf 5436432397) (lf 5436432397)) (node (lf 16443662547) (lf 1044909887320621064) (lf 16443662547) (lf 16443662547))) (node (node (lf 1138699) (lf 15033720928) (lf 1138699) (lf 1138699)) (node (lf 100617462112403) (lf 100067638165556) (lf 100617462112403) (lf 100617462112403)) (node (lf 1761367) (lf 1004418176765280294) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 134148204101644) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182836931262867980292) (lf 9297996761853464100880) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953542185) (lf 109963242897460) (lf 35737953542185) (lf 35737953542185)) (node (lf 778319) (lf 107757508788287) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 1044926380263669798) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 927851484602286104) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 963883578008715342) (lf 1564855) (lf 1564855)) (node (lf 66527500754985) (lf 134155384815724) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473729) (lf 990893079265935416) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 3825541159) (lf 15033172008) (lf 3825541159) (lf 3825541159)) (node (lf 7315628045) (lf 6376062988) (lf 7315628045) (lf 7315628045)) (node (lf 13724936101522781798452) (lf 134148203380748) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1171471) (lf 13423108216) (lf 1171471) (lf 1171471)) (node (lf 3557187605) (lf 138550679928886) (lf 3557187605) (lf 3557187605)) (node (lf 66526426882073) (lf 105014769680426) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224719069) (lf 103359999082516) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7896026202252887867526) (lf 8855401004873196158992) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416614552) (lf 8265069186607118663734) (lf 12416614552) (lf 12416614552)) (node (lf 942181) (lf 108858027212870) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 846774591849726002) (lf 3178773) (lf 3178773))) (node (node (lf 86441664369572614215221262) (lf 1080947481506611224) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 1080981566367072342) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 909801896485748744) (lf 7315742763) (lf 7315742763)) (node (lf 3408207) (lf 8560172059089269456956) (lf 3408207) (lf 3408207)))) (node (node (node (lf 79187223900077411688054791) (lf 107212584779800) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 129204361715851) (lf 13422297128) (lf 129204361715851) (lf 129204361715851)) (node (lf 6510223439) (lf 107758515421204) (lf 6510223439) (lf 6510223439)) (node (lf 7986667575) (lf 1044936275599491084) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222791) (lf 7600743184681767469072) (lf 11745222791) (lf 11745222791)) (node (lf 134153036538034) (lf 14362935382) (lf 134153036538034) (lf 134153036538034)) (node (lf 138003407855819) (lf 1099000916571226162) (lf 138003407855819) (lf 138003407855819)) (node (lf 974943) (lf 134148203937812) (lf 974943) (lf 974943))) (node (node (lf 101715631349897) (lf 963853888912687128) (lf 101715631349897) (lf 101715631349897)) (node (lf 7010609527555859234970) (lf 981897974504865856) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 120952655151184) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 990889780731052082) (lf 3195173) (lf 3195173))) (node (node (lf 2214830105) (lf 13423050780) (lf 2214830105) (lf 2214830105)) (node (lf 118210990497927) (lf 14965997631) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449960495) (lf 7305676339897124077576) (lf 7449960495) (lf 7449960495)) (node (lf 3359067) (lf 8560235109484052758588) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740061023700435124228) (lf 138549404860456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 1008926169741606952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 1004396186532397094) (lf 16309215443) (lf 16309215443)) (node (lf 113643491687329514818043960) (lf 108857020432396) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5570207763) (lf 1008885487810969616) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 131956025983066) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 1099000916973879352) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 846767994779959334) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 138548666662936) (lf 14698111123) (lf 14698111123)) (node (lf 11658900734477227950108) (lf 113263120416846) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 134155989721284) (lf 120959097602136) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162419) (lf 846777890921480248) (lf 3162419) (lf 3162419))) (node (node (lf 1008894837687255184) (lf 1008892084880932892) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1663051) (lf 1004410478170505224) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510992464) (lf 8117414143935113560072) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3260771) (lf 1044942872669454404) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1138821) (lf 3342709) (lf 134148203937872) (lf 1138821)) (node (lf 10846928735012546469894) (lf 1080949680529866780) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 7315628107) (lf 122607492284428) (lf 7315628107) (lf 7315628107)) (node (lf 16846315731) (lf 1044909887320686600) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033517067) (lf 1597560) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 117659824472116) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215151126) (lf 1004423674323501094) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329366109) (lf 97861903990804) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838675991) (lf 1134986279256588304) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119913) (lf 963880283500363828) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827023) (lf 107764958036036) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 828755795830571050) (lf 3293443) (lf 3293443))) (node (node (lf 120957017759898) (lf 109961364307992) (lf 120957017759898) (lf 120957017759898)) (node (lf 96718788228421268288241696) (lf 9298140911126400680014) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282160193960349040680) (lf 846751500762972168) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178821) (lf 990893079266000952) (lf 3178821) (lf 3178821)))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 57727112241161) (lf 837768490630152232) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523139655) (lf 127550328922124) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662517) (lf 91265370996748) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301739535) (lf 1008923975214694486) (lf 5301739535) (lf 5301739535)) (node (lf 3825639445) (lf 131953878499386) (lf 3825639445) (lf 3825639445)) (node (lf 1549304248486510616) (lf 1004406082942500914) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1153060609606975708) (lf 107757508788244) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 48929945346069) (lf 1080943083460100112) (lf 48929945346069) (lf 48929945346069)) (node (lf 32439015923739) (lf 1080963974181027894) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 108858899685446) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 882803388868755506) (lf 3326229) (lf 3326229))) (node (node (lf 1564833) (lf 85766202261532) (lf 1564833) (lf 1564833)) (node (lf 1026930679425286276) (lf 1135026961187274842) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846250187) (lf 74774038609928) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 909830484191166524) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355786375) (lf 10940022812) (lf 13355786375) (lf 13355786375)) (node (lf 1053937981793255562) (lf 138546787123240) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53331750412305) (lf 6375997460) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781943) (lf 103359462211596) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 684626316250775568) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 1638520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 1004410481391730744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 134148204101652) (lf 2105591) (lf 2105591))) (node (node (lf 101165338640520) (lf 95667712540696) (lf 101165338640520) (lf 101165338640520)) (node (lf 9224227823600260169882) (lf 981902372551442496) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 12818677840) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 945853784188928050) (lf 3326245) (lf 3326245))) (node (node (lf 2214797329) (lf 123155772080156) (lf 2214797329) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 74771018711048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194343) (lf 9002776794681489833992) (lf 16175194343) (lf 16175194343)) (node (lf 3539291) (lf 1098981670956761148) (lf 3539291) (lf 3539291)))) (node (node (node (lf 110510650499207) (lf 12080144436) (lf 110510650499207) (lf 110510650499207)) (node (lf 16107552912) (lf 131949449314344) (lf 16107552912) (lf 16107552912)) (node (lf 16309182611) (lf 1004403883113906214) (lf 16309182611) (lf 16309182611)) (node (lf 8389615707) (lf 111057922768908) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161207443) (lf 9664200720) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 138553498501216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 1004418178241675324) (lf 16980353243) (lf 16980353243)) (node (lf 8658067553) (lf 846767996659007526) (lf 8658067553) (lf 8658067553))) (node (node (lf 8043618171440365453450) (lf 8264952076524132401176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905971869) (lf 117661166927958) (lf 139100905971869) (lf 139100905971869)) (node (lf 6912794663) (lf 12818677848) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 9002857885863061717048) (lf 3424567) (lf 3424567))) (node (node (lf 3557105669) (lf 963880281889751068) (lf 3557105669) (lf 3557105669)) (node (lf 129207314800843) (lf 1004418174752014344) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194345) (lf 7453367386077380771848) (lf 16175194345) (lf 16175194345)) (node (lf 3211625) (lf 990899677409542212) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1099005860212703312) (lf 1204359)) (node (lf 10847144912193109417990) (lf 12080021544) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7315529797) (lf 122608700391436) (lf 7315529797) (lf 7315529797)) (node (lf 2007157) (lf 9003001974662858768392) (lf 2007157) (lf 2007157))) (node (node (lf 13624369291) (lf 1135009371618508858) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273753084066) (lf 138550545711156) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804116066455) (lf 91266713640998) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658419804) (lf 846777889042399252) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268893319) (lf 1080973871396290576) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023577) (lf 8265105214304626065460) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471084095471648) (lf 1044942872669577284) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3211529) (lf 93464394596394) (lf 3211529) (lf 3211529))) (node (node (lf 120958896832669) (lf 8855364980474223640600) (lf 120958896832669) (lf 120958896832669)) (node (lf 581699) (lf 1080977168320561230) (lf 581699) (lf 581699)) (node (lf 1080992019110461640) (lf 1044909887320064008) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342661) (lf 990893080339775544) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13154451589) (lf 1335363) (lf 13154451589) (lf 13154451589)) (node (lf 57728185999369) (lf 981883680853491752) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 134153237331980) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443547829) (lf 97861903990796) (lf 16443547829) (lf 16443547829))) (node (node (lf 5301723143) (lf 1008926176385433690) (lf 5301723143) (lf 5301723143)) (node (lf 64325524299797) (lf 13825065024) (lf 64325524299797) (lf 64325524299797)) (node (lf 104575551798932480008470554) (lf 1004411580500721714) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1139548161054572732) (lf 5906235412) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 48932092846101) (lf 702645109048705048) (lf 48932092846101) (lf 48932092846101)) (node (lf 103916399648923) (lf 8265069188806141919290) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990885) (lf 1044946171204460618) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 909824986633027634) (lf 3490077) (lf 3490077))) (node (node (lf 1564827) (lf 1008892084880736284) (lf 1564827) (lf 1564827)) (node (lf 12027736550504854511682) (lf 1135039055815180400) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727060930667) (lf 747672310303211528) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342675) (lf 945859281344397372) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355901063) (lf 1335336) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 13422755880) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965201) (lf 12818513940) (lf 7583965201) (lf 7583965201)) (node (lf 70926621122649) (lf 103361341259788) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10035389081661512728588) (lf 702640711002193936) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 135802102669491) (lf 131955220676686) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321755) (lf 122607895183416) (lf 6510321755) (lf 6510321755)) (node (lf 2056439) (lf 801731998506172454) (lf 2056439) (lf 2056439))) (node (node (lf 3959660571) (lf 10201071640) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 1080987063388209216) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 134155384815696) (lf 7852630117) (lf 7852630117)) (node (lf 3244331) (lf 1044932977064869938) (lf 3244331) (lf 3244331))) (node (node (lf 6509830161) (lf 6862999529118679597084) (lf 6509830161) (lf 6509830161)) (node (lf 110514274869385) (lf 860278797419986952) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943791) (lf 7231952413996934955016) (lf 16040943791) (lf 16040943791)) (node (lf 3440993) (lf 9003056046445689634876) (lf 3440993) (lf 3440993)))) (node (node (node (lf 110511187370117) (lf 12482797626) (lf 110511187370117) (lf 110511187370117)) (node (lf 1466419) (lf 100067235512366) (lf 1466419) (lf 1466419)) (node (lf 16443482323) (lf 882796792805621798) (lf 16443482323) (lf 16443482323)) (node (lf 16980599027) (lf 127550328799244) (lf 16980599027) (lf 16980599027))) (node (node (lf 945853788618670227) (lf 123154966773776) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 31339772813337) (lf 1135002771931004974) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101304989) (lf 1044940129527726140) (lf 15101304989) (lf 15101304989)) (node (lf 8658034753) (lf 91265371340838) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237069845) (lf 819738703118647320) (lf 51129237069845) (lf 51129237069845)) (node (lf 138551150198940) (lf 1135026966287581274) (lf 138551150198940) (lf 138551150198940)) (node (lf 15638257831) (lf 134155384815704) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 8560172056890246201400) (lf 3359035) (lf 3359035))) (node (node (lf 160535408869380) (lf 109961632743452) (lf 160535408869380) (lf 160535408869380)) (node (lf 1053962173398212802) (lf 1004423672310235144) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255348851) (lf 891787498379329544) (lf 8255348851) (lf 8255348851)) (node (lf 3244397) (lf 1044943972181082182) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 1098999263142838360) (lf 7158066364012550996100)) (node (lf 1035927981531652258) (lf 1638440) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315529741) (lf 115461539381260) (lf 7315529741) (lf 7315529741)) (node (lf 66528306044981) (lf 101158828015628) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1140957195) (lf 138549404860480) (lf 1140957195) (lf 1140957195)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 882810541734133802) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792886373586534460) (lf 1044936275599491092) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429642899) (lf 8265069165716397735952) (lf 14429642899) (lf 14429642899)) (node (lf 101717040857240) (lf 1135007169977516086) (lf 101717040857240) (lf 101717040857240)) (node (lf 1153045214564941984) (lf 1098986074036666436) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293453) (lf 6936804531906789441586) (lf 3293453) (lf 3293453))) (node (node (lf 221207) (lf 963853891194765336) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 9298140915524447191126) (lf 1630403) (lf 1630403)) (node (lf 131957033582792) (lf 801715503818244104) (lf 131957033582792) (lf 131957033582792)) (node (lf 3293511) (lf 1098979471933669432) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617368583) (lf 107212584583192) (lf 2617368583) (lf 2617368583)) (node (lf 1342130966160039946) (lf 100063611633704) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1071978770998051014) (lf 122607492284436) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147495) (lf 909828284765110284) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745239183) (lf 83572547584016) (lf 11745239183) (lf 11745239183)) (node (lf 134702859460787) (lf 16107044928) (lf 134702859460787) (lf 134702859460787)) (node (lf 138003542139091) (lf 122607492595762) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056863) (lf 134148203872276) (lf 1056863) (lf 1056863))) (node (node (lf 84628054252196339615170568) (lf 10200875032) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 119860189937728) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 122609640030288) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 8560199075189475590194) (lf 3473695) (lf 3473695))) (node (node (lf 1826967) (lf 95667980976156) (lf 1826967) (lf 1826967)) (node (lf 118211393167559) (lf 105014501302310) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584211051) (lf 747672312182259720) (lf 7584211051) (lf 7584211051)) (node (lf 3178841) (lf 103361341423676) (lf 3178841) (lf 3178841)))) (node (node (node (lf 22541666164743) (lf 13423108136) (lf 22541666164743) (lf 22541666164743)) (node (lf 11745452175) (lf 981902372551442472) (lf 11745452175) (lf 11745452175)) (node (lf 12470404365078690807826) (lf 12818677780) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 70926621024345) (lf 990899676335603724) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10805715081) (lf 79169132494864) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 131955757547606) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 1004423675531460664) (lf 6241869853) (lf 6241869853)) (node (lf 2023647) (lf 828753596807315494) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 119856968712216) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977629) (lf 138546787582016) (lf 35738221977629) (lf 35738221977629)) (node (lf 827461) (lf 1044950569250971730) (lf 827461) (lf 827461)) (node (lf 3359023) (lf 9003056040948131495986) (lf 3359023) (lf 3359023))) (node (node (lf 15100813469) (lf 9297969746852769595420) (lf 15100813469) (lf 15100813469)) (node (lf 110514207752328) (lf 1004403881100640264) (lf 110514207752328) (lf 110514207752328)) (node (lf 8855513644349823500462) (lf 828737105475076104) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539297) (lf 909834884116725828) (lf 3539297) (lf 3539297)))) (node (node (node (lf 900799099506311300) (lf 1638595) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32439284424723) (lf 117659421818926) (lf 32439284424723) (lf 32439284424723)) (node (lf 14765670596) (lf 1004413778718703654) (lf 14765670596) (lf 14765670596)) (node (lf 16846315739) (lf 127550328864780) (lf 16846315739) (lf 16846315739))) (node (node (lf 83417800140907063963435012) (lf 8264952072126085890064) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524816023607) (lf 819754092523339828) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 1004411581708681284) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 1098969576328790054) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569877) (lf 963853888912883736) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 131954818089072) (lf 516155) (lf 516155)) (node (lf 16577781927) (lf 127550597431391) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 909828285704781880) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 8043744272225569259548) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 1098953083654234120) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332435) (lf 909801898767892488) (lf 8255332435) (lf 8255332435)) (node (lf 3457393) (lf 111057922818122) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155659) (lf 3195253) (lf 120952453791824) (lf 155659)) (node (lf 30239724199943) (lf 9298140883638609985564) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241738821) (lf 14965440524) (lf 6241738821) (lf 6241738821)) (node (lf 16443662515) (lf 74774039101448) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885787659) (lf 15033983072) (lf 2885787659) (lf 2885787659)) (node (lf 133602945179827) (lf 102266661453876) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106587207) (lf 105014501244966) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298289549712696230074) (lf 91264834125844) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182836931263069331460) (lf 927820693310537744) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 35737953542169) (lf 963869282075672628) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843423) (lf 107758515519556) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 801734197529428010) (lf 3187075) (lf 3187075))) (node (node (lf 121508719730843) (lf 963880281621315608) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564847) (lf 8265123242996786741326) (lf 1564847) (lf 1564847)) (node (lf 66528037642341) (lf 74768132964360) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506497) (lf 1044936275599687736) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 2751782921) (lf 16107044904) (lf 2751782921) (lf 2751782921)) (node (lf 12249124504285802479628) (lf 14965997580) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 13724936103172250566708) (lf 828753594659684364) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1140973579) (lf 1008919577168183374) (lf 1140973579) (lf 1140973579)) (node (lf 7852171315) (lf 12482773050) (lf 7852171315) (lf 7852171315)) (node (lf 66526963769369) (lf 105014769844266) (lf 66526963769369) (lf 66526963769369)) (node (lf 141304224719037) (lf 990895278289027092) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1253401) (lf 963849493148254224) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 927841586850152502) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 122608834773062) (lf 876647) (lf 876647)) (node (lf 3195157) (lf 846774592386596914) (lf 3195157) (lf 3195157))) (node (node (lf 1319067) (lf 10469310492) (lf 1319067) (lf 1319067)) (node (lf 15369576645) (lf 9298239994716249522262) (lf 15369576645) (lf 15369576645)) (node (lf 7181262891) (lf 74772159561736) (lf 7181262891) (lf 7181262891)) (node (lf 3457359) (lf 882808888305942588) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597689991) (lf 1008895936929988632) (lf 9597689991) (lf 9597689991)) (node (lf 129205167022219) (lf 117653516058664) (lf 129205167022219) (lf 129205167022219)) (node (lf 7583965263) (lf 122608700391444) (lf 7583965263) (lf 7583965263)) (node (lf 16577880279) (lf 101162317971468) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 7895891089861657165840) (lf 13892706439) (lf 13892706439)) (node (lf 134153036562613) (lf 14631370842) (lf 134153036562613) (lf 134153036562613)) (node (lf 120410684874907) (lf 1004406083345154104) (lf 120410684874907) (lf 120410684874907)) (node (lf 909407) (lf 1044956066809085972) (lf 909407) (lf 909407))) (node (node (lf 828750302635278472) (lf 1008889885857480728) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9224227824150620029098) (lf 1008919572671742016) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 122610311200848) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 1044932977064804402) (lf 3227941) (lf 3227941))) (node (node (lf 2214830097) (lf 113260167282716) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 12818677855) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927727) (lf 765686708812726280) (lf 7449927727) (lf 7449927727)) (node (lf 3391835) (lf 990895278289256508) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740061028098481635332) (lf 11678277678) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16174669969) (lf 1135026961187029032) (lf 16174669969) (lf 16174669969)) (node (lf 14430134419) (lf 860285396503117862) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445145505848) (lf 111056043720716) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5570256915) (lf 79172890591248) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 14630715482) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 882810542942093372) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 846767995316830246) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 6715425574329711493144) (lf 12550627467) (lf 12550627467)) (node (lf 103916399665309) (lf 981902379933450326) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892455) (lf 120952655151192) (lf 1892455) (lf 1892455)) (node (lf 3277107) (lf 8117414170323392626744) (lf 3277107) (lf 3277107))) (node (node (lf 1368227) (lf 1080949679992602652) (lf 1368227) (lf 1368227)) (node (lf 6107553867) (lf 1004411577682149384) (lf 6107553867) (lf 6107553867)) (node (lf 13577380161132323242064) (lf 8560136001704948105224) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3309923) (lf 107759387934788) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1044956066809086032) (lf 1204357)) (node (lf 10847144912193109426215) (lf 9298239962830412316700) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 6241738765) (lf 105015708942348) (lf 6241738765) (lf 6241738765)) (node (lf 16846315699) (lf 74774039166984) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476787339) (lf 16912769148) (lf 11476787339) (lf 11476787339)) (node (lf 133603213631667) (lf 123157382692916) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215052822) (lf 1044926379995160614) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329366077) (lf 97862440861716) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838659591) (lf 927851484065415184) (lf 5838659591) (lf 5838659591)) (node (lf 66524279119897) (lf 1008916279774150708) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843297) (lf 107758515585092) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 8560118005998136262698) (lf 3326211) (lf 3326211))) (node (node (lf 990895282853224602) (lf 7896134288639582126104) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 11806492703664705601568) (lf 8855446074954330406990) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196222757368004648) (lf 882780298318807048) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3195205) (lf 1044936275599753272) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 3825541129) (lf 98960341893160) (lf 3825541129) (lf 3825541129)) (node (lf 61028331806791) (lf 127558314950668) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980549861) (lf 1044926379994693644) (lf 16980549861) (lf 16980549861))) (node (node (lf 3154239499) (lf 1008923977362178134) (lf 3154239499) (lf 3154239499)) (node (lf 7852204085) (lf 12483231802) (lf 7852204085) (lf 7852204085)) (node (lf 1549304248956297240) (lf 882810542271004722) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 1153060609606975676) (lf 107758045659156) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 48930482233365) (lf 702645107438092312) (lf 48930482233365) (lf 48930482233365)) (node (lf 67623924949035) (lf 1008908577555349562) (lf 67623924949035) (lf 67623924949035)) (node (lf 13060808272824844976194) (lf 122608834936902) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3424537) (lf 891810588123512882) (lf 3424537) (lf 3424537))) (node (node (lf 1826977) (lf 109961632088092) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 1080987063925211232) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 1098953083653881864) (lf 16846250155) (lf 16846250155)) (node (lf 3195219) (lf 909830484728037436) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208351879) (lf 837759151358033948) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578863022218) (lf 117661166649384) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434513) (lf 14965932052) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577650871) (lf 103359999082508) (lf 16577650871) (lf 16577650871))) (node (node (lf 44531361898505) (lf 702640709391581200) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407757334) (lf 16913072252) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 1004411580903374904) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 6936741474914936373286) (lf 2105583) (lf 2105583))) (node (node (lf 828750302635278472) (lf 98966247473176) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548349) (lf 1008923970718318656) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 7248535632) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 8560235103986494619698) (lf 3162407) (lf 3162407))) (node (node (lf 4362346521) (lf 131951865233436) (lf 4362346521) (lf 4362346521)) (node (lf 8486466154191170060422) (lf 105012487421960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194319) (lf 801715505831755784) (lf 16175194319) (lf 16175194319)) (node (lf 3318163) (lf 8560280145480326545468) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187370119) (lf 12215148598) (lf 110511187370119) (lf 110511187370119)) (node (lf 16107552912) (lf 1135039055815114792) (lf 16107552912) (lf 16107552912)) (node (lf 133605361377491) (lf 860290894061338662) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615675) (lf 115454224498700) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013756563) (lf 13422952464) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 16107110512) (lf 1515577) (lf 1515577)) (node (lf 14832853149) (lf 105015977639996) (lf 14832853149) (lf 14832853149)) (node (lf 8658067521) (lf 882796791798988838) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286173) (lf 810731503863889944) (lf 1286173) (lf 1286173)) (node (lf 103916332548252) (lf 1008926176720978010) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040927463) (lf 7248535640) (lf 16040927463) (lf 16040927463)) (node (lf 3473719) (lf 882806687403638840) (lf 3473719) (lf 3473719))) (node (node (lf 6778429481) (lf 981894680399265820) (lf 6778429481) (lf 6778429481)) (node (lf 120410416439435) (lf 74772696784904) (lf 120410416439435) (lf 120410416439435)) (node (lf 17248952553) (lf 882780299124572168) (lf 17248952553) (lf 17248952553)) (node (lf 3260777) (lf 1044942872938086468) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 134148204101712) (lf 1335431)) (node (lf 100617059360903) (lf 12214255656) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436383245) (lf 122608834625548) (lf 5436383245) (lf 5436383245)) (node (lf 68727597867123) (lf 1044909887589253128) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624500363) (lf 123156241842240) (lf 13624500363) (lf 13624500363)) (node (lf 8929043885775664726162) (lf 102266795671606) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951430) (lf 122606687453222) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658419772) (lf 882806686598234132) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282175639) (lf 1135017066924834832) (lf 12282175639) (lf 12282175639)) (node (lf 66524279021593) (lf 109963377115190) (lf 66524279021593) (lf 66524279021593)) (node (lf 106390194929471083827036192) (lf 107764958199876) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293449) (lf 990885382684540970) (lf 3293449) (lf 3293449))) (node (node (lf 270359) (lf 927825094175735832) (lf 270359) (lf 270359)) (node (lf 614467) (lf 8265123247394833252438) (lf 614467) (lf 614467)) (node (lf 131957033582820) (lf 74774038544392) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162439) (lf 9003002001051137835064) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 10939924496) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1008905279020367912) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 134148203995148) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135041812513980596) (lf 1098976173398310924) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301985295) (lf 1080987066810892384) (lf 5301985295) (lf 5301985295)) (node (lf 7852171285) (lf 14362001472) (lf 7852171285) (lf 7852171285)) (node (lf 104576584825608357357961242) (lf 122607492530226) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609204125884) (lf 120952453726228) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 48932092846089) (lf 7895909108658213191704) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001394393267) (lf 9298167921729048674362) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 111057922941002) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 7748542335944778924082) (lf 3522845) (lf 3522845))) (node (node (lf 1826971) (lf 1080949679992406044) (lf 1826971) (lf 1826971)) (node (lf 12027664488512300269574) (lf 122604673818632) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8389533805) (lf 747672310840082440) (lf 8389533805) (lf 8389533805)) (node (lf 3359063) (lf 103359999246396) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13356032135) (lf 548904) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 138551887888424) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192721) (lf 14965997588) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528306077785) (lf 909834881834975244) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035389081661512728584) (lf 7895909104260166680592) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 101717107859607) (lf 13825409102) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057755) (lf 1004418177973239864) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 6936804525309719674918) (lf 2056431) (lf 2056431))) (node (node (lf 6107144219) (lf 13423018008) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 123153356161088) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693637) (lf 115461539430482) (lf 7315693637) (lf 7315693637)) (node (lf 3260715) (lf 1098976173398622258) (lf 3260715) (lf 3260715))) (node (node (lf 6510092321) (lf 810733699129049116) (lf 6510092321) (lf 6510092321)) (node (lf 128106595147913) (lf 1004393985495842824) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911055) (lf 828737103596027912) (lf 16040911055) (lf 16040911055)) (node (lf 3473761) (lf 891820483728162884) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110511187435657) (lf 1335360) (lf 110511187435657) (lf 110511187435657)) (node (lf 32439284441139) (lf 102266258800686) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443400389) (lf 1004410480183771174) (lf 16443400389) (lf 16443400389)) (node (lf 16980599019) (lf 7248412684) (lf 16980599019) (lf 16980599019))) (node (node (lf 29139004465171) (lf 131951059927056) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279136309) (lf 963880283097710638) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218653) (lf 103361341546556) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657969249) (lf 990883183661285414) (lf 8657969249) (lf 8657969249))) (node (node (lf 18143888187405) (lf 837753097870065688) (lf 18143888187405) (lf 18143888187405)) (node (lf 138551150149788) (lf 1080987069293920352) (lf 138551150149788) (lf 138551150149788)) (node (lf 16040911047) (lf 1044956072647655516) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 882806689282687032) (lf 3391803) (lf 3391803))) (node (node (lf 1315106070263562244) (lf 1135017067730141212) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 981897982089117834) (lf 1044909887320743944) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 891787500258377736) (lf 7852679251) (lf 7852679251)) (node (lf 3342701) (lf 1098987168514834502) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1099005860212703320) (lf 1089541)) (node (lf 1035923583015338118) (lf 13825065000) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315628101) (lf 115455096930316) (lf 7315628101) (lf 7315628101)) (node (lf 13724936103172250681444) (lf 103358119706636) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1946263563) (lf 138546787147840) (lf 1946263563) (lf 1946263563)) (node (lf 3825639475) (lf 123157516910646) (lf 3825639475) (lf 3825639475)) (node (lf 9076798001593970114710) (lf 1004410480452206634) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245789) (lf 101162317971476) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282159239) (lf 927820696129224720) (lf 12282159239) (lf 12282159239)) (node (lf 12416630964) (lf 963880283634581558) (lf 12416630964) (lf 12416630964)) (node (lf 1153045214564941984) (lf 122608834707526) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326221) (lf 828760193340211250) (lf 3326221) (lf 3326221))) (node (node (lf 778267) (lf 981868289704280088) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 8855446079352376918102) (lf 1663171) (lf 1663171)) (node (lf 131957033566408) (lf 828737101985120264) (lf 131957033566408) (lf 131957033566408)) (node (lf 3342663) (lf 7453367414664683094076) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764852231) (lf 10939990040) (lf 4764852231) (lf 4764852231)) (node (lf 1342130966965346314) (lf 102258876825640) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 999912930287337614) (lf 122607894986772) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147479) (lf 101160438923276) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892722831) (lf 6641512492847125954576) (lf 13892722831) (lf 13892722831)) (node (lf 134702859493557) (lf 983104) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510733439131) (lf 990896933328093234) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007735) (lf 120952453791764) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252200188107210760) (lf 819738698689347608) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109995) (lf 123158724870208) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 12818514000) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 9002920932959310135346) (lf 3490079) (lf 3490079))) (node (node (lf 1564815) (lf 98966515908636) (lf 1564815) (lf 1564815)) (node (lf 127007486189767) (lf 122607492390962) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211047) (lf 9002758780282980319240) (lf 7584211047) (lf 7584211047)) (node (lf 3211609) (lf 1098981670956695612) (lf 3211609) (lf 3211609)))) (node (node (node (lf 22541666164741) (lf 119857706909736) (lf 22541666164741) (lf 22541666164741)) (node (lf 16040452267) (lf 1008923970718318632) (lf 16040452267) (lf 16040452267)) (node (lf 12470512451469747699730) (lf 7248535572) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66527500640313) (lf 1044942872669356044) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 87970662170760) (lf 109960826781712) (lf 87970662170760) (lf 87970662170760)) (node (lf 135801968418983) (lf 14362280022) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 1044940129259290680) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 8560118003799113007142) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 123155503644696) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311925) (lf 963883583377424462) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443580645) (lf 115455969452114) (lf 16443580645) (lf 16443580645)) (node (lf 3457327) (lf 1098976173398786098) (lf 3457327) (lf 3457327))) (node (node (lf 10805780625) (lf 8264979100320919928860) (lf 10805780625) (lf 10805780625)) (node (lf 1044945627757707400) (lf 860290892048072712) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974385) (lf 9002839845076273135624) (lf 1974385) (lf 1974385)) (node (lf 3162467) (lf 945863679390908484) (lf 3162467) (lf 3162467)))) (node (node (node (lf 900803497552822404) (lf 13825761358) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11289920813158069854226) (lf 123156980039726) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16376365266) (lf 105014501179430) (lf 16376365266) (lf 16376365266)) (node (lf 16846315707) (lf 7248478220) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182728842672787832836) (lf 819734301314039824) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339772715033) (lf 819754096281436212) (lf 31339772715033) (lf 31339772715033)) (node (lf 794719) (lf 909834889686761540) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 990883183661350950) (lf 17249050849) (lf 17249050849))) (node (node (lf 51131384569869) (lf 1008889885857677336) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 8043744299713359953998) (lf 516151) (lf 516151)) (node (lf 15503777959) (lf 127558314983528) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 909828287046959160) (lf 3375425) (lf 3375425))) (node (node (lf 25841275035655) (lf 8265105201110486532124) (lf 25841275035655) (lf 25841275035655)) (node (lf 5436432453) (lf 1098953083654496264) (lf 5436432453) (lf 5436432453)) (node (lf 7718199347) (lf 9002920909869565952008) (lf 7718199347) (lf 7718199347)) (node (lf 3482023) (lf 111057922883658) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 9518817189505810874372) (lf 3277173) (lf 127550328864848) (lf 9518817189505810874372)) (node (lf 56628003266567) (lf 1008892086491807772) (lf 56628003266567) (lf 56628003266567)) (node (lf 7315480645) (lf 122606686879756) (lf 7315480645) (lf 7315480645)) (node (lf 16577880275) (lf 1098953083654373384) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033271307) (lf 16107462768) (lf 5033271307) (lf 5033271307)) (node (lf 133603213615283) (lf 12080119860) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106488855) (lf 122606687289382) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 93463857414164) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 1008885487811166224) (lf 1237015) (lf 1237015)) (node (lf 66524816023605) (lf 1008905279020466228) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 945863686705791044) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 6936804527508742930474) (lf 3219847) (lf 3219847))) (node (node (lf 121508719763613) (lf 981894680130830360) (lf 121508719763613) (lf 121508719763613)) (node (lf 11806208975238779568160) (lf 8855419053356566134862) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642281) (lf 747672307484426248) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522881) (lf 101162318168120) (lf 3522881) (lf 3522881)))) (node (node (node (lf 106501) (lf 3539325) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 983080) (lf 7046766631) (lf 7046766631)) (node (lf 12249124504285802430476) (lf 120952655151116) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16980549875) (lf 882796790993436684) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973575) (lf 1008919579315667022) (lf 1140973575) (lf 1140973575)) (node (lf 64324987412501) (lf 13423296570) (lf 64324987412501) (lf 64324987412501)) (node (lf 1549304248956297302) (lf 1098983323848310826) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 141304224522429) (lf 103361341259796) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 13745439023113) (lf 9298122862643030704144) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064487979) (lf 8855401025763917086774) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 1004423676470984774) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 8117414167024857743410) (lf 3277077) (lf 3277077))) (node (node (lf 1319063) (lf 810733698323644444) (lf 1319063) (lf 1319063)) (node (lf 13490495621) (lf 9298167939321234718810) (lf 13490495621) (lf 13490495621)) (node (lf 16040943819) (lf 74772696432648) (lf 16040943819) (lf 16040943819)) (node (lf 3490127) (lf 891816085681651772) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10134560903) (lf 107212585238552) (lf 10134560903) (lf 10134560903)) (node (lf 837765199679471754) (lf 123151745286184) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465169) (lf 122608834625556) (lf 5436465169) (lf 5436465169)) (node (lf 16577880247) (lf 1098979471933243404) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 8264825971336519286800) (lf 13892968591) (lf 13892968591)) (node (lf 1499191) (lf 15034024032) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 882810542673657912) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 120953527566356) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 87971199107208) (lf 83570937102360) (lf 87971199107208) (lf 87971199107208)) (node (lf 9224227824150620029082) (lf 1080977167783411776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 127550328799295) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 97863783284786) (lf 3260709) (lf 3260709))) (node (node (lf 4362346525) (lf 117658213859356) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489772093634) (lf 74773166129160) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449731119) (lf 765686709349597192) (lf 7449731119) (lf 7449731119)) (node (lf 3473755) (lf 1044938474623008828) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740061028098951421956) (lf 11677491246) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1425552) (lf 1080987063388209192) (lf 1425552) (lf 1425552)) (node (lf 16309248211) (lf 1004400584578973734) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955257345633878072) (lf 111056580591628) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5570453523) (lf 1134986279256391696) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 131956428636256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1004410481660166204) (lf 15101305051) (lf 15101305051)) (node (lf 8658067577) (lf 8117414160427787976742) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 810731500105793560) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021045) (lf 1008923977697722454) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047274567) (lf 122610311200856) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 8560136028093227171896) (lf 3309875) (lf 3309875))) (node (node (lf 1400995) (lf 85769960554524) (lf 1400995) (lf 1400995)) (node (lf 7181393995) (lf 909801897895477256) (lf 7181393995) (lf 7181393995)) (node (lf 13577380161132323209296) (lf 846751503984590856) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3342691) (lf 1098986069003206724) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 120953527566416) (lf 1335429)) (node (lf 10847144907794660253702) (lf 1134992876326813724) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7315480589) (lf 107764957872140) (lf 7315480589) (lf 7315480589)) (node (lf 16309182643) (lf 1098953083654438920) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624270987) (lf 1008906383028650038) (lf 13624270987) (lf 13624270987)) (node (lf 133603213598867) (lf 131953475846196) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804116164807) (lf 1044957720237375526) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329235005) (lf 1044932977064558612) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838921751) (lf 981894679593959440) (lf 5838921751) (lf 5838921751)) (node (lf 35737953443865) (lf 1080973873812209716) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555800657) (lf 122608700555332) (lf 53332555800657) (lf 53332555800657)) (node (lf 3457287) (lf 8560136020396645777450) (lf 3457287) (lf 3457287))) (node (node (lf 990895282853224602) (lf 8043708241229526974488) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 11806492703664705568800) (lf 1008919574282502222) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132506789404873) (lf 74772159496200) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260741) (lf 101162318233656) (lf 3260741) (lf 3260741)))) (node (node (node (lf 565253) (lf 3473791) (lf 565253) (lf 565253)) (node (lf 7046897705) (lf 109963242799144) (lf 7046897705) (lf 7046897705)) (node (lf 100948774286038799349235726) (lf 7248535564) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664461493) (lf 91266713174028) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5301723147) (lf 1080981569252753494) (lf 5301723147) (lf 5301723147)) (node (lf 4094074901) (lf 138550948364346) (lf 4094074901) (lf 4094074901)) (node (lf 1794139) (lf 882803389875388466) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 107759387836436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 31337759285257) (lf 85772107743256) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 102262634971194) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892581) (lf 1099000917913403462) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 7748524321546269409330) (lf 3490073) (lf 3490073))) (node (node (lf 1269911) (lf 963856087935942684) (lf 1269911) (lf 1269911)) (node (lf 47834057990151) (lf 9298240000213807661152) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 6789149491433807593480) (lf 15772246187) (lf 15772246187)) (node (lf 3277139) (lf 8560199080687033729084) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355835527) (lf 89620667170844) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 123158724870184) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7584096337) (lf 115455096930324) (lf 7584096337) (lf 7584096337)) (node (lf 1112522164304265398) (lf 990895278289027084) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 44531361882121) (lf 85771570872336) (lf 44531361882121) (lf 44531361882121)) (node (lf 101717107957927) (lf 117661569302606) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 1004413779926663224) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 765703201487142950) (lf 2105567) (lf 2105567))) (node (node (lf 101165808427144) (lf 100065759117336) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738222026805) (lf 1080981565829988416) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258181) (lf 14966161488) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 9002956961756329164850) (lf 3309863) (lf 3309863))) (node (node (lf 6509830169) (lf 10469965852) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 74773166194696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194287) (lf 9002812823478508863496) (lf 16175194287) (lf 16175194287)) (node (lf 3375457) (lf 990895279363031100) (lf 3375457) (lf 3375457)))) (node (node (node (lf 84122371432581) (lf 12214362166) (lf 84122371432581) (lf 84122371432581)) (node (lf 16107552912) (lf 138546787581992) (lf 16107552912) (lf 16107552912)) (node (lf 8929206034056095482002) (lf 1004406082137194534) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332443) (lf 5906235404) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161240211) (lf 113259361976336) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558581) (lf 138554572243056) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103053766813) (lf 122608163684412) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 882796793678037030) (lf 8658034801) (lf 8658034801))) (node (node (lf 15944730714125) (lf 819738699360550936) (lf 15944730714125) (lf 15944730714125)) (node (lf 138551150198964) (lf 1080983770759037018) (lf 138551150198964) (lf 138551150198964)) (node (lf 16577798375) (lf 14966161496) (lf 16577798375) (lf 16577798375)) (node (lf 3506487) (lf 882806687940509752) (lf 3506487) (lf 3506487))) (node (node (lf 160532187643908) (lf 1008916278163537948) (lf 160532187643908) (lf 160532187643908)) (node (lf 129206509461643) (lf 74773166751752) (lf 129206509461643) (lf 129206509461643)) (node (lf 140753663541480) (lf 882780301003620360) (lf 140753663541480) (lf 140753663541480)) (node (lf 3309929) (lf 9003056050843736145988) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 1044956066809086040) (lf 1204363)) (node (lf 127005875364007) (lf 12482723880) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315628113) (lf 6375997452) (lf 7315628113) (lf 7315628113)) (node (lf 68727597867109) (lf 9003056017858387312648) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 909820593553129611) (lf 10939727936) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 8929061900174174208146) (lf 12214337590) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 999917328870719638) (lf 1098983323579875366) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672658288700) (lf 101160438923284) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429659287) (lf 7896134284241535614992) (lf 14429659287) (lf 14429659287)) (node (lf 94300641436780481776877608) (lf 927841584031465526) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 140752589668572) (lf 107759388057668) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326217) (lf 1044928579018293290) (lf 3326217) (lf 3326217))) (node (node (lf 270351) (lf 8265105198911463276568) (lf 270351) (lf 270351)) (node (lf 680003) (lf 8855419057754612645974) (lf 680003) (lf 680003)) (node (lf 1080992019110461640) (lf 747672307484491784) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211591) (lf 1044936275868319800) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 927831143100301328) (lf 2617319431) (lf 2617319431)) (node (lf 58827831894059) (lf 100059853537320) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813078204559) (lf 105014500835348) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 846777889042399244) (lf 2023543) (lf 2023543))) (node (node (lf 9731956875) (lf 123156242038880) (lf 9731956875) (lf 9731956875)) (node (lf 103916265447603) (lf 14630469696) (lf 103916265447603) (lf 103916265447603)) (node (lf 104576584825608357357895706) (lf 1004418177570586674) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056887) (lf 127550328799252) (lf 1056887) (lf 1056887))) (node (node (lf 84626873552489231146975240) (lf 8264843990133075312664) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916399583387) (lf 1135009369001230394) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 1099000918181838922) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 909824987169898546) (lf 3359007) (lf 3359007))) (node (node (lf 1237135) (lf 85769960357916) (lf 1237135) (lf 1237135)) (node (lf 12027736546106338197510) (lf 12818571276) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314408036) (lf 8117315064743311228936) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424599) (lf 990895278289190972) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7305658333200028598407) (lf 10939269160) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 1008919572671741992) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 120959097602068) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 107757508788236) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035389081661512712200) (lf 9297861653864642740240) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 135802102669479) (lf 138552290541646) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555816989) (lf 105015709204536) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056383) (lf 7231952430489609371686) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 113259898847256) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860085) (lf 1135030259721961536) (lf 68723570860085) (lf 68723570860085)) (node (lf 893029) (lf 115455096979538) (lf 893029) (lf 893029)) (node (lf 3309867) (lf 8560280139982768406578) (lf 3309867) (lf 3309867))) (node (node (lf 10805813401) (lf 7896017197248293535772) (lf 10805813401) (lf 10805813401)) (node (lf 128106595131529) (lf 1004400582565707784) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911023) (lf 828737104132898824) (lf 16040911023) (lf 16040911023)) (node (lf 3490145) (lf 909834882237677636) (lf 3490145) (lf 3490145)))) (node (node (node (lf 684626317392527492) (lf 548928) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 32439150206995) (lf 11677466670) (lf 32439150206995) (lf 32439150206995)) (node (lf 16443482309) (lf 891817740720455718) (lf 16443482309) (lf 16443482309)) (node (lf 16980599003) (lf 134148203872268) (lf 16980599003) (lf 16980599003))) (node (node (lf 29139004497941) (lf 9664659472) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558569) (lf 1008916279371497518) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980353181) (lf 1099000917242314812) (lf 16980353181) (lf 16980353181)) (node (lf 8657969217) (lf 1044926379995037734) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537050976269) (lf 9297996766251510611992) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564735) (lf 123158725066848) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 120953527591004) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 891813887195267128) (lf 3506491) (lf 3506491))) (node (node (lf 160535408967684) (lf 8043708243428550230044) (lf 160535408967684) (lf 160535408967684)) (node (lf 1053955576127045770) (lf 74774039224328) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 909801896888844296) (lf 7852679219) (lf 7852679219)) (node (lf 3285391) (lf 111056580640842) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1409359877) (lf 3391869) (lf 1098999263142969436) (lf 1409359877)) (node (lf 1035927981061849222) (lf 14362001448) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241689613) (lf 122609640030220) (lf 6241689613) (lf 6241689613)) (node (lf 13724936103172250681396) (lf 5368872972) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1946296333) (lf 117661167280214) (lf 1946296333) (lf 1946296333)) (node (lf 4094074931) (lf 131953610063926) (lf 4094074931) (lf 4094074931)) (node (lf 66526963769431) (lf 1004411579963850794) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105067245757) (lf 1098979471933243412) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429642887) (lf 8043744265628499492880) (lf 14429642887) (lf 14429642887)) (node (lf 101717040857240) (lf 109963377573942) (lf 101717040857240) (lf 101717040857240)) (node (lf 140752589668512) (lf 945864779774967878) (lf 140752589668512) (lf 140752589668512)) (node (lf 3457297) (lf 828760193877082162) (lf 3457297) (lf 3457297))) (node (node (lf 188431) (lf 8855446045267516456984) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 1008923972329013334) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 846751500763037704) (lf 1925227) (lf 1925227)) (node (lf 3391821) (lf 882808886426894396) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4764917767) (lf 13087473688) (lf 4764917767) (lf 4764917767)) (node (lf 102816082649227) (lf 1008908577555300392) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 122608163454996) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147447) (lf 101160975794188) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 6715299469142098378768) (lf 11745222795) (lf 11745222795)) (node (lf 103366442524850) (lf 16912449600) (lf 103366442524850) (lf 103366442524850)) (node (lf 138003542139083) (lf 1004423675128807474) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 127550328864788) (lf 1007711) (lf 1007711))) (node (node (lf 84628054252200188107194376) (lf 83567179005976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001260109979) (lf 131954818023488) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990891) (lf 6376063056) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 945853783786258482) (lf 3522847) (lf 3522847))) (node (node (lf 1826959) (lf 100066027552796) (lf 1826959) (lf 1826959)) (node (lf 113812943986823) (lf 107764958093380) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584211023) (lf 6789167505832317108232) (lf 7584211023) (lf 7584211023)) (node (lf 3277145) (lf 945859281747066940) (lf 3277145) (lf 3277145)))) (node (node (node (lf 22541666230281) (lf 123156241842216) (lf 22541666230281) (lf 22541666230281)) (node (lf 11745419407) (lf 1080981565829988392) (lf 11745419407) (lf 11745419407)) (node (lf 12470512453668770955282) (lf 14966161428) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445950943288) (lf 107759387836428) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1204243) (lf 927820693310341136) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 138552827412566) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389402717) (lf 101162318291000) (lf 8389402717) (lf 8389402717)) (node (lf 1958111) (lf 828753598149492774) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 131951596797976) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 981897981886939214) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241477) (lf 122609640243282) (lf 15638241477) (lf 15638241477)) (node (lf 3506479) (lf 7231970454783723536440) (lf 3506479) (lf 3506479))) (node (node (lf 15100813465) (lf 837755300651417628) (lf 15100813465) (lf 15100813465)) (node (lf 127556839325832) (lf 1004406080123928584) (lf 127556839325832) (lf 127556839325832)) (node (lf 62129722695761) (lf 846751502105542664) (lf 62129722695761) (lf 62129722695761)) (node (lf 3195235) (lf 107758045757508) (lf 3195235) (lf 3195235)))) (node (node (node (lf 900803498022609030) (lf 14362632278) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11289920815357093109778) (lf 11677925422) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 16376283332) (lf 122606687223846) (lf 16376283332) (lf 16376283332)) (node (lf 16846250203) (lf 120953527566348) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182836931263069331474) (lf 819734305072136208) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524279136297) (lf 7896044232040197341236) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 909834883244310596) (lf 778331) (lf 778331)) (node (lf 17248952545) (lf 1044926379995103270) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127537679366701088780) (lf 83570937298968) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 8265105228598277226574) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 134153237332076) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 945857082321141816) (lf 3408193) (lf 3408193))) (node (node (lf 56628003282983) (lf 8855401011470265925660) (lf 56628003282983) (lf 56628003282983)) (node (lf 6241787979) (lf 1099000913752653832) (lf 6241787979) (lf 6241787979)) (node (lf 16577896691) (lf 945830694042075144) (lf 16577896691) (lf 16577896691)) (node (lf 3506545) (lf 990902975944425546) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p29241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1102172c38305c90ba61c182e885d70e0c175434b87020d2a1a2c38106890d0e1c08342843f079410f421b83ca086a110c1e5044109360f3824c852307a4148429583d20a52237c39f08dd08660f28218879b0e6c1e6449d8a12127224dc50909351266284849885c70e0c17142e787060b9a14cc1e905310a4e0f48292852f07a414b424f83ce093a1e7c39b079d0f2e1cd83ca878f0e6c1e343c987360f221fbc39d07ed0fe61ce83f8892b142424a44978a12125a267c507099d132e28384ca8993141c26444cd8a0e1332813c39d204d146628285188a2f141428b451d8a0a147287dc39b21f52bf60f38afca09f1424827419383d2064a82ac38320a941060f29040a21b04e4885c7d30e5b20543965109822a051a883c55d0b2a441629c8634a1cf045c87381468f731f643dc476b902a1daa881c15d0311440601687918c420e8c3c88808a1ff096c046824aa1fb1ca440450fb80aa15f41e740c3818602fc00d43a387220e8a87cc4fd0df2144228dc4f10a3543de08b90e8a1eb071c1a88153030143ce0b380b703811cd63c48734a1cb075487250f18cf20d1251bc2410689145627e851492df15cc2cc493f8b9617242a3493d8706045417148598fa6204e40a88129087210c42c893f05f624f242cc313060228da421c31505fe0c444b7483b908620ec189885890870c541888842a1df15cc2ca50ed8a8e1654339907ca1d71b2c36986aa94770e440168101218a0e8a4b9ca3b12e52ab655689cea1d3142432483c10935439e284902b21ba192424d489983be0522430c86111320c3c42350e589fa1be4288908507192c661ce85af0a8d2ab655e835115590d1e1c083469493077c28d47598ef61d6251dca49061e0be451d4a4994920bf458c497392e6251c17b897ea1c7436c86e50e1802601da86fc299003608fc0b28348a1bb012410f50db8af615dc371414583ae051286cc679068d41f637d907c8fdf1fbc38ac7cd0e29435e0ee814ca1ab0ba408a811d00f9434e0f28573043539a6054825686930e041a44b09870219e41a44afd8b5e02541264afb8dce186434b496d8bae174c2a344ab890a12aa4b3c0850479147e37f851e92cb128c2508b76880b25942028e5b080e39fa202c96512ce101472f4967881625967358e69083a3952179c2f312ca259c57d831315f9259e17c830116112596179896d12ca0bec4b350d1822e1262204c40d08123faa867c1a5035e051a045c08b04791e463e68790a19b06940d7814ca197038c01582b520a2432682481008e531f3439450c78bda17ac37150c58f261cae3bd872aa18714dc29c8684a05715f4815443f8a0a02f421f50c18dda0e2a85fc5570b46021482f823b217b1d443a050bb8ec61c8a85cc39b0a1614241e750b78262040285ac263011e031c1fb476390361d8a859c5b515d542c60ee90af817a0372856c22d044a3b5a0a7c5590aae3fc20a5c14b034e053a855c0f108dd0b2e1be82caa1531c4c3c6508386f2420a853c39b009e031c1e750a5859e40aa851cfdf084239ba850c15f02b60fd284fc77d0eb720ac3ad509d835606f406e417f89fa144c0bf87d10e632084398509b822e0532339c6750ce6151a10ec1e5043940ae0f2902a9ff73fec7f290911fad3fee7fd8409080e39d27fdcffb0842399284cc5ab07ee0fcc00c867b0a8d37de6f68e05080e37da84bc55d0b29425633b84ef0d61424e0aa84b6a123103c2038e56a11f17042f346b58a16031c35a508d8cf6119c265508b9bda38142108d8ea11342247f2841f1ce9422620e84231cad3f86738900f08423f82843c4fd03aa420c28990858f0a1f5e3ec87d6a10707541c7508183ba051a83fc3810d0241f62e486e2a0f71414279851aa0f3141c1c086830dc5064e30780f1052906460c881a5032541de2a881f4a0eb15ac02083b8a0e708940f9907180c641963a18713903a1c4a7bdd0651ef541be065826aa0db19e4371506b9f16105c7c050698df61aaa833c23103e541968328f8ea0c7418c7c7506588023e02831ce3f08363e02830c68b0c45417e01381f6a0bb075c0a4505b866e07023f9c80d0fe5416615890578d1a188a384c709100e188a82ac64d02420b9a829c0e3020541462ac82b503ed413e3268121093141360e481a30a221cdc41587cea097040c824c7470e4f1fdc393473983461f144108738a08f042c31e813d0cca411639787d9102d020633b84ca80ff0204004807ea087141428f503f873a40fa820c57305aa014410f503f8b5e02541fb503d8d020d12292c5250b1540e63b1881b10051d3681c874c8d6b176421f46b38d661b2435a503b822a0c640a247f98a1610fa3cdc7cd0f351e5636385e7105220ac3fc47058e0a1e5281cc81b0fd11d4640d8750a06f045c0e047af8e121eba3f5c567076d1c1e38387ea8ecb1c243b247978e0e1e5a81ac81b0e991d4e4068752a0671f5438fc7fd0e3d047e08d811f003540c608e8119003540be0898111003540b633b815f099540ae02a821e871b0de41c642efa0560c1c1778303147540ae8158b1905e22922815c2f5061628da179d02b05e60c3417a896e85e740ac58c82f312fd40ae18382ef060a25ca0c7c1a7035e063a814c1150299409e0ad815f07f1244e5ba845112254096227844516c13616010802b004e3612811c1d50715) (ReplayFast.packedGroup 6 0x10247ec84211ffd03ae07780eb038147c623484f8a3df16d45784a0589be13842698a04a3db118424a51eb8de2073c2529164a3d305741b28188a3cf479c49484431239479e2288447171d47961c0815d038146a606285cd235146de12585d1236d478e2ec80c708812c261b48b08a24b075489251518ce24542486c44308a224322cdc59b0a5e1672819d03301a5463e8c780d2a3c3118424c51df836e0baa8eec5ad0499423e0e4844f211d281e26f84e5140d476e3d287d4a3b305640c551d78242126a8eac1170935430637590c0a3a7118436984caa3a3067c06a51cf8f9e144a8e6c1630381472e3998180a3931b2436691c7899a47160d887f88e6b1cd40c1482782a619b44138182a387045c82c51c1836213328dfc461209d46f63858756a2b7456c1c75185870246128ddcde3044a3b9a8dcc72d0f020e3a8dbc5af0ff146d62bc83cca367078428f51b18dfe145a8d7cde71dd7089477551ad83c245ca8d5c1e10a3146a61df8440a34f1bec35851a59c06089c6d951a38f8a1f4283dc1db0dfe41ea8d0c38d0306467e3998784a33b02ac069519b82f23a828b1d1630745466633887fca32f05640c446098c12193a8cac15902b6006a8c9c109027946460e082db04c5463e38f87368f471f143d14b0982ba2c228c6c6cb0da61ac28c5c6450dc546261f291878b8e10c28c2c67d068e460e30486e284ab171c12a51818b1a45fe3838742a2fb1e148bdc7d70a2945e63408348a2ef118426586d3093113a633b84e90d6145d6381874103ed45ce37e851aa2830d7c8a051718db2098a847c4e30dd6144a40ac7d50ff61c7c3e7875b0152170484788150456035281bc509206d45be376916d871a45ae34c91698fee1dfa879c6fd21e5448e0ea9122a2cf07541a69122a2cb1454885813ca2c71d2c3c95161a06614528afc67107ca12da8aec38b22b71cbc09e51598d06133a8abc11505cd455640085e4904f1a6439ac735104d454e31386aaa2a3055c25b511fa23e051a8a7c1a9036e051a8a6c11505d1452e2b99146a2930ef42a3514780920872860d0c10a25444e37f9112a28b173c2f751438ae608728a0c6ed071944fe2be83cca27b076c28c513b8362037289cc15509ba19ac25b51378462381289ac4d10a3144ce0ed84f30a311ae60eb818a8bd30eec22086d90935178e2f486b90bc544c60e48512a25f071c896c6f7071944ae0f09042a2531c843c251278a12118427750f389ea43ca892c6f90719448e37c911d0719448603a90810296447e08a831ca23b4214289511b8e3e035288cc55d0b31445e3fd85e690031e1c400511583c21472889c1e10a3544463ff8514a1e7076c28e472f8e5e1e12873c5bf0bcd1ffe3eb87fea1c7171c12b50df8ae6437286ac7af0f1d12d633584b4a1831a6485bc7f70fa142d60ef9042a13304540a450938eb21cf2848c045008e0702844c70b0e75421e2e68440a0fb004403b507383ae051a830c5cd0bdd41661dd849aa0a31bac826c4e30a21411e078860f052d408e0f490de9fc313f48264e6983ca439a51bc38321a925ce0f290e282ff07240bf4861873a42d2421c02120e520ee25190469063007c85b482f8aa64182416c55920b120ae1bc9086905342247f0451b8a0a146a410c50721e5207e1c28a368813103c204481d8cea41f240dc83b10c120561bf8e68901b210c4b9480786f243023fec4ff21251fae1c987ea8fb300ac82847cd880242423e4c39d21310e3e1bc838e84ab0dfc12a451389fa144a1d9c39307650ee61c983b8859b0df4166425786fe095a3c4c37920450e2e1bc838a87130de41c4438786f20e1a22ec39708b90ed61c983b4876f0e4c1db4459872e116222dc39708b512ce27f84b2896f13fc25b44318a0610c2387c7890e1d1e1e3c487868ec31e243b041a38fb2068a399c7d90e651e9e3ec87a68ef71f643e447218fb21c82397c7d90e5d001e3bd80068e971dec3a5471d8ef61c7238bc77b0e2d1c2e3e6870a8e371f3438d47b18f9a1ec2021c7fd00851fee3fe87fa8f4b1ff43d2475d8ffa1d723dbc8150f6d1fde410881e8f8b20843e2479f90421e7a3bac8210ee91f8641587e08e1b20ac38647c390561f0a3dac82b0f691e8641587a08ee720ac3b9476990561da23f3c7f7100d1efe3fb87be8ee31fdc3b84779901a1de238cc80d0e311ef640e87bc8e7f206c39f470390361c0a3d5c81b0f551b1e41786c68fcb20b436347e390621b1a3f0c8290d8d14b63f1852c8fbf1f8429647dd8fbe14b239fc7dd0a591cf63f3852c8e771f9429641a38e7a068a39bc73b03451c3e39f81a28e1b1cdc0d140438e1e010a003c70d000d1c2e38580068e071c0c003432f86f60cba25ac4ff0969122e280848a891b1404246442f8a0610ba219c5030865117e1cb845e8a2313f428850ff83ce43fa87cc1d521f143c61c090f08103141c040451f8a0a147a524c505149143760f290dca1a314248684b1983ce2c6286cc38121b142962be90a4a1071be4841408b8b4a022a850c39d214142ae30790aaa21f155c82f508d83b641ea83ac39320e940f6283908ca05b0e0481e44ef89de40b2131c38504c5091e0f382468497079c125424983ce09221d5c3990755131e28384c687f70e741fd43f5873a0fd21f9c39d07e510f6285843c8877142c21d44418a16)) (q (ReplayFast.packedGroup 6 0x49be2a5926f22fe07ca944c2b7052e0c9419889d51b31329e1598ca702ee20243949052a50f0b3c10f52858ace1632941c29b05560a541678ddca5030ecc648845aa19343248874c09878e0f3c02583e08ef300bc0fb436383ee0d8c3bc87448ecb039c14f827f0eab49ec0fb423d80560c9c070823d0eaa1d443b2874104fe148c0fb4c01981e02246048c0105462c6e2ad8b1aa4ff1bcc1c592710cc149f61c1831ca4f71d8c3a051a1838e468293cc0e70bfa117a93bc38124eb2a145438351137949ce1a98a86a4e31e1c40c51638de60e3a86ac35f155d30ce0b6836c983718c41b94c0da06a083a5dbc3d507990226044855b0aae3452127c3a321aa1172044cc010112303c056802f04460aac0fa87490e52497460d80e3020204cc6104089981e093c600802f24ba2edc60d8c0d06ee30cc15a80890fb10dde1c083830c0a0ae414940898bea038c1cb80ad06ee1d043a487470f561ca43f3845d08be414c08086210c46128c31e810b0cd613740aa81c30dce199441d8817006e1dec0d18703011212da82bc2b524a5329e2fa90568723168c2db424f9802303c127802f015a089c8b19076849f303c01780ad0ad2089c1c08383070a0a6c15a82910526005c2f8853f0c0a093c65381f307221d0439f85a31afd2cc62b380390b16018c22683b6815b1b8436880ad166149be2b3926d8bbe162a935c0630fde162a934c5670b15424e0428087193648fc67e402380460e8c85480628e771e6c39d47098e0a1e2c1d145a58e121e62045c5a52126022a933c09d0e05498e2ee858aa4c314fc31a525f805e458c0fa525585260a4429c80130441494e1c083831a3649346565249a2c607ca91fc381070a48d62d78095049d45ee8bf858a986f168c39f40ad986e02b264bc00907551dbe8bd876e98db15341538c6c99231ebc3cc4c898aa2460483b4c85933a134c4d04929894612944904925924a232c2508928990341940f94c778a0602d40d148bf917e0bec4604c7181c20a8c9244c6d8bee48f2634c70b0e9124364868b61088e2442632c57d00aa088261bc383070a434a056c0ad186d2f4e2a88b1b805e458c0fb4af38ace0eca20ec04b079902b69308c770e821d8c3a387e7246a0a6c01587490e52040c0808af3015a107464b40ad815a071c91a829b24a6188c310835f0dda0c4c636838b18d21e0415b876b18ca480413e441d8056498491a829b083a322463b87490e52040408187410ec602b4642813318d20af415c8c6d18ca0d4413f85fd08e63202579c41d1912156c2ac8c7108ee325a20ec41d192e1f6420e8c9724a61564930802b246a0a6c3a487470e521f9c58d441da4c200ac91a829b083a2f4c63b87490e52040c080817b025e2bca63bc02b247e48d414d81f695e731b415e8c68883b2bcc638841d19212bce268923503720e0436881ab0dba15843188475190a1474640849918ee05b45794c7da19207da63bc03124c200ac91a829b02061c8c3d583ab07a631dc63e84850a1e116c26c8ba09637040c3118687163548f632a8620977705b492a4b31870a48f2056d23f01592c6e0b6838115e705ec1b98c6c815b30dc0159235053607dc3a4925f192e498c056489d86d62702056c729246a0a6c0159261020604040e18bbb07020ddc1c183850c622d6c44e8b3116362bcc900815302121dbc0d180b1015a1c2a931d25f192e48d414d8c37005607dc3a4872924c20e04080810324c631b4932c3591549498e91a82bd18d204cc642525fa46a0a6c61b802b03ee1d1c3f387490e5249841c1925324be2a5a929c5f724a63192930c0e301c2320492e8c64a4bf48d414d86210056040492f830118d1497e015923505360e0c0808125064149761c0838324b703c43078298a4b30f5c92bc031075549563438372a4a70e041c185f10bea0a640788c80a4a31fcc2db524fa1fa0402926c6050525276e19389d58b46259a38cc7190e89274e0c4817713aa274c1a989daa497195454852498202412483b52478ace00e41dc52458056040482481f4a48715c41e6523b8bfa039c22e52398266040291ad23918ca48d491d524183ee18843f38746a47348e491dc38324762a0a91fc557192148f62f78268a47748ec1c18a91063a31a417d82ff145948ee91a8c6524730a8c61b523587020e0c91a5237837206ac0a352358526181461b82b5192d48ce1c183852463012410c520b8946482a917c37b0cda1f82916c7690ef9460e3069182a4573a5c15a8f88a45300ac0f74183813e07140c151158dfe4452913c6270c5a25b2912c6cb0935488e28888590ccd48860d784cea30f02d48c3452d8f5e14b2756c4211d59487e03a921d822e051a90dc06520ca07d290cc1690d06132a90bc0b70172006a90ac15b02b2484e0378069003544a6894838ea423054c336832ea41f192c175519d83a6112c8ce520d8c86043c166520b821618f424550b7a16e1a6a413c359104d4826818801b05060b9a903c63f0602197a902d0b315cd2d8e5bd844916c5480e252849f092a26127ffc3011ffd480618081090c7e0b32810d2011f2e196481052018caa19747cd51ff931247f64b28b66a3f705ec0be8e20a1cf161c8735165839e4592860c66b218147e60e7813ca3ef47d45b584a5130947d624f84a1131547ce31e86609fff04248f54fd9880a) (ReplayFast.packedGroup 6 0x15a401b822b041d370e2a890669b7b15440f94da18a12142c01c80371b4136b60ea86f9071e421487c4dab8a12142c2b48567187243ec62349f393e6135c5bb4da9889602ac0e9916101a9369e284850b0ad2159c63a90fb19f53496284850b190e43ec6924da3809201f26d0cc9521f634b26cfc5090a16326487d8d2e97071424283850b17320f945c14d278a12142c2b48567191643ec6934d7d8aa2417a3bcc55b0ef1352600690e0925317d44949052985b3524616841b1af936762528b829b371bc46ccc51110b219926cbc10b039e1284375910d0a2120ee18a883a982b012c85c43c98a12142c02583d307912ff628485070a160fd41f9801717f714fc2374bed8a0e142c04a85af07f52f3e302829696c72d8c5bb40b3889e264a057c0af01661c0a5e6d1690d292f2e28485070e1525d6198836c92cf03842fb855900560404494d0fd0c451f7e35882bd0d55095605a82548f9718c435541bf8a12142c3ef87cb170206fc2258922924b431407e482d8f7a1e320dfc509037e06b406e807516d11ffe3d8838e8fcb1ffc2f347cb837e14240d6850b089211545ae87cb122d1f7e0df85050a1206b42858b7f173a11345b389210f9701d406e47b1a22e1e0a3bbd1690d2d1dd664080668eb3141428484a523f91d5e1ec807c8ea70b3c18d473d89462c4a385c39f21551b1e163827c8d370ad40fa4699982a43ec603464180960f2231dc6eb0d3517163418169069116761af835912e90f9e376866b22d90ec625284df0cc22164288433d80aa44fa0bac36721b105be37d906c825703842fb82a7020242ec13f410d834a44ea045c9291249010e2a6923c803b010c095810d011605bc15a85590bea00c400e800b221e1d043a487470f561f9c22f8621095e03941fc840f1bf105be00e810d025615640459295056a17d401883970fb2432c3a087490e8e1eac39487e708be117482986230c4213fc085817502de05e4373866b01ca18f434c8823104a1edc3bd848d096e021c385803d17da068a103c3250499039639487b10202128c22e409d8082083a045c10d025615642fa83a700620074004808b0f9607dc3a087470f561f9c22e86210906369c24286551b42490c6d4408b825615642fa8031003a022c6ce82ad03ee1d1c3f386210cb2369a045c00b0062010c086812b0ab217d41d383a9003a0034004808b03e61d043a387510f561f9c22e84831b4e12146d083cd0a720392045c08b250e02746cb408b8ab217d41cb85390aca081c1fc8da301160a6c0fb87410f561cfc1f3845e8117159429c8bd1179a0a5c14a832505a60b3c0458d971b32089c19e8da90ada1b8c2f6859c840f17d4257845f0f661eac3ac880301cb03946d542038ae64a1a086c03101c636ac20d8da481cb20b49448d9e808704ac2fa83a7075200c400e800d0b3e14dc29f804301ce038c6cd855901ca1d043a387510fce369c08686210caa1dda086c29b05620a5c6cf83250662259c6cc40e58ab214fc29b80e505360ab414a8d9d059e365c0f9809d844e1dda021c12b008614fc2cf85f5074e00c400e800d00120e5c04e8da30ab2021c086874101ca0a6c3e582b1055a0a5c14a8d9f1b3a0c9419882cf1b32365c4b381f301161d5c101870a821b14dc2cf83970f561cfc381845d09060ec494c40e5a21e36aa04ec12b01ca1564018809d0a6e167c2fa83a707520e5c3d9873d08ba04342b385991c2904361d380090a6e120c1e680311be903963a587d88163096410e409d8aa6167c2fa83970162027439f40b18e821f6204ec01d008614dc2fa83a7006200241cb87ab08ba120c1e6809d01621c0a04ec2b5013a4a6a058c3b1081e37c2021c0b104e6003400e803107520e9c3a985af0b3e17d41cb8559008607dc07180e50e821d1c5e78bcb1b5636643a8873f0fce20b485f89670c4618842e2866d0dce18ec3f28775065d02c6018804301ce038c6cd40438ab20024006801d00620ea41d387530bea16bc0fb87470fce188431186e70b3e0e5c3a0873f0f5614dc22f845d09fe120c33583cd0fbe010c6e184851b8d010e3208085217e1c0c1bf85c5021a02c410383b100861b1a3efcdc91bea02141d887028ea71d4c3e5c2a5056a366a3a9c29b0a7e17d41cb8297052a0c942d785370b3e0ad42ac82ad1b5636646ce89d5059e1d4c6cb87df0ad21dde2cc8da882570e9c1d48031003a003400580091b5a4a946fe8e1902561d048878dbd05360a8c70b8dcf0b3a1ddc29b85988eef0fdc1fc85cd0b3214e42b782970bda41e2095c031003a36b40718e190aae4a546f492a51bfa003400587510f5604ac14d82a31b9e1ddc1fc84af08be17c494f47778a7e16bc14b8dcb064a2752095c7ab0ea200c400e8dad01c638642ab92951bd24a946fe8bfb17fa0e9c0058397253643240ba816f02f2384c707812b0266377493c83f90b5e372c04289d5217e1c0c05881a30e1e1ddc3e592a32332117a93cc4af09ce49e422d8dcf09420adc58652a58062103c70c52a38bf617f4197529f852e0c94198929ea54315c41e5529f93aa372a94ec53f04994a6e825910ea5330f346d052978db217ba941c655094d36f62a881f703e60a8c15582271b9e37746de82cf250614e410f5295855e05dc949d04b03ed4a4630e928f8b6a1622946c24b0a6e0872945c5af07f1))) (q (q (ReplayFast.packedGroup 6 0xa8c1578caa87ff321c1ff852118ea1c446024521980a00bc2a783ff04fe2ee41c981350a0a142427d850b07461e2c3c9878f0f1a1c143d5872b0fce1efc38386c71916211c2908c83090a117422d8b5d16ce0ee42fc866f015e00fc3ac842d81fa12ac32d81550392068c38687e30f9e10b428945218a12141c1cf90ab08e61482423c5090a0e038c0708c830e16319a3acc3ff026a1414284850b0eb216244238b5d16ce112463f48478a0a2592363c3ff0a0a142428386c716ca134c5b346c784fe153c1ff85050a12141c2428c83073e42ac63380e112ca1a661518a3a87ff09fc1d6857f07fe0f62290cc6718da32621ffc69918f609fc1ff852119150ffe34c83ff18f5148623b852108e21b1c5c1469984fe0e4c1d681350afe2fb46318c0718be1a6464a854b0b460f6423b84711932320c07184850bea14b6296845c8e23141428481ad036a141c3888c8b180e062c0bc89eb13de27b424f89f28e2309fc28484770a422dac23886c7890a320a1ffc3ff18fd148664c8655190d12c614d82b505560a8c2588c9919c6333466144b185460aac14d8521096231d46658ccd196112c613f82a305560abc14d8561096233146548bcb0c0a18d466a86a9090a336c67086df0d9e1414284857f19a617bc28785df173912c613f82a3053611d423b84b10a0a14240d681b5197e32dc242818b181605e44fe850f196912c623b84b1059e1a6664a8c8b0846301a258c6050a0e142c14a801707ea11dc23a827f0a12141c2858ccd1906322c63d848509622df42158c7e8a430a8c155829b19b2321c6668cba86371e6c3a4427f980a349413f8e0f026208c40d681bb028e141428489451286127c4a3427f8d8e347434c86c718f2211c36f86cf0afe317c13f85ef0a0a142c5478ae715a60a8c155844b12d231ac56488f5059e01d418d427f8d8e148463c827f19d201240dd86db05360af415d82e70432094412c8c9f217e34b213fc69904fe14e42a88710908f1b1c2ef8d2c8e23317c388880b80564a52388c5090a0e037c071846f1a411b1e285850921f60f2463a8c7f082a1a6229dc2af18dd148613f853b1b3e148428485070bea17dc69090ab12d114866028d9f056a1534692923d10161d2c3ec8c0484ff305463c827f0e22301213fcc0504fe25a45e58d21108e31ac015822f0aa207d43a487291a4a038c91c427f982a31e402481bb0db609cc29082e7043d081e3b1873f04fe167c1034521982a31e486e9147180a00ac151855104a231e434c8259193e02140fb87410ea21d8c11d852b0d8d04d62b285690ace04d47078c150a423012423cc1517c914862b48567026a383c290856518f21c4615182ab12d22f4c6354135846204d2294c46f08fd04d62b48567026a25a4290814d8546301209acdcb00b2148414d85670ad215940dd85050a1206b4283850b0afe14a4635814d026a211c32e898b1b3e181438890fb07ba11dc6428d268e2306ec36d8c7905d242e400982948a53372c02c85670ad206ec0d68c050262051c2948d9f0caa251a294cc050a42181415785690ace2f2c6908c0501c6372c098801f0a420a6c29485650a12142c6d390fb2172384c637803500261c4434c8703052e02141988c629b4f31e44cec2cf052a004c94349698a12142c70c4847855a14862b385690a4234923c8c0311b451c9611881f48d8f0b1c1678cb301c209f2290c5670ad21c946cf85210f22369a290cc050d8e159c2b487251b3e19546fe88470aca14844b484710a0e267428289a109a6349a4b4c1bb035a051c18c83c921ba31e2290c6c70ace15a43928d9f0caa1484293862110121ca469080e320cd1b1e39288470ace15a42b28969180a04c4363847f1c1e0f245f2cc7917a7012494347918caa1484293879092d31424283839f21563014363c5670ad21c946cf86550a42149c31088030ec615940988e0f12d2369c1e48c791966437407086c692d31954290852722011c962b385690a42149c2b285090a0e1c94690839f215611d43018dab1b4e11bc01680df00260e8c51d90b90f1604c463c8be519661d8c82947259c2e1c94092876792d22a42392cbd30ece41b2389c7130e4941b62b485671c1e1484010823103ea1d24394871500ca000c8364767908e159c2b485270aca0f2463c90dd00924a1c1638cb301ce09f43b3872920db3014833c02b0201385e5e988470ace15a429085270aca0ae415e8dab0056038c70b81010e461c9c3b1874703ea08c470783c918f232cc829c6c721b9385e01581311c1e0f2467492950d312f4e5e98da6908f211c6024791805e1e42423c5690ace31ac692865d037614240d685070a1604cc0a488471c2e038c0708d212156386665990fb18cd385e0dd81ad0292159c2b48d2518d604cc32e85051342141c4ce85210a4e28ec6d384d31a4e11dc34c8d9f004a493c91e4d218a12142c64190fb1a41384e85c803500c9383e284850b17ca43ec5ea4dfd8ace15a49258d24999b0b3c18e4c6b8a12142c66690fb18d51a66284850b0d3137e681a87109beb00dc90d49698a0a142439ec9690e7a25aa4b4c49f094a25a26f8c2cf0525301662f8c04986f152c61b4de9859208326eec3051b9f04e4397838a9757134c5d545b38b6616226e5c5690ace34926e4c5f50c41317e62f841b1899210e01b8842841f) (ReplayFast.packedGroup 6 0x320e00f8c829acf0b2c09c82a70cc1356637386190cc135162528ae69a5b002c008807c9a4f012402382ea9a4b1bc40e784a50a2925664ae849f12b12b7625284a315b11e6e4b08ae909422b723a7c74f0f3641d2690c40f086133760a0849a8fdf07543f74cdb95960c4c5584cd5a40248b41c54cd3866e093265ac1cd196932fe8868514996b12943f74caba1f242143c447ef8df245f43c440638fde018a653c4f10d55327e075846e992b288c49d84a1143d323e31f866499170f5402592a0955f112c569485990b214521abc35706ba0d3c5574357954a0d5c55f4c87943228a41a98a16990b03a414a4c83806e083c6fc806298ff269463dc1d9031131e602583ca98ef03840574c71945226941af8a1898df004412547658bfa1d92635c02725350a8601390c8847b0a8411e4c67804e49ba2a7c54f24bd318e2a5926c98bf154c6534c2989aa430260fc02b18e1302e18c909892e748cc4b94861870a21824a1c0ed12851f860e487e08e4b15443924c07804e07ca363c02b0d8d05be1c0816e97e70dfc63b4be5816a46225efc15722bd226e0108dc291270d649084851838e450240fc681103d1e2637c8788909f02f484344ef8a0e13ba1ffc3ff191d2136427884d11260d44428484d86a60d7c426484f9122226c1ac884e97b707a40f38bd786de0dd40ae834a97a702142d1823a978712e41fc4bc18c9a475a5dec56d0ade1b8a058c57301612ee62af9258976b13b45da42cb8c7e0b2a219c51323b610ca5dac46116612e0e37a85b5216e423a5b5cb6d121e112c5af4b3182be132a51dc6d90daa184449f49d9835e069c0c549d78aea0f2a027c04f038110be055844b085d262e157829f1d1926160ec80b90381260e6e28d8f217e38124b4c96905460ad47a449699d760a94745496592ca3d6c15a8e8e92cb0a941518ec8928f02b4113822319b9250e0da81b31253460c14b48478a1602f40e0482b839a04e23f0c4d70a2112c624f84b08f430d3c1a889d88f270d3c1a889d68f1f17442a3478d8daa1fe23abc6f910551ce6055844d0b7e10ca34cc09309820fe2337c6cd0daa1aaa328c1dd1042484c2fcc5072399143e0e4818089631bc48f944ad8fb61e1c841442d80560ad449440af8bee09f201ec03d015e309423b8d67084635ba057c03d015e0f7623b80f5985235e420d8d44815f09fc2828509035a06d428384d1015e12140c580f509c2136c5ca40f58a0a142428389fb09a627f2057c03d08ea307c20c8d3a807b00f4602403f890a48ea01ec4b10a9e09fc1ff83ad0afe00b41d187930e561d2c01e869907b200fc5e58605015e037c07183dd01ea41dc1178cd5059e0ebe15c8294815f2f2c2a7802d07461e34383878f0f7e0ffc13f83ad026a28ec14d80af095612b42c48d3b0a16112456040af979606ec28281ad0db617e201fc27f075a15fc34c83d9007a12c42a7802d07461e3c3df87930e561e2c0578a3b015e09fc151803f196902be06f83af091100fe5de87ab0e0a0e4c09a850909f6141c07e8739196e121425583b3077212a45b2845d0ca202bc01f850f0cde10b239cc473197e05e46054699807a12c42a78699090e32ea34cc03d07fe12c42a78bcb1ab2038c51d829b0556333466c45f9999a052490189888913038c0708cb6890f038434c43dd820a03f414d80df01c20ebc65b8605052a0aac1678cd4875f1424283812d8c0611ba01ec3ff075e09fc1d685090a0e15fc092803d0c0611bc00680490ead00f6258854f005a0e8c3c68707007a3564071812d024a04d42c4858b062a336432d8c25252a33ba096c03d1a82177c6b7403d896209fc01e8485183e105469d403d87ba12c413f83ad0a0a14242bf803d07b22d9a01ec54f005a0e8c3c68707025a1e2c382813507660ee401e85090a0e15fc25285890b7e112437a85130f9e1e84218848707ca2d92243c3ad07b10f76268847a875f12c413f854f005a0e8c3c9874b0e560eb42bf83dd075e121c268847b0a12141c1cf90ab09122fc465d82a30e49122628386030a1211bc06f839f21561414099813117b62f5c151810302f625945ef82bd1615121e1d7848708e6359c0988bf2890f0ebc0d681bb028e09fc1d6857f07ba12c42a7802d07461e3438387930e2e1e2c3d587050a0a1424244813117d61214071848716cd1226382802d0a9e09fc5f8823116623502243c1cf075a04d427d86db240604c4250858917d62ed41d9845d0b7e112437a85f90bf61f848e743af835a06ec0a3827f075a15fc1ee84b10a9e00b41d187930e2e1cac3c585050a12141c2858985130e260c4c4884712860ebc07191f51ab10ebe1d7839309f603f40578703039205541f4848717862fc46ac80610912112c04c918e890f13ec243848517821ce42594943835a06ec0a38505131214244c2847323ea359a423c5090a0e134426b847b01fa180c06f846e896309fc1d681bb0a0a14240d6857f1a1e30142588be307ba051c098898523ea2622258cc050a12141c4a18d090c0611bc00684b1128e304c01580df108d251e1ff804904fe0eb42bf81250ead250e6028d0f04fe0eb4284857f090a038c2a8802b0962304c94a8ce7128604cc66582bd07b22c2a4a1c0e30056211e8648d188f6b181431a47598056412c0fa47118f6a203a363c2ab03e9196e15e83228a43)) (q (ReplayFast.packedGroup 6 0x8941188ee8a0e3089483852e98b0e198a421c55110854b9e6eb82251db54a8e36a92a2a5cb38041128ef2949b294c527849f14994b8696f92e0a5c7288c8728a18a5bf08b496f52e19db208946ea52db86420adc89d51a5a5b6469296fc2231b6525065298a4f094a250296ec26104d14b6e11882251ded25c617d8970a0e300dc2ab802120e207d2959c55703e9019e01080668aab0afc35482c0829f15540a7512f8c5e158a553caa7156124de49b92b28fbf1b5436687de8fcb1bd43f247b18dee1ec48974fa98eb60952553c9c306a22a9a58bc301162d3df672284031ef9319e7d48fb51f8e3f246338e4ca56b073418992d2a5674ad495946638de6198c1c752d98d9a44aa96bc63d1b3d2aae55589cca5471b3495152d5a04a2dd266dc44f0ead2cfe66d895496732cf459c8b3e8c531b5436c8628a5a71bdc1c74b4d969a128c4be52d18dee17928bed17d21052ce62248b38a10b075437c8515210a4492967d2cf1395178637b85e1100244b2555c35115554b3e1a88aa8a4bf43c492f90d8a59b069c0db80dca5972b1c2528954926f4ad40e681c7126d2cd659a835306be277259acb3506a22822964c0f108fd3b167628298a58f478427c4b37889e43824efcb3706a60d7c4ef4b37941e0d4459b523983be1b3482148598d6e48e2258c6f1093e2164258490b96ae242a962c1af036e025c8174fd989d61aaa204c15f0d7110162028fd90812108c20f8fda8cc749c43314827813e209a108c0410421413637384a52099373e2518dce96af4b144698359120104e618684a5027123461ad834f11a11db63798b568ebb1d743b652c586a60d7c46852c3a4e247ca960c2af1d754afe7c286551f1148f67c0900b0cae401a78dce9305463c6a911c1d50a29242630984d1244522f645e923d12120c34460523d860a0c1c46548bd952223e418988bc91ff467c95d48fd8c7e0bec6cf48bf91fe22fc189830111f923fe48488cb05f223fa640cc8100c9473636c923d0f1d022e092808aa2a7411c23d508f8daa1b348a94f578daa1b648e64b578dce2d5a6bcc6e10dbe1b6417581c11af23b1637086df01d2423a5d5cec505463d5a4d1c9a317554af67078cab10894aee379838aa573278c596835916ad2eae5038bb09347281c5d5499993464ae44cc899ea57312942518b9c9333127c4cc52b78aea0f3a614c5b518512d4e37886f316a5367e3798d9e9b4f1bcc6d34b278c7a18fc59352b583aa07240e78932a3ff2f048fb45db8a5e176a8fbd1f723fd38869088e20a5631bcc95852b392fa070c4f14dcf8216373a955c60525552bd624f8af496bb127c2218b5c968f2d1c22784451689176e29885daa5631bb45d8466f8c5a19ba2a1c6d50db2150c308846b0035473e2d383f691bf114422188dea0b71b8436f8fff239e416a66ec0ed06660a4263ccc7919b94abe04881c096f72dec24f8b68a55b0e7c1cc8478a557183c23f52a98242183c17552a783620d2a952c6e7094a137c288515f89e6445227ac4f522293ffe2d4824899071ee43c2476f839e457c3e98813094a1bc4084876f19063ffa314c6290c21359e084863f1acd4a8e31886aca53f174c2eb86d9073e183c4b681e505d54a6e60483d8a5330a14934487b90f621e42a352959612285a944c1fb24194a1e1a78a1697cb2f943d38784a4f315b42cb51fd863247f2937c305152149b6275903ca4d30b9c172811d0439497e0b2824a82731bac07b84e30271493e36a86d9051a493c175525988c61262928c1af0101442e8858510a49f06bc1a5524b8c62329a0c0c1e503d20b9209cc1c30a221f4c3e8872d0e62060409c52438ada165291ec3bb23e91e3e2ea878ea47727341af8aeea47348442a3522d86c227026e7c1cd1b9d486e36a86d908c618ac3084dcf81ee0d6c6e75211873e0e6c24a4c839906323a307c1e9073e183c2a3483f907a20fc2a3488b9112222c2a34885910622142a3520385f6323a8fec28522ad3ab602982ea9c43047c24d46b788c64342333cec11d5a3882331c6670d6e198a8fac4630929476e231904ea3af077c28f51cf811a092a3d1cbdf0f462f928e6c4cf035e12728ccc10b1bf132d61898cb4a31f463c18983071299463e4a9830d150d46260718758a2db0d7c4e55161958e110c560515f894a45763788514a283027c4e1513f8502415289dc12105d5320e6418cbea23b0a64160463b8fee18ea88bc1a509954436271835f195505d61408174a2030a040ba90fd835e0baa165c10905951e2637c911d0f1143865c984431759432631e848ca18b1bd428a50c18ed60b323b7d201094a1dba85dc5671911018e01c806324d142e631f83010cc942de1d290ab8c66158a3bac0210ee9423e07681c0a08b1294378813d208a198283cc12105d130366068740a0db0da43585053a4a21d1204ec56b0139412e0d3904295bb2b743cd4ec981da35e2747c1c7100f0d7c40347c58f8a1dfa70cc4491445385e19882c0827f11cc827413b827e065409d418183360602709cdab00aa17644eb49a3975a268c2508ba29c1f1bcc6fc4dfd80a2087a6fcc1cd22b9372e82382ea968f2d4c2218b469b8705a41a54dab80aa08723a6c569041e1d342c54cd58de6073466a4da7839a367e1c592710cc9329e36a86cd194d35e619982969acf1cb43b588131acd) (ReplayFast.packedGroup 6 0x301a51bc64723f91ade32286b68edf193483c462f8afa36aa1d8c6e70761039607180e48a530e148c8437b946e1dbc1bd8add03ba426429480d90c5e495a51bc76f15ba01a4037837b0a521b649798a37162b206c5ae4add86f614a43b786d91a5a4c7c56e803100fa01240258a371c422034735906295bb1dbc2948d2d1472473c44b4a398bb2173413447e58fca431240dca3905ff206c17f8311162922767c682271db5206e58f82f7168118be299862f058a0b041b38ec48f3708bc1118efe8a531dbc29483d707320dec03580750db21e6c406818125e60b94142881b216e24fa40dc269216e22723cdc5290ede0dec366912b00ea0f4c36a86cd0db2206c2e6879a92b3106c2008e3a90370f4c36a86cd0db209a42ec879b8c621aac23884eb092a2d1c7bd856d8f362b744ac45298db20dec3b780751eea20340c0881b00d61b8436f8c090ada3f843b7837b00ea3dd4406806b103630241ea8bc100e21b640c09209002e1b3436a85330c5e14a43554c098db244bc604907920aa413c09092f7050a4a7a7f0d24321da173c94c4c098db206041ec912f0aea30242ec92990f1d3dd61bd8b5c912f3fec3e6c89708261f32708cf85044e3b625aecf7516732ce4209841b1c712ce671e84211ed928ee3788510913b1b64406881b03020b94142896c8fbf107c2088e3c8b2f0034009807c86f7165c8d985cd06f61f7c26882ed0c534584984437b8c62165c8d987df09a2173c3b7806b00ea4c442e682ed00b21b8436a86df0d9a1b6435682b7218e4c3c96d8107256e0f641bd83990b96172436a86d9216e11c4308884114750dee1b3834d167218a455c889d154a29dc55986f106f63f8259ccae919562af2314ccab1c1e25722cbd2f50c621dbc31489d70fbe0bb436a86df0d9a1b64356834d16724a8c18c91d512e6492c2cb84d116ba45847798e10a54718a43b7803100fa0124023930e8b2f15b42af8596967309a436a86cd0d5a0d343b786290fbe134436c85d7254631e48958b3916bb2d749854b399672428c80452a38daa1b34356862925ba175c2e987df09a21b64895859b069a44bc9928b3926153f6e25e816a9cd7492c8fb4629a5ea18a2442c547108320fc44284a110fd18a631886d90ede39ac1eb92dd0d9a44ac03a87df09a20bb402c86d50d5a0d3496d930f0642041c13485d30bae21049818ef315ba42dc2388629107d21061cc84d1216e11c4314896d1082266472ac44f088a22923e6c7cd08363952735c6d50d9a39ac2b690970d5a1dbc96e80750fbe1b6492192db261e0c8429981190a5139ae95186d925ba1dbc035807525b64c6a5a3c5a707e5225e44b8403082a3f6a44bce5f07fa39aa44ac2271ce5210644b92bd10822d1c8f5889494a329442278a4ea64b0c845b191f6a55318c41614b63a552413a5aecb6316ba4b52991cfdf2643107c737531f801e005403e49d78096275a779cef3044e401a98ec141038122de2518b8e8c530a143144897916e36b444b531ba56e0f6298ccfc7044e3b92397c13d0e5e0e1a988c04925ed386636a86d9093a384e0d784ca898b13140b54b3f9dc2089c7d142138082084a52cceed044e3f8a3e5ce1914b11dbe3b792cd2622435c8d986d90bd6173c2e5829b01961f2c59f82e9101a36e44a08edb1f1e41c46eb4b3f9c2615dc5e091f7167e418a3e5c76f0bd6172c2e783df1b564b3498890d723661b641748db90f964c5e511893b262b12945135311a59a42043b7832126221f7c26882ed2366172c966930f1c262f048fb9313956236b456353118ede17ac2e785cb259a0f7c6d5930fa61e0c823e5c5cf0aee1f2c2688db9101a3842987c6d50d9a1b6498782eb056e1ab2780c1e1215d36de6db8231044a3c02987d2ff064115de2bb821aa61b3b941128de0969b2d345aa4fe182a602d47f04a399486294c17d8a3890032004969530b958e448c55847cb8daa1b343e55025a04a2b2259ccb3921ca2b1a984cab10eae2b1a983ca430eae293a97fc2b905d54b4620d8d889b8f286451382fb142936fe50c893b0626289a3b7cdc725a2032c36c92cd25ba09a498382e904a2176405d80dd03c2077497f829b0ede4b849848d89217e36fa984d071083638923b7ca2514462854513893b1c321dba7bace451f0e10547ba530784ba09a26e3d2d125ba09a42ec80bb1b8e36ee983822d044636ea983cddb044a3b7a6e3c0dd03c2371c5128e191f0d371e36c92fe9b6b382c1138db49b23364485f8dc6a60b3be41128e0495a72b9c2218ad2a60728643ab8a2294b329642218a669c33386450e4e67883610047335301888a2e3a968d2dd0db24b449514e15a6023c0c1128e14a60308c41138dbaa5a34b3415b826905d602ec9688320a59f4b3c55c52ffa59a09a417480bb101a4b460ee80dca25b2004896508983aa07244d5480190024b42555caab1575384650c8dad144536de6db82271c2138b61128e2c9b2701048444d879b0e089c6c952f1a5e20c8297ec31105fe2a5a97dc2c525e30b3c1614edd81c646f26dccedd25e208bc1118db8a5e34bc46ec4edd845a08c41128edc9bf737dc1fe84131bf54be62a885570ab63fb297bc57704394bd62ec8268a5e715dc130821ca5e3089c6d752ef844e3222311c5f70c4514a62758528a5db17d431152eba5d637941138db0a5d7)))) (q (q (q (ReplayFast.packedGroup 6 0x35ec38e92571e011c760fa84131a251b1611086cb2086069c24b81df0a2e1344846912b0c921b642788c1d09fe1b141dd92bd16511b1628184ff033a066435d8b4313ee24644c78b8917160c4c1af8183233e0e2a2f0c71d0a8d088627f850104421f042f084f117351786110850109fe1f045a581f5186a1b140cc87310dfe2e5c89989fb06be247c34585e0923f14043e084ff04421cc45a588ff8a0213fc89989fb06be1bfc5cb86bf033216d48b747318a0213fc5a5851722564234268891f13f60d7c47f87310efe214247fc19d03051f065af8c1d04422c8447f83bb0a0613fc3e08b8b09e31bf427847c18a062d7c60e8221164223fc1dd84ff226627dc5a1835f0f82078448c819d0d76027c27291a08f83140c1dd84ff226627dc5a186bf0332146428f917309a22e1c5c585b50f8123fe47f85190a3e11c42ca83d891ff44cc28184ff033a06640d381a903c2077c24d86cb0db2145c278844109a22e2c5a18b89131e27dc48c835f062623fc0c14b219a56410c366851f0a0613fc8b98b7d21d20f0487b81b7024211045908b431716263c5c382f9064216d466f4b7d8a7214dc28184ff0a022df423783bd002e0fe421d4d2b8a0613fc28081a7035243a45be8c73877a17542204b5f844231cc0fa8c1d0a0613fc2808d2b0d9a1bfc37e8b6516be2dbc5b984410b6a0f142c98d7a9a57088428b912b211a13c42688c9389fe067435d8b3b16e627b4487835f013e4682594cb2916dd31ce0d490430dfe2be628184ff15f22d7c05e8b2988a6243a57cc4ff16dd088627f84fd16da13f427f88b10a062e142808b95073e30743638bc123c62ca457c8465239a10ec22081b7011e0314985801b04420e9c53181fb18e6104c6494d11887610f436c8d0d836e127267cc43b087a1b548e044c7898e132436a91c4995f05a48ac4c91899e06c421e4c6d9a660ff4689467f9eae10ea33dc67b0cfe151a615c5cd0ff1309e2ac868f05624bb25fbd32f1a212bce49084531739201605e84408fdb00e422c8c9107691eee28084fd16cd1c9636c8435093918862b786450a8d162612c862e83eb07d439285890836308a2c4cc350caa1c942ef854d266a1eec3df87bd0f561fb440284590b12149c31082b5189d07d63928af3186a104c5fb81f518852fde392841b184d2bce39284131a1a105c2388d64905b031400d47c186be45ba392cd6d105a307461a850109fa195425387bb0e0a2bcc695872517ee0f4c92b4725986a140427e8655094e1f043a5872518b920b668b8c350a9a3174016882d1ad91b1e28184ff0a0213f45ca83bb170907d62a6802b056a4cd43dd87c10f7a1c143a5880515e61b1c0fa8c6d19f233241138cae983b30d48528c1d1855357602583d300f930766ae8c2f20be1eac22c8c1d184f11c420b8c26a0bf140427e87bb2506308a6aec5490836417c20d84191aee1d043d5847108b2357299cc03107a6455282fd05f056a3172615d0a50abe35ec20d8c2aa14b429468b841b18214cde1dd884ea66b140427e9282a66742946889331882e345a997c4131aed20b628084fd0caa20b41d14725856a1c92852c415082630ba416c82d094d11662fa84ff0a021162657ccaf214a31ca6c0c50109fa04c4254932f0f561eea61acd81083630d2579c5030a022bca363c22f0d8d4cbe27f850101c6116a996c6ff20c109f62fe827ca65701a486b53298dea144a7bac0b51ee91e260ea8788a64f3ffc91a87f89077072c02f883aa5170254945530f8922211a02ac055261d4c960ef8518a6370dac359530f8afa0f2a85ed0bd03ed4c2e324849aa3bb0e7c23280c286730ce48ee53038a6e14c42cc4293a3060a4a920c55924814bd627284d913f54ba630586070dc54b762b9821ea58718042ff86e2a573074437992c3071d44a633c834aa1c7016402f8147132d336605a90e299af336466b81c08bcb16fc22685e49943074465051198c7a128c33244f189e2145a864c3bb20b235fe0db8440994b074402f8ca1a252035262dc10b094643223fac3bb23c5179e36085e687230c4c841414f8b9a1bec2f780bd109e4b6c95c85cd0ff2142c37d85dd019615c420e814f22320e4238ec01907f10e460ec87f50722062c38e86aa8feb31ec356871d8cea409a1c8c6a1030a1b8c24981c0829f2ee4343816d247e4464600814f1942106c652414f9802009c04280a10e3a1c6c3fa874918b6053c1c84c5b98b61f646bf52db817a076406e52bd8b3217ba95cc0bd109e173437d81d90bde0f5406e52a395620c44565529f8af21b8a94cd0cf031549ce0f28262a4b32bf4131524ba2e20baa096c481025a11ea8c3c1d107193dd62e391871eea095a8fed12901a5412682480fa820b16fc08251f580f601140258440a3232a149398a92a2ab012c03d512f86224ba2876c5ab07e5431624d808aa0f313dc35950558daa1b242f74ffb8b1e16443394dcb82422f04827862f1b953f8631886b29ef704541914f758f4e1d7a01ec03d1859041637b9155071103fe0ee81488003041400080fe98d331a40f74ec586a626a2735c9ab14960d6451e4b35966a4ae271dc1dd242a0622710c117029136ae00f83a2885b15642164c5f804a317a3b6c6f10ed93026322925896a71bbc5a942cb86020b2a58fc64523e9146e0ef851a8e4b00843924add8aae) (ReplayFast.packedGroup 6 0x13fc24e84a716dd127611086fd071607d430986bf09fe066435d84a716762dcc24e85610aba131c68b8d7b0b0e153c1ae86450871131e0fa86130d86066435d85df0f7912760fa82f304421bf41c58635053613fc2538b730dfe2be459485b50aca07842c985191af611dc2c3854f1a2d10d608b889887170e2c27f850117310e2e11084ff094e2dc2179c22107161bf421a82f30d8910e634b916925750bce110838b03ea180c3658499209e43440d3851903ea18ac23b831f05e62ce466f438b886a07d430182210d9a1b2c27f850109fa2e5421c838a886b07d430182210d9210d490c84cb166206940d7851903ea189c315850109fa30245d089fd162613941b0837119e110d611081f509ce13b4315891f0d6e129c1e2c4fd116227bc4c480f716190e7e21d86c70ff10e2e6868440844307d448c89270442180c2ff838b1a220eec38e878d09310e2e0fa82210c06249c27d8543086a0e2a110c39f051207d41cf855d20c214d4298852f098e0f14493891909f613f425c84c1097e0e2c11086c707762df45ba86dd092613b43198453038222c44f78b0d1222077407b8988873f249c263839f123213ec27e849d08c20e2c1dd88a0873f0e7c1ce839b0cfd12763c784790f8219ec2a383eb0ff206f424e86e2898f0f14493891903ea13fc27e847308720e2a1e2c927123213fc27e83c50872249c0fa89fb071510e61dd8b6c878b249c1e28461098d0f1649389190c0206c421c91d3078918061f5892703ea159439286d30daa180422083bb16fa003c29a83ab0f752df61ce81f50a8e15843dd4725924e1c941dd844108c23862392c4fb03ea249c392856507d60e745be85470ac24cca5bec00f0a6a0eac99947258c06132c0d781b30e4a4b0a5b4c4fd0a0217542298b6712420ef44024b5f8cf6151c1f584cc96972eec2728cf0964348644fdc4752665249e48c891f89fa140456c49198a2e246427384f10d89246648c80cb0a2e1344821908d034e06a42f484e709e2324a48cc51703ea13fc23984e7071644ac1dd890e91ab106c20a8d16916307d462e841308ee310a457c1690d060d1a416c57108391fb62ae85ee8f7b0e3c938865e893b1b4c24786c6878b06f40db84fb0dc612741cd83c5086e0eec27e88a1051219ea24ec49d098610ea3ddc4fb0c8a1eec37184bf17ed1eee5df84131789191620893308acb17541e284408a874b0c30185ff03721262236c4130bbe344a144c1f50ac2150c69a83fd1a2d088636c8645071507d611081f508da0a22254c3bb210d11b623681f504421b2c25445438802104c67f44a989ce47840d38518894f1b3436590c888f314e429e83c50f8111b60fa82210a06140423684e70a2e146437f81e11702114c48b446d88da07d41108c1d09ce13c49568517227a14648e486ff034a06a40f083eb207a1104280847908a62da4457914888f31404493892311aa16d42728d7688db07d411086cd0513139c28b41f583ea0a2423f41f585121eec1108c1d0a0213f41cf81f508c222ac233878f0876116625c848083eb0e7c14487bb08f208840fa8c1d0a0213f41dd83bd1156119c3c7854707d61fe40d481b7017a11b463683d514ba438c5f383fd17c10a263dd84790442307428084fd07320a2422c83bb077e22ac2348467074e006c3c783ed01821fe222cc3990a0213f423088ab08d2119c1d384710f1e33e422083ed10590a263dd847903ea30d428185010aca24641e8828917de355c3f68d228513140427e87bb08f207d461a856512320f4428182890f5a11645f48d1f00720ed43cc87bf095204c462742898a0213f43dd8479183a07d41108c350aca24641e8838b0f7a129c25482890baa15bc2c78441173a06dc05e845321890a2628084fd11560f441cc867b19220e9c28084fd11560f441cc83eb07da151c14491a90b290a2628084fd11560e6400d816324da2e8430c8b130512150c6bf80f28acb140c28083d307ae478c6948d5b08b21eb43cb83b320ea15948a38c8c88db140427e883912420eec23687c08f7722c43dd850309fa229c452850116fe11e411081f5183a11841d3811f07a224666b48bf51ab6360462c48ff82c6006a458c8b1044122ce2298b8c916313f4281850111622dfa3ddc50309fa14045bf8479044230743dd88b188c211fa3ddc50309fa229c452850116fe0f4c018811f88c22c7c8f684970da619240d7811f0a8e0fc426744798a0613f45b0822108f211843dd47c18f1e10ec22083eb036e4c2c2a344798a0213f423c8b668f1b06bc0db878d099d11e6110838b08f21b64322c6d5086a488424c447987160f141cd8221183a19140db87f90f8212fc33d800f075611e23e0c6450442307423f84fd022e262492b8bb5259a27bc488809f1846300c0988bc68c8b0e2c1e2839b0442307427e84990da6191436387f90e630fac45085468d8f06c421b84ce8717125c24a81b70db21102110c4fd09fe0e2c4588503170a14045ca88b30442307439886c7239a35fc24b473187161c7627f84fd16d90e2e278838b0d8b140427f8b9b0e622d2c89992f511fd0e2e27882210d7e140c27f81990d761b1424c90d1034e146482184d10dfe13cc38e8b4313ee263c5c48b8b170e0c4c1af85b522d60e2a38ec6c5044212640d390430dfe12540fa8c1d09fe0eec1e28b290b26)) (q (ReplayFast.packedGroup 6 0xa1632382e905d60a1419144b78a26468c25b4229845208ac33246038436086429b8c6e8c03091c04692ae8bff0c4484145d78daa1b7c3668bbd212d153e2a78e831cc2104c73b413b8276164e0e691b88b17106420b8e5e84fb039c13e456581ce49ec13e454f8a9e105421090148a9f3fc420d8fe68a87150c20a84212021150e7f6841b1fc5140e36c931105d110d620984348a03009c0fb8719014113ee851841b08263962201c4031cce3fdc2078e6e8807402473e84031ff9131e8f78aec88db14dc298859488bf14f429a859484f7079c9394275978218bc3b74205870a1bfc2e786e28403157c2b883d10b3107f68ca818883df089c60f4089870611b40448c012126009c62081fd195a494c15a81ef150507f60568383054607f4541827b04ea07ec102886b18d107f61c1838514e209d4539408998020a6c044910f1a2902260448cad03fa038462041fd8e82009c8498383040221bc1c28a73015a1c0c0fe8a1484030224656846d015a0e1413d82c9198e117c67282bd1882300468d802b21261f643a0820110ce12760fd8854840302b41c28703040a0804508445f88da0c9c64d845f1a290226620829b03de0e0c1c0925b1a0e038c04481b90dba0e1413382691a1646cc24c8a9d093a2a6a0f7c3830702496c68380e3011202b40dc86dd070a07bc0fd826704d2342c8d9849914fa29ec24ecd1509420a820f7c3830702496c6838397015a0224013909301c60e140f787410e060814508446d815a0e041c1838508da3104600802b212629d443981fb040a127414d81ef0e821c0c07080e3195a496c683449d98820e0454282a320ad11e60fd8a1688db0e041c18a9488bf0e0457e8cfd081e303a21cc5690b1510d61d08829082a104473f43c7839a0744463439f822a0e0c326876f0dc60bac18c833f12850e2e2278ad08307142428583d103050bf6242924685e7113c99442218bea117a0b1c16301e507d63a8823a833b30340f94199870a175c37141838ae20f1a09bc13703ea42940c181990a32069423a819c833304dc273818383ea429423b8503030613fc09b8b4303ea184c35f81990d764c9489e8517131e27dc37f86fd17122e1c24e8b8a833b132c3648516826f060c0fa85030a0213f45bf838b073e27e421c8221078204dc64583d10afe140c27f84fd170a229c452867b0a022dfc30986bf033a066435d8461209e2c8c17e899105e618ac3138c0916222e445c781af01ee0d84903903d102e13448e542fd88c2184c5c790cf09961344275814b17220bb421a8b4485e713f4281850116fe13fc5c28461209e2c8c2bf86130d7e1aec5c79207101e20443b487f7059609cc1798169166609d45888631172211ec1ac84d10d2d0bce45388a50cf6133c2658b1909a213ac1a58b9116660d6434b41378716060c28184ff09fa2e1445388a50a022dfc21c8221078219ec1e181f508c20bcc1f081371322434403a86cb0db2246c2f788b285e711dc1d384cb0343059c47f41378a0213f4281818316fe088427f8b8508c210e41e1839f13f2229c45281990d760f8409b816702d2058c599801b00e211ec48d84d109d62e441798826826f140427e850303062dfc11084ff170a2e3c09b91e10db21b2c6048461209e2c8c17e838b114e229421c83c10cf60e7c4fc81f50996133c2758b19172218d42f78479057a2e342e2846d098d04de27e8503030614045bf822109fe2e14230904f16460bf41c588a7114a10e41e0867b073e27e40fa86130d7e06640d086bb035e132c26784d108ee13ac1f0903f1722016423c82f30d26208c396876b026e0b2c07b827316220d2c15e84c796660d6467a44799992104c66f44398a0613f40c18b6109fa060c281838b114e22942808b7f09fe2e1421c83a7023d10e627e81830a060e2c45388a50a022dfc27f8b8507b610e4039811e8873060c28184ff09fa2e141ec850116fe2f04591857f03ea184c35f86bb13222e3c90388110fee118423d84d109d62e44179869285fb0bf452b42f388360bca1cfc1830a0613fc27e8b8509da0e7a1e2c11720e50e7e28184fd030613fc5c2815f0716229c452850116fe062c4ec81d9121a43a433d8bb4871707d42b0838b03ea158446a438b985e0bce2098c1085131cd434b42218306140c27e8b6083070bcc0fa856104421b2c0c184a708720e2c3648289266612e48688bb50c660f12144c28905e70884365818324220e2c23c84a708720bcc36686c909fa1184398839e8307140427e8439030622ac456838b05e6088427d91c907d6151c5b48b9d0df6088427d838b0d9207d426389fb1661131e0fa84fb07162c8426344fb8306140421c84fd115622b41c582f304421b3436481f508ee11cc1cf83eb0a8e2d9c21c82210d9a140427e83bd08820f6405e858f15e5060e21c838b044207d435f819d0a0213f42b0855d16ce0f8499986450d462e8431984ed173e2c4c45889fd06c22bec07b8825132e1ccc03a81831241131e27e8439166a14044fe8b4b17411276189835f098e2f3495d44398716088436481f509ce14640d289fb099510d61af84388717088427f838b093a13ec37e86c505da10d4253898706262cea27dc4fd09fe08845b684ff09fa14042538b94893b088427f850109fa12745ca84a716d9127624e82210dfa1b1224ec2210dfe) (ReplayFast.packedGroup 6 0xe8a4a1c03100f51dde37687770711249e37c8ca0924313e4096491f9c96466c7db491b83d2079c341834a9233031c05e8266921b129c83047ff8dee1ffa461c453088a230a256c6f9095923fe31f82fb0cc123560e692d2873b110c1ce44ad895a488a3f5c1cf197d1f8637887e08b4b15342d287ea9167042c41548b186120c5454848ad839e4a92455c3112219229e2c3911891330bc4944487386be191233fc1af02910b9614082e505c61b4c33f486f844a3bfa435c1cd0cc508462b582108f471b4c356439d89a61e8a1ccd0330a250ace1cc839d112d091e159824690cf0b5c10f482789424592412c2311c59055e26981569047045c24b451b8dfa146a408c1d70319203e7638f59054e407a404c4df1955201e70b82c49007075c8f247f3862a0c444c047e9800a04023eec28106451f1e2bc864d08391f062698a328f7b024c1fd463b89c6201c1af863b0efd10462089323083239623ddc4a502120c048fc413986c204e23a2c55b0e891ece3268b628f5b3b0c1528e8c8c231b2430847a591ea2abc57347978a6249823c6c3f5112d1dd629680f1209d1da6046808f0b610fbe06083ee8e8b00bc92447359a8a257a398c385017e024c0e0472588ca11fa38ec41b1c4d1b1e2a18e810a8639cc2a184131cb91b0e25c84f88d5f13e425c847e8783111c5a2439b87360f048ed85468c3b111c52b441188224c821f7c3ef0ff116de2e692b68b6702f461545af83a645722d0c1151bf9152650d88ed00be2552296c64d227512fe1dd880488f31a041a5401d8842106c00e8f2a885b450447643b38b5612fc1fc43a9812a16bc125439580220fd21bbc4bf21d9058e1928372813312142b383930caa17d41ca800307721e6438287970fce1fa43ee85b30c39007620d8e8b08360074005809902c60ddc1d5855f1e890dde7a283d11e59058e0b1857f0836026479683d3076637320b1c423083600740058163004a0eac2b08f491e8225a432a85f5248108862388f3e82c7058c79f409988360884238837701323cfc0718f41072b17d42b38553090a195422e87ad0f561c1c401929081333cfc7a080991e8a2ee46e64377844211dc20d8f488443106c2118f42803b106c211801d02c711c47a140998262038c1cb8025007212140b1852707721e743958717000e03f404c806082c704c407180250072121422e84790f65007600e841b08463d0c79f847701c60dda00ec01d0a62167c20d84231e8611dc2388dcd1e823cfc7a48bb924ae0f4c1cb80e30aa617d47a28f2d090a159c296401d8836103c211842d0836108c7a180e30836103c23b801d02c637347998f411e922ee41e983f907ee3d1479684af0852159c24283950441058e23b80e308360dda00ec47701c6058c20d83ab003a0dde7a0896902620a820b1c41b0ac23d2420d840f084610b41cc83a90a6a058c00d803501c60e5c01282b50fb231ac933874082c70e942af85610a9214bc012840f084616840b18f371e6a3cec79e85f50caa0ad492041638026037c1fc83f7095e058c214811b079a0ddc7a78f551eb63cc42b3848525010e561ca87ac86ef0ad43ec87410e8e1d0c3d587e70e0e08847a68f4b1e5e19542b383768b4311c423483f91e71127615a82a08767106c7a08f4502620eca23cc72b0e2e03f404f8060885b3d0c7998bc31e7d0ece2a58025113608c43a487750e521c5404f8065000603f21cac79707650dde947862485670a9415882b51d11091e12382a3055e3ca2123cea9053e3a42104c1b7035201cc0a341bd848e030499341b985f2464a0d5cc21070a10b46518085004e35ac1ca81ab0e921c6c05080cb070208241598ced06ee155c3a287f304da177436385b6835735ac10480ad037206f40d581b307062b74111831d19ad10b66b58381070a48d42078d30872b0acc6768209070230ca1bbc381070a168c2d08ca3246a34c2159c6c3011206ac0d9834d05660ddc23b818c86ef0ddc104927686ef0abc62942b398a635c415983770dae0d3436886af0d0e314c6b886c3011230840bb842d08e235521bbcc53069a08241c081ab0366274c610420998a6082465c925d1aaa0e546b1847919da05ec071829b015a06e40de81ab036600ac08187270e521d1c4048c271ae20ddc66b8223245111e61048cb924ba0e5415d847c872b082465c81b9037a06ac0d98383072a33b415b871c872b30846b583951ae2082465c925d1aaa317c62943958d8611dc044420987020e141048ca3246a35ac698840f184108261048ced015a0e041c18385064e29d423c8a94841335ac6108c5300560a6c0568381070a443c2ab8741093a328c91a8249048e34c42cf8083072a1c9410482bd1ae1127614d8c21221e1d043b1855718a6038401580ad010a42fc2d18725057a35c4104849d015d1c960dc81bd035606cc1c1871d99ae052440646c38d8635aa38cc9db053e1d443a0910e8d8f1a1c1b746c587020dca104c7630bee038439f8703041202ba361c4131a7919c629c85330b3110c6284918a832f460c14c415787ca19c40ab8bdf096e1f1c0cb87a508611afe2408bc308fd1aee12f821c887f4b6421f40d783b20632068c0d1032e035a35bc6ef0f021e0c40987fb0bce1992349c44f185102ce059899f088a2642059c443016519fe0d783468c8b1bb40aa84dd2341))) (q (q (ReplayFast.packedGroup 6 0x2d0e1719269035e1b4c1a54b3b80ea495a59cd30f25412cce2968320964738941138e4284f307a40f2831d04f22c8a45ac53311692cc60e8838e931f0c444c745d78dc2175a594c6771fb12246379889096472f6c12949db82c2276a2e8c11326550f1e0ea83c6840b141410243ef8ba20fba09bc13718952c8609b8d04962704dc6a14b11826e3342579c137182d2abe09b8d4c94f704dc69c4a75826e3542539c1371a7d030e159825102ae030a45ac53925550bd617a8d668763073c1d84893874237ea448c3131b9d222e2d4905a90f70c4c6d348658626383a42fc4df170521360e1904c908b0be466a48418de6480a386c1d909ff4b340a342798da60baa13bcecf044a3712087c10f20f6220a087c253069a043c13b912510e909de0ab81e903ca14b443681fb0a8a14d42a0853d0efa1d6c66c887d0b9a12fc43d410f84ee094c1a6815710fe21b40fd810f0c8621d489282f721821e0213bc8750a1a09dc0f68253069a439426f888c84ef094c1a681570c8a13d40a78875110621f40ea91250df2171c05a87850d2e1f5c0fd886d03da110c28a41ed83d20794296887f1106151429a85410a7a127c44541eb83da07ac13c82771b250cb67a3801d1c65094e196825309ee0642274c0bd0ff10cb6425832d04a613a48898a5689d320d4274887510820cb40aa84ff038a094c38681e903ca2134436852d10fe042c422484d8212211628d883c89d30cb412984e911011c360ab80a906fe1c343be91870de62222274c6fd09d12106420835110e921060f481e704a643c455788908ffb13447f04697a24a427c12b432d865a07a40f3825321e22abc43a432d9106212c0e481e903ce094c87888710d2e079432288411da20cb4425825302ae079443a91250f0a1df43bd875b19b221f452b85b307c61ff444084e109d63b9a3fec4d70ff921060ab884103d20794296887f10ea214c11182271112127c96b4841916a21b2399c2a50bee490234bc1e903ce094c878815704a2079443a888310a6099c1348aaf0df23b34399886503f61df46e0886d0eb614b412a8845109e21f2322c15704a2099a287c15f09da1ae2129c2530a1e055c128884b04ce055c128915f04d1094e322815704a2151429a854103ca14f443a888d10a621c444186ed06a644943be875b14ae099c1298cd910fa213c7718697077621ea34bc01503ca14f41e6884525d636c41e886971081211615980150a7a0f342a285350a8207941ea807515e5094e3ad815703d200540f2853d03ce07ec436852d04a6219412a82271b8221f47878bb7109d094e0f481e502ae07ec436852d10fe220c27e85450a6a150429e8253245e18f4445439988a20e62420c1e51dd51cce0f481e5071a0e2489281cd05da217c42088448a1f19140b6884d111a29cc287469788263b82287c1e910ea21c444186ed10a219b40a984e30f0a1df43bf87330ee61fdc2878697112529ce446864502da21340ab825103d221d443886ed10a219b43c2877d0efe1ccc3b987f71126295c133911509a243d434bc697054e184c161886894af055c12882688c8b22340f481e706860574322884a8eef147c27c46458c8a0d7c43a464582ae1ddc32288b583f6214a3bbc8b510d919160f281e91da2079c766834302ba0d14334891b064a21d4429888110960bdc26e81c70c8a1ddc1f38027054a156485e89d4916b07a40f281e7068a0d0c36990fc911f042c37583150c7a41148fc868f221521960f281e7044a3b32420c2f7127a223a41cc54503d214d42a081e50a7a14b441c8319108120e60f481e50a5a151429a85410a7a24f442048378c624c6a0abc85314e6220c41c883703ca079c43281570b9e098c05181d310ea1be445a87570a264b7c3ea8059223522d645a84e1109522d626881e503ce173c13186f9014629c40d885450a6a150429e86b9107d22961a6818c912b2254714483990ca055c1328834906f21940ab826514e6229441c826514ae110c41b48a590ca295c2288a73088e2292454d12906d9221637d85ee82af29cc432888502ae220c1a6854114ae00641fb8271017609ec2dc888710ea448c0ea912d0816108c732488594e6219452b88851152110c45a488594e6219452b8e5482af0acc4328a750a82295c00c83f714e6151429a81e50a7a003c13880bb04f61b642dc8a7b234a225c1d583d310fa221c43a888310e201d477986f7110a055c8f6888094f715044328a5700320fdc13880bb04f61b54366853d212e1ab45888b1314f6221a589c1e526092c465dc889695f702ac6504af99dbe089c7cb4af3910a4c62557c84b06a221c254dc1d125a52a560f481e503ce06bc0d8924a94eb07a40f38343068a06c436a827a94e721940f281e714e629d2412c8251b0d2a1671282251b1129d653a8a57226613c44438a7b150a39d441a809f10952a162228453106d29ee2da888c94eb02ec96c827a94e7173c13181a90a3d29c61878ca494af031c2ec827a9467113c2709122923705a448d49fb83c244d22e9c5d304c527e63798ca0931f161c4c749f78392138c51d49db85160d2a4e9c6f1191d267e1598e3a91cb2394470849f11c5263e0ea84490b7e1ffa388d1190e22316a459c4a11165262612c8268930f2de44f784dd16d924961b4818c8b1b15a42a882270b1900b601680e3124a) (ReplayFast.packedGroup 6 0x3f401c800708ba116c4cb898d00c212ac1f485fb08961bc425b43ff8db60a6c15a855917a20ffc3a98c3887ff00843ce874b044a07ca1d1c02d16e10c6e18d8c54805b30144638023005a2ee423f402d86361b6c14d85050a12142c0168323149a01d4472824f11be1872127c023049d0c6e01182b51ae5093e15a8d52805b008c5b086db053600b466683fe805b089c616402387ba0c6c127803d185a30140a682270aa20e8c0118bc9184a04c46d590a91719008e113855108422df45fc8d6f1b4204c4011809f00590e8e5f18c131a1e34640988add20ca2e3218dc24f007a30b41138b3701ea11cc24483dd1826342468783a30a5e305468c8cfb15ba0c6c5c243a3891205341ee8cb107462cdc07a86a905361ed2244c24f007a30b41138744849f301401583a3166e03d43548473029a0a6c285855d114611dc31a8cb719762e2424485f10ab614846458b6d049d14861d18b970db50e8e5ce88cb074600f4616822707ba1d1467343dd966e0f721d1cb990a42232c59b80f5074611dc2858b9b1916231c01582af19d633a46738b850ab61c22290c6db17360e8c2908b910a750e8e4658b3701ea11dc2858b9b19161b6c463814d18aa311c6288c3b188a00bc2ad83a30f161c145c28b9118712e761578c04973706ec2828509035a2e640a3856c973333bc1578c54972b2cdc07a84771a1d232e4658cf7055e3182465c2b111952e460248202971b008401b822500c9232e15a8c3e918f2cdc07a845708e62d9a36dc6db1722338c15a8c3c8db72e440a68ca905362cdc07a81bb0db6141c2858605118e00f40fc82e9052a005c5c686a90f6a14c42b083fb199633842038cce918f2e440a68ca905362cdc07a855d172a1ed2462c8c7118a127c4654b97837606b40a3865a972b1aa45c64b9185563012389c71320cd2e365c68c3d055230fa5c6c2ab055e33125c5c571079d2e2665882a31889188e63b90390c452dc60dd81ad028d27ce4f98b70970f2fc45ea8beb170b121483a4b678a0e14245b1870b16ce3142311c559054a188a5c1cd0117da32725bec5090a0e33043858d5e96f300ac977489f839a227a34bc0b50b8e1a5a5b6ccb7090a32ca5b4c01100f512c60e7830d09612d9e15a8d6096c72d8463082a518752d8615a82a319852d7e0dd8505035a142c0988147016509fe01b803904fd2d0e6848bcb19612cde59b8c310832353a59bc4170846306252bc2e905d60c6414b493389be1d5a498c0ad044e33ca2cec59d12620d4c4994105888a04124b6c00b0022024403b8143263924fe2868b368f671ecc492c62f178122c645888b7916e265424f898c916f12846ce48b196fe22dc4c845c585320a5415b85c4914715743da416982d21a0c2e283470752064c65748a19ef60baa44fc10b1bb922662519198911b075c33f86b8911316d4400488389ba1d82440c1a9208521fe230849684230424085821090a7003c429487d8976051a027c053009d21ee37a913090f320f40c5487582ba2492438c7db0f0e0e42436c2d70c9d21a6062801a9097075c0d78188903313b40af88108f8b11848f084eb24a11d860aa84b50f8a3a3a25bc155039212da39dc73b076d0e7e0da839e8e9f1d8440c45e189ce14740d391e084231d3c10845758aea4a7a235c46b0c0a03ca159c2b30bc120fe1598b5e8cf70acc33d411f8566047a310c2b30c41068615981a083fb0acc0fe483d8566465241cc2b31ff520d615992c48f1f0acc3c7465185661942419c2b3244d209e15992128e670acc90a47118566485a339c2b32411182e159896c8a8f0acc49f45458566408a2a0c2b30ce514f6159903089770acc817401b8566006a22fc2b30a8d0c2608586f9104d07b630584bb08dd07ae0158c7c821f00ac399400f82ae0944133800f021e0bdc43a410f83d607b4184800f04a60d340ab825104d221d4087845f10960dec0e383870f021df43b5875b241a336443f887d097e21e2184c253069a0d941b3891b109622344408875038e0bc642884dd10e60f9c3c2877b03ff103c89c41ed801e07ac129834d02ae094443482f104d2099c43a810f1096071c1c387810efa1dac3ad889919b221fc43e884f077621e2007c1eb03d200540f2800f10da14f443481ed168624f441e830914ae07fc41a80770a8914f60f281e910da14b443f853d0a8222222a2c05f1b5d1506251863d0216094c1a6887510f608c443241eb94ae07ac0ab81fb04a60d340f481e50a7a19144368b6310ea20e41718889020e4b3402c88648a7b151429a85410a7a21b45b0883e88bf094c087837284f3089c80842379146228424f889e83d7055c0fd81e9002a0794007886d10d214b443f81ed127a2d0c41e88891162128c0f581ff00ee4b9a0ffc10f04f107ae0ab81fb10da2d0c43881e503d2222449e883d0a5a21fc41981ff03ce221c22f85870dde3c347908e430e2208dc04281ea84f30db412941ed84a60d340ab825105da0c8c134826710ea0454444810f0de609e41b6884b0712246c0e3878511021f5c889888303da135c51d4b6383ca07a40ab81fb10da14b443f8b61107a042c129834d04a20bb4134826710ea222441c81cd10ca18f41158d9e96c307a40f28319127920e68d988389687055c12881e903ca14f40f38b4296970dec442472f839a1cba5a2c4f908f5)) (q (ReplayFast.packedGroup 6 0x2f2e9278d78979307b423f4bc78ade193a10ac215003524e62ce8938978b1bec3564bc385560ab475d4bbf836e06a40a44bbd8122334a5cbc375172e0dca5ddc465092d119e23384f8976f0c6c84b4bb592de483a51fca3f0cda29a25d7c6ef0cc92e8637886e7175d2d0e1a5867d16852e7e1988193096e16c25cec397079211fa5cdc28106e52e662b8930a8c930e0407a80fd81fa1922310c5b10c412e563698b94972f0adc1a54b958b62191a341c6831b852e460b0809901d20d2a5c6c2d901e92e2600383ce8927124c21b8098970f0a2c3884b85800e0f325c1c05104312df60ec818a966f1a8459b4b718c8e03d25b6c37306f60db25b3c2e905d60adc1914b6385aa1c040f0809896c3138c6cb4b5f8632455a5a8c2d701e92d260f1832105aa0262324c67d08bd10c6218864908bd23060e788c096871a0422f4af58a6e2bd259bc6a701e9231671f86551c850f2e22e83ca8c8f192c323845e8117022c46244cd8cf606842664b25849a14fc14c4b1d8b5603d2586c24108bd2c2e2188b1895eb14fc32749ed8c9e03d2249c0530925032604680c88caf27b432b8fd30cb23f1a32bc6570cba3f2a500c1d7031127f67258fb7081a3eaa4f6cf6b1ece19547b1499ba07e225a103c083040d265e12986fb131b20e435648678af6219a4c2d303049906360d881a9031925ce978832292db0aac92241238246026249fc1d7206d24d67b582b51d251eb63d68fbc92530a1419048e58286232e0a08098918f00dc2b4926a8cd720f404c428982aa19ac14448ab8aa2155c7404871836206dc079481d8a821aaa3c5c67b0f15200e25d905c848b091400d42ef85de2a0c54382fb1521132e0d084ca8fe3475439147bf96920be459247af8b320c8c190856f25fd1b5e36b84cc8d371564015869a8f5b0ad4750449da0163acc8008e6f093a40223d5c1c105291e662f592788f1716ac1fd4775857a0c723b3c63106391276071849c8ea72a4c4de8a87151a22ac509473d81b20262398c7ad056a0a8c7aa472b8e560aac14e8e8a8e573a5c1518f1c8e472b2c561849f158d135627184d513d91c5e075801a8e130594371c16100351b7e1c086d70d560dca249c49323691b6e04983f88a33146428b81a724491b3e08c80f28c030e0c08a80988bf721c469245f183ba02ec04c4145863205122bac0c304c514ee12c83a880a3014402680988a5310547d2452188ea4bea119c039046604bc00f80648a17036c04c44878ab6121a1c5c44507150a9e1538c768a1328146d64507818e421a282cac90b6a2b32280c2b5163512de1fb83f50b56132a255c64d0242372c3ba801b0e2212260b28098890b1b642bc84e90795013e2ab81f0800f001c027445d800e15d222dc00712d90a4e00382928857001c39843ff800e200a1f4c0070c01065e00381968333001c0cc43dd800e24a21e4c00725d10e5e00392c2872b001c4c2431b800e2ef217ec007218d05be003816e8383001c8c141bf800e4792075c00701d506ee0038528836b001c8c241ad800e42420c1c007103904d600390da8203001c4b940fd800e41fa07ac0070dc5026600381c0810f001c9748c9e80c31ad48db4007872a001a01fc1fb1ee900962528b50800f001c18d83c9004a2ee46168061007e354c68e8d4f010e34ec2a68098810f060c003403f80c2001c18d8bb90d9e009436f85ef185a1414285803f0bbe360c32a893f260100fe030800706362ee436780250dbe17bc61683c90a0a1424285899921c219546978d83080234dc5fe81bf090a358201ec1770a01001e0038d0e805b127c57a81fb1639001e17e8125004a001c23f8c4508ae2d0c0708d190542304a012c3dd182600945ca8b3701ea11cc1ee8d090636001c285803d191633ec242802d007e0af43b3403f988a141428481ad036a06246738177126a280425289fc805b2e5459b80f508e60f74684850b063600f46458cfb090a14242828025188a332c099899b005a325201ecb9507ba31140038c2d007a04d401f8ccb0cba2de201fcc2d026a00f40128b3701ea11cc1ee8d09188a038c5ca80070a0a14242a88b7910161cf415e8ce6804b2cdc07a847307ba342462280e3004a021c1cb8007037606b4092814902021c8c39387ab0e8e1c0c01f8c2d007a089c83b403f806a2e5459b80f508e60f74684831b0a16322c67d803f008203f2043c087010a2e0a1daca8719562a321d1c1cf0c7a366a18dc31b00c335040308c24872b001c58d431b96e20bf628285090ad909fe1ed85710b29093e5858b0d0407127c5484183966e11c407a414d804208946fa4061883635ba016c509062225ea011d0ef05d5001e00388c7004600b4030818308fd01860118c47056a34ba016c02d0406008418d8c2d180a04d42a8823104fe04c403287170fe205349318b5e800f008c5b3802d0636001c030824e8407008c101424f804630b417e820397fe0ad45e840fd9962080c63a4061800e0c6c5c288c7005a121401186db16c60534030842b076a00d401c80fc80c31b6c283850b00c20ad461c8c49072a080a030c0230a0e142c03083951a6d05361278c4c81fb080c5c3406180461b6c0a68cc317fe326417e82031859001e3cc87bf0f5e1e7438b872b063612141c983a3005a008c59b85050a12142c5b183ff18c22ffc0718131003e) (ReplayFast.packedGroup 6 0x18fc3c0872d0f6e204c3cd893b03ba426c86b8a1f020e127c246479b8df2129485c884510861eea3b0d1b30536099406d923100621d841d5852f0c6620340a481170e461074831884f0f36458491e8a26901b46cc406875d20c51d860188265246246cc42985dd00ea0f4c40d888b0ada1d8458f83a50a8d222e7c68e3f1db615446be8569044e45ea3b0d1b310a615b41d2811f110a46cc607849b092a06bc22b847508e22df43b090211012231432a841b1f09202672384231f291d8655e8af1139e2b944d187608fe32d2c8d980290fe20f840a5880d159a2ac45658ac7259620223f8c0290ef3206c5ae475da5962b2a397d05303ed19be427916089330fac2d944938eba3362044c66f0111102e056813484932a341018a8a8113423c2a340298e5e00a424c8089063a0db433c838123661bec176840b05fa0c6c3268b890b321c8c2ae82490d55102e39780290932022418e811506da077437d82650bde222c0a380d926222f2a044c08900521cbc3bc837b057a0c64465930303ba46cc37d849321d641a433b840b0e46045c90e8b9918f1124e36f86a109251b7e36e92370356322c3f84493a60619c40ee885301ea0c6c5e38599022e48742af80d90ca20fcc44b4089805212643978779057a232c98186fb0b66022436f90690cee07741fc90b101260504423408980521cbc3bc884f040216cc05e837b11964c0c0ee91b30df61a8434c80890356124a044c723206e022460084150842352a465c1dd00ea13fa3bccb4b00511cbe24c91b3126e00a437d82ed10a6099419183210cb60dec15b8383124a17bc5c3857f0e5e1b4c41c86750d4219dc3bc884f081745841f99009200a102c7fb47798c5e15c475683cc8e5f1aac07a84d10c6e0e8c6cf8dad15d1126601483ff86d60ffc191441195621fbc56343ff83b2214c386873309ee062a014c41103ba00a442983730702020c27f424989a24c4a041c1dd01b201bc5f888ca805346cc20882490e1a045c0b681dd10a6032c06c806900de1cbc1ff88790dba0a6c24c847108ca022460088270052020c050871b0e921de2124c4110492214c39181ab0e1a1cbe0ee80d90e66232a01fca7d14462a74568803f15c1104620882490e5d1d565668ab1138621cc562472f86420b1c19182b70536196c13291b3124a47dc39782650b66213c1d4862f187d1cbe8b0900b1c023acc7a0855918ee00843aa4629981e2f8a208c24910a610445dc8031181e2f8c190441184920bb413291b306460c8432d82b7124a47dc208872f109e18a2397cd2d009619041e685b30a6e1afa124c72f17aa09224facbe71811092619182b7064209941248925924a14b2124c323056e1cbc4298265170e2dcc2f585ed0b22163c12483730c921b4c333c10d08060ea41a5424986420e0c191872f0cce214c13281d906ca4b6c1248c1d06460adc1d389f496e709946078b7307bd2e1e8d9856c8e5f199c429826500b2036c06c807500d601c41908bb917760e0c5e0884f236641542b682ed08060ea460a8b9701322df40838b8709a21db43978abc970f0bb408381af170e2e5c2688b7c8ccf199c1918bdb863a2e2603a8be696cf2f1c33d82fc93eb4b341908b670da604345f48b9703b22f6c06e4667987a163c33383db13ea077490e8b8893eb099433383db0c5e46cc15e82b713ea0c8261fc321021a4b3496d8b670da62e5a61ec66707c12dce3178321259a2d9a333c2bd00ea0c845b983d523662f0433343a38ada2ae455a8abd0746254a5c3c72f15722acc4a9844322c91cbe6d6872e96e701d415e82b7064209948d983d90c5e27d629686678ada153c27d86670a023fa2397c72f12b9231e2a688c6930f043484e80dd170e2e0a26ac98709aa27d426b8b7298770874008878a935b295452784e3135930e60f080dc986b3b541138f669867191c3ee46d7834213220d9c1b30dad30c66f182311f9930be0d780970a79306626f8c18867f0cfc076829882cf059c0b28684985b0e0c29e801b013203b417546db83421b6a614c25300d201bc0fe4c2782121cba5ebc29517ad2e26086909d215e2e2260ac093182a006a612c48108fe061425e84f8824706b40914c2383f63362610c37506e62d7e1408b5e983f0f7c8ff4c1d843a043402843cf80220f3a60cc4e513652eee0188d5c8237046c5dd4c179dae089c7b947df8fbe3e0c20a8e40982b20f40b083728d2f07ec34b4c1397e21802370c2830d9d1b4636886e10bdd014e0298117079d30465258a6f06262522607c6cb252d3036075847e98134b348408320980b14dc1e74c0386e60dd4140834a8fbb0ba43ee82ea97f32fe47dc4bff8802104c7ce4bfd88263d7a5fcc4131f452fde29e84bb0641231e11588c697eb0aec3da4be39b462f8a5f8c0690e662fbe384837287ff0dbc1ba832302820ffa40dc81b00ea20325f6c3a9112d0fee04981a107f52fae2008dea97d30c845ca8b6697cf0454840468386ea0dcc15b868297c734b429e8b6697c30adc7644bdf89760522294c5291ca52f6e05b871107ea11a43674493892603d25eac1dd09fd25661c1864d0f6616b407a43e592b23df201fc3e5007d2f46048801a971b29a48428a4a87d302444134341870604843268099068203d202ac52d00aa2f02124c38304920fa42d68b8c979b086c10c852f192d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc014930c80c746cc3ae405381de214c13280630bd617b42c8858f00a614840fc90d32082450c05682d70022004c05c82fd0c9219ec20081dd0c0241cc0b5440190a6099442785910b1e07e405690d305ae0bf461d8029236610447da8fc908023eb22d9c6f30711148601480ef00a646cc98689f508211266369862088230c845e0856c80a7018c10082650c5e163c2c880ef00521044986852103ba442401485eb0bda16442c782010a4207744298b9d243a1c340a3845f178e0444029849903061ddc0964521a36609943178321064615b48df87b30c9a14b40c182b90902043463d84f880c703bc014826500c509f63a98a9081df09f4077884f0b964c0c5dc80d901b600a442991b30a42050436f865101321ef444b40ef84fa172c2b885990aba099464585b3009620b45dc914b01b600a442991b30a4201bc077831d09570e0c25540ef858611fc025882d24ba2ce407787788a431d7429045cb977200a403a83d506422f045c385219f6a393420a8fa08a072b2c5588a7915821bcc66c909f07110bfe209841b1c9109f6281884f005209948d9827d05fe2f0439191611f6909f6281802900ea0f641908323058e2f0414d8b871f8e4c647268d7d059e1d04792876304fa14847df45038096099431780db0052214c8d9850306460c7403a806f07064c6425587228a07140c8d982650c5e036406d802910a624c498c875d0e460c6481b82ff0b66024c41380ef181e4342281c3d305360994317802916362cfa208c0ad044a2f721dac161104d0bfe5588a7915322b1c34b8ac083ff427c66c4135950e2a4c88689bc80c70f7c31792ea805300a40ff81351432284c0318a270de60c1c1c487810efa204c3ad80f905ea0bfc2bf8c8f0cca285431b914c85ff00a409a8063144e0bd450c81ff14260c1c37983890efa1d6c07c82ff142a303c8a642ff94320c1c37983890f02204c31f8d591452146c51192e3095a110c2708a1d029e269217ac1dd2366288c24f8a1f143601d484d406383fe04d45098a1900521774065893b039a0c141c387810efa1d6c07c8a270de60a3417a8063171103e61328bcb1421018e3798305039a0e1c3c088130f6e227c8f98c5b2232226407c861b00c50a3625291b3144504d609a8029051a052a09ac02903fe04d414682ff0bd609941da84110ae630740ec837506da05bc33c864d05ba2e1c3334411908a1dbc5c392e6876b2114146813500520994542428d826a07fc014826501b603645dc914b051a01d433883b50c023b2449e43b585de2d72146c1351772268a09ac029026a0a340ee826520522032146c13500520a3406c81dd10a6099408a8b1f0a062212146c13500ea07fc014826505de48c45918e11051a1bec20a8c171676158483085ef194e4582146c26524620bbc4a3806f00d201d406c81dd10a61d8481b91b30e46227209acb73108a07fc014885304ca251c6dc862f109e2f3420886fb0bde415460785cb25ee04d49348c1d0022307c0ec91cf16ba2db414685470ac21aac26883b507ca48aa208c265005207fc5b98bcd1b72251c1ba836f20aa04d41328db9181e07644228853259a0b9c4c38b5d074e10425e6cdb90432086c4068011002614dc29c81a503b2092c14a88a991520dd25b9c845005209945b986fb0bde4c445e64b73805207fc06c80db108a09941ba836f037e2f640908b7297b321149188bcd9646384420d8af88fe3089c76f42ff815a088c3f84211a05228520ffc02903fe0bfc108857f0bd612340a5893a891b289c50c86f306260e243c0877d10261d6c2468a1a979707e43178cd9109e2872246ca2714320c4c3799119143e099450891b3097e288c50e84a519b2274c0fc848c8423084450d4b89943e12363b78a14842309948a58059144e286437991b300ea0f54511893b062612946fc8edb04223dda17fc1ff0052123417f8bb90abe08044b7884f25c246cc8b04ac58c021de604988268c534bf455e82f715410bfe24681ff005209944d1877911960bfc86986288ef3268c0ee802918161de2246c1ff091a2ee4014814b03fe12340148265108a2b1413a8b73970e418a562c84517722a168698755a5c236ec20d8a84891b1d5424680291346232e0ee90288eab09940ff90d3091a00a40a587548fe302b41128bd88eab2114314d2e11b76104c8568dd2891b00a403a88ca83ff1fc40ff8a1a88231d741f3cf8d0462375a0ffc7f1091a2d2c1c1802904ca07fc1f38b891b7221143179055109e04d48b0875d08210f9e42980db01b200c458f862883ff1fc42468b4b16e62e244228b8315622b2c37983890f0a1dec5588955039a44542688acd22be270c2738ac50eaa07fc1f34b89969604540a28c0f18412e0e422875d159a2b1c26f931296e712345a5885301b603644d18b1f80de304a4d1c029119721145ae47f1891a00a413288cb144e46cc51187f1093e09d450f48cb919600a44d18db8826b09940f086ff026a30724d1c2650c5e0f7a465c2650052123403a91b304ea2e1c3f8884520c5222e2528a22908b211455e830f12c12116188831512a5206e53f8cd915a920366dc8947021a2e0a3f8ca2325c6137c2708a2906d626923cdc6fb20c11d8641e8bee891b1fc48d9802904ca1d842468bcd1b72286a246c0cb07be0eb43178db9144628645138a15224a) (ReplayFast.packedGroup 6 0x17ac01484bf04222e1c8418dad0f021cb440985b3020e095c281405d80ba2ac48d9805d00520d34422806304ea01745c14275958e05c61d88dac8273458425640b992ba124c6d6405da36602e4014834d04ca211413a8abd12a629dc55c84a5039e160c4e08139157e0ec451d81710f9e4cdc02e875b19b22aca0b8cab512a62ae40e78abd094a099453b8a3b07461f4c55987b7109e0eb462d4139894a099453b8029027227dc1ac8171150e1f4c5528ab50ed644fc02e9201152d160e13a89531572073c55e86f1094a099453b80b900520d341bf8abf029e2acc2c1805d19b21d7c3eb83b10a21160e13a80b906fe2afc0a78ab304ca29dc014834d07460ec626885c68747254c55a810b1572073c55e84a5108a28ec1d187d30f9e1cb43ad813d045633621bfc95315722af41328a77108a2c4402d93371566017466c875f0fae22b202ec1f903f61dbc54b405b92a62ae40e78abd0de2099453b837f094a21dc42280290bba032c55a888f0c7a016c02e84df115a0ec41d187d30f9e1f5c30b86150d12231c2c187b70eb61f8c66c8c5b0b861cea13ac845017200a41a6848d016a36b42e884d104ea171e37d88850daa1ac213ac84521061df43ad878110261cb46d686f90052099408382570a064cdc13a819b8336171c5408ad718462a8a2e3c35f0d1e23fc4df42578df222cc0bd89cf13a21a3c8f940b5908a09945748a7d12ba084437981cd266e0e3c568877d0b8e02d43ad825703f207ec3b78a9c8ba321142d945cb8886255a2d9cdad00520d342e5449389be258a246c84504ca15b413a933700a62ba453e895d153a2b440fd84932401014e841877d0eb6066c25280531295066e53f8aa103f6206a0a9ca8d06b6272a05cc0b9156202e40cd80b912a62af4190832305da054c4e085b3156a1934090838704ca29dc4a98abd005221341ac87cf154a1d6c3ee81f90c5e336424645b3870e05c608581cf09fa099453b837f005221345b087d30fb605c43db870f18b602d41d6848d909e2aca0a9c0b912a60c8c2d98ab502a60e1e5a58abe82a72af40ec81cf094a00a41a6888f00b2123205cd1b3017104ee4b1835312a102e61c3806301720c8c01482650ba22d2c176813b02a508a68b68aea82a7186c190413b820e0e3402c80db0276054c1148dac8ba30c8c5a5838700c60bb42e880288c370cbc5e045d183b20d340a98dad0b9713440c8415382a62baa1c3d1b306462d2c05c85b306420c8c0148265020e172c2e8838707bd1746132802906420c8c08385cb10a6036c06c806b00e22f041908121070602640d0864d05da18bc3ee8509259d172e4928281259e129455645b3864204841c18029069a214c0ec848d0a43076406c806b00e219aa281c9c706be2b7a05cd1b3017112360868188871b1bcc3768af081732e1c19182ed01720844256848d071a19ba114c17b138508465c3826515d229f44ae8ad904221bcc0e6863d071e1e043be87b710261d6c62d8229075a33644278ad0891b0bb419180b907be0bb419180b9071b2e1c1c3c265065f18bc13942f58886137c56b42739b6a08c443740b9970e00a41a68059042236b4268819101722d2c083421195d2257456c86f3039a042c8ad40b9a1061e043968dad0df204ec05c91f8833746cc55c415386ba0d7c1a98a8d139647a4554410792c60d7c49740f9959a0d7c4e140ef86ba0d6c4e840b9821605ec4e3405392ae308c4a74029820e014c51380290afe17ac246893b05ea077450c80b92366288c0ea88fd042100a60838053144e054c49d82f5143202e401480cb2366288c892877d0eb603e4077415380a6286451386f3020e02e401480cb039a0c4c1c68dd11ece1df43ad80f910863b52083c0531436054c0ee82ed00a6286451385b30f02204c37981070bda17ac2bf80b910a609948d985910b1e288c0cd866513a618dc31e8a150c92287c18c8dca8337066c513415380a60bb450c8a270b661df43ad80f90ee61e0440986f3020e15fc014893b064244641468a1f0cca0484326852d0d7a1f741398a17065e05440a98c7e820f014c1768a19144e16cc3be875b01f2041c05c8029019646cc51180ef144e07740cdc49f243a287a083c05312760bb4513828d143207341c3877d0eb603e405c8029019603be6f08fc710863b9205cc05301de014c49d8a27017201640298a1906260a3437985b31132309c3be8a1f142a1d6c07c876e8173014c05c80ef80ea286a05cc05900a62864176893b039a0e1c3be875b01f21dcc0148a2706420c8c14686f310ca2264083819b143e193429687dd04e60ae450b832f0cd219b45e28a2880a7014c05c850301de232c31440ef80a602e428180ef005209946e882251daa17448a145038172014c0148265108a37440778f690a4208041128ed50a06434a290cbfd1ec103be07780b98a4201d495180530b96148403a92a30a4201bc03a8053005209947b08e37082a3d7c05c91470a5e0eaa290c053108a14842e5cbb916b914860148053108a38dc7b08265082a3d7c5dd80b92462140e5e08b871ec510067dd8e4b08423e7a077c02900a603bc117822d1bc903be7b382311ba102e661a822f04463ba2029c2ed04ca014c20080b900a603bc01481dd23664c3490e87228173014c1768265017210060fc862f109e140a05cc05300c6)) (q (ReplayFast.packedGroup 6 0x9f6146827c86071f7c7b842e585ca0c0c583835516590c0e3d0835b16010b964f187a113b90a36735835f06a2290213ec9b91d8a26aa13ad21b0a8d09964c58ea305463c9212ac62d0a8d08d629f85ad178e03d2114c9af06be2982096c47b01d604b2108cbc9090107fe26f84e113d107ee8c7896124de2af20cdc95d15d20c4c55c4169886203d209ac0ef0269054e3889036816b2a4c05a8a86829f0d5c8c840b786ce02da077c0ef245a2afa09ac135151905164e18acd158e443455840518b42077402885f1043904ee77182251bbd04e61148ab8820f0c2c05c8abc80c7024c1fa405d8b22117a02dc68d1c0d014e26f8abe807f04ec25285ca805300a41a6803f1432014c031805b145201741a68853028a2804509815d250d018e01f8a1900520d3449d80631452017401f8063145228641328a11005213d40a78a23143a041c509834f060a285c8418b0906061df2083c03f1432018c51484f51446041c1c88a26820f00fc0318a2909ea288c50c81cd00520d343c287d7144e0a340cd4063807e2864014834d06be0d4c4d28a1703b2440a029c03f00522864029805b14520d34031805c816f19e405b4063805205a4029405b83ba0d741af8353142626948f48a1680a700fc029805b222628a202dc03f143200a41af915f1349014e01f8a151276042450c82f9039a00a41a68a2321061e143be875b00a6016c02ec9a506a2285c33c835b016e284a02dc265007e2844014814f143a09545f9823506524a52029c03f1446285449d8a1905f200a4514835f134a16cc1468a26807f46cc0148053007e016c55c8abd0de2017403186fb150e0c2c1a68853020e15fc2f58139138207241aa8aa50cf205bc358863709a2366209cca010e66433a031ca87069a2afc1ab836113820574500405d807e016c55c805300520d3409c8abf02a615fc55e86f103ba018c4e081fb0fa6204c605805c83f707240cdc7fd1475051608a899f0289054e01f8387027300fc55c8abd0de2016c0298029069a09940318107138215fc0e4905106b21f4c552881300ba045418c82e52296435a083c03f00b60cbc558405d957a18a46478a9680b700fc55c805303ba2af424f8ab1243e2ad201fc02910a600fc2bf85ed00b6017405c810702a620e433c81fb0336053c09c41fb951a0d3c554415381720d3435884d11b5a13dc0a9410780ba016c01481ff01de09f202ec05b007e17b42bf805303ba00a41a6885304ca017498181070422053c4cf903b0c5204e453e8ae9153a07ec5684211869a2b1c0cd862906222ab4140925e833707546d684d10421041e01481ff01f1017602e8029069a00fc429810680bb016c01f857f00a60774014838d03fe08a41ce81d506220e3c3318dad0f021a3c605881310822a8a02dc03f00a600a41a6885300b644843918117173216642ae827500ba2f1433c8aa680b700fc02981dd00520d34429805b0e46045c5cc85991816051c2af855d01b211fc161846524b64974413817182ca40da02dc03f00520d34429805b020f20e405bc6311789016e029807500520d3403181dd04520e7424f921d0a0500fe014834d00b6041c1bf80b9007e05c40a9403f86fe02e40cd810700b6014c0ee8029069a09940a7803f02e20e0c08a8a8d069e2aa4584815d037e0e548b080b701b24a348d2437f9696016a0fdc1fb10821d3c66c432f80a6099403a832f07bd0c0e11a8fa8820f014c0ee819b0e464874029805b03361c8c5a581dd10a60994034806f020e2f0431784aa820f016c0cd8b4b017209943cd81068337016c02981dd04ca01d41ef862f1b722d2c88f405b8052016c0ff822901de09f407c838d00520e7418881d5071e1df43ad8781102636b4268805303ba214c132807520760f8486783df0a12066c1d2903d077a20fa05cc30306222a4202dc02900b603bc07c837f01710e764e7835f15e10dfe029826500ea0f7c3178db90632302217ac35121a9016e0298029069a214c02d8723022e09d64cf907280b7016c02941ff80a600a40b4c34d00c500fe0a78029069a099401f817106060bdc541403f869a2a341a78aa902d2458401f4107958e29e454c8ac1210607ec0ff40b9952602d61af89bc80c7018c425907280c70774614405d959a0d74544405b80ea1c32029d1b300ba17b4014834d10a6014c55c805b157e2ac44a981cf0afe20e44228abd0d622f1425286f11211016e0298ab100a62ae427e826514ee01742f685eb10a616442c7805b06fe4cdc1908ab30706193432482fd154a19ec1ce8ab680a701742f6857f00520d3402980b9108a041c49b8063042213446d680b5259e184c12bc679178908461a686b10d6619e430986631559041e05c814f00ba00a41a680530afe018c4aa81cd02722ba4331861320f102e64228053158e014c0318dad09be2b32029c05d0bda15fc014834d10a6211402988390d622f142688613016a12343188322816b36b44ae886b15d1014e083884500a602e405a838d039a0e3c3c287d7042234944998af0816b01742c785910bda17ac0148853016a2bac19083530c9a19245544211871a07341c787850fae04ec25282f5147504ee2218ad4817321140838211170e12b417a8dac80a7041c02e88450b1e16442f685eb0052214c132895d027602e4324856d0c9a014a083c05d108a) (ReplayFast.packedGroup 6 0x262429684110ac20dfc3ad847723550dfe129881f047e0dfa208c66504d10dfe323837e85ab09c406c82d504d2104496c826288230184168827104d20c8416a8217212e46ac23b83d885ab09c406c82d10cb6094c191806104d20b5413185d707b21584315860a85ab018413882d10cb6036406d806b00e20c84129826923c6104416a80990342018c201458b9e460a8c750427984f23be2158c2b125810b4603082d117820c8221ac829086a162a168c6fd07ae0b446a4800b0c291cd614086490da6191c12092a70ba51bf616886fd04cd0f061e08451088624121e0c3c1120d116e22d808a8b17162c7f5841b1cb51bf637e9055181e08142e7832105a2352400586450e6a00c403b853d018601243ee82630eb72bf42b684028e6b01841ec448d891a3b8a37ec27105a30b441914545a01a089c77a42d185a21514014806104d2478c014826904a2055c190807100d6036c06c903f0dfa026416a82630daa0dec5a38735172d1bf60d080628a8b0c8c0308545080644cc208454586420b4415b807100d6036c06c802900c209a42a28403178246b42b6454584a2055c2a283730ec208fc5fb809885b33bec113901285a30c8c06d80d905a201c4035825306421d6c16142d18646036406d82d900c20c84038806b04a6006c014826901b6036416890430d9a4bec13142d1864209a437e842b05a20b0a37ec4110805185e29b90dd0ba51516128815706e61d841a580990daa0b5413144c59d0a089c75b443f898a09c2159c5a705660ef435e432f805209a216cc0e90585084607485448233277c4f3406180960c84030826904e2036406d8071023244ac36586cd177609440ab8211185a1dcc131421180960c84030826904e2036406d8071023244cc8d5912b0d961b2436686fd04222eec1ea92f904a2055c191829b00b20b54167898916c60d140d090b705b243ec21f842b0036037c30b86c7065e2c6c72b8fe51e563e7c38c8f10865f177c58d8fa51d5e202c72f42d987760cbc1cd421184a2055c1088373172e026411f853c84232cdc3b0411984220464030826904e201c406d80d906460c841ea8bbb00960b64128815706f6098c3ad92a885b307f4134825102ae0c8c19082d90eda098c3ad875f0a7a1dce04a88968ebf09440ab8099241e068494d8521a5161ad216cc1210c9a4b1c29682b90901084608c806104d209440ab827101b60364191832117760b5404c852125f618c4038804b04a2055c0d080db01b213e40968071009606841dd8063112d0466030827100e20364134832306422eec02582b70ebe14b43b6826302320d9c57e8896823309c406c826906420c8c15b852d0cb609440ab80db0e021d8404c811905b208423b6ca39256d084610880f48ebf196c030826904a2055c138807101b603641908bbb0096098443382d501321d8459b84808eb70b440748bd101311d4e01484c480c3018437f802907aa13168a28266896725ec24f897e850b05542594061809600a46a4800b06460c841ea8bbb04ce0a1415c82bd0eb6131429685cf0c6224844578c0f05d606dc03044c58eb60a14014826704be2d242be826704b20c8c15e82b91a92002c3228321177618cc315875308be11ec816816b098a46fc35a90fa8b9706bc2e5475b86460a1415e81910ea70c845dd8473209e1a5e2b683a280c3098c57e8061180a09321cac187030a0262142c02904ce173c6a4800b06422eec1428395024218521cac029177611fc24082670b9e352400583d5072a185634b8896872b123c44292c6850b099c1918321050a069c0db82d5024247a4131929d07290a1624084ed04ce0c8c19086150ea60a141ca475387761e3230ac48109ee097c97d8c25030e0262218c1e9107902ce4cc80b30c2a11142188b8e8e9f1b645ca40ed8a5e4412074c0e901d91d367798a1a8e6b057c39a473b866606141b8473589da2df2387ca1b1596161c56446df8aa246040f946bd8b4e0fca34bc47f09021afc25c8bfa82b30e0c29e85f90132056427c468f952228bc2c38b0e8d13169c1fc46419ee63a6c2808f988b4f169c58e45d58c8210742ea84e88cfb119c23f4673958625542518aca8c7718ec1d4466f88e2125a336c4f3032103e607c8ab08cd30e0c5b846679f6e39c40bb8eb48ccb478c4cd46639cf205dc75e46179556185a31fc30f144918ee8f1903e8c430b145cd82c0861325545588ac706122b0a30dc11b0ad9185e55d8aed12be171c56d4615889222da306c281068e1b4c3ee45c78de6171a2f8c48108fe139c23745d18e6a2bb22e2c47f058603c42e2846e8b97069c0c4403d855e00f22e3c3131131170e08a8a5683fb094c0fe45b38de623fa2c1c53f11690ca633e83288a131bbc5d043af8c0a0eba281c3850be1102e15c88a2867f183419f41f983f2102a27ec6ef21cd13ee0e4863a89eb19346e544bd83ae4a62115c22b0e9906060c0867289571ad431744939116289a246c56916f1116e223845123ce2644218c4a316fd0ec615782b11d3d002e005907c874713ec7f48e7d082a40221cec8451b7d04d609a8f62811b023422d439588fe1204276846e871b2f0c915438780162da21bfcd2718590d763b686eb16b50d5e5da859886a713e425e847e86071f7c18184191c7103b60768098865f018c2d84329850e0d12146ca050f11))) (q (q (ReplayFast.packedGroup 6 0x405c8778efc8bc7161c2f141698da61b6436e81688f4b478c81586fc87b30c6403042b185621eb2183d0df20560f6207bc0f7060d1e8651589a706a228b2267c67b099d1e6e34c8c2a8efb0fc400d43079432289c1838a128dc7150435643ef836a1b8a1e7c3ef079d1de631890688b4b17d42d2444b9396233c22589c4880f3e7c7d584071f7509d6014864504e9023e04783f88d0b06dc617466f91d623dc18988ba861b06a40c540c381860262182c685060a19bc4be4305861a0c145aa468595222c1c189896a8cdf0c1c4d0466da47e2c2a313c6270c5a117a248c47f092219b2255cbc1095502e605c8a43145e0c1c529461d91be1874471462188363da22ced05303e5161659a8581094a04622c0c59d127226041a889768233277c08c42678c52371a01fc03f0b0209c201fc03f04ce0b52143ca250b6a28a2133c267007e166c01491d70a920e746ed92d11ba9099e01f816b0b0a00fc342885307a21bfc2f5858f0a3e46c484681a70ef2099c278828686b3103c7bc42878abe0dd41b9862105821924143866f0c9d099e3bc803f0dfe214c4c68685007e46c43bc82c500521bfc846851f034e052c1e8857f073a11c41ac8497129a2a445098a8711d2099c5454779807e1a1423b91b08d0b052c3b745d78b5a1a122c2c3e704e1160601f84bf82d60f9e05d8c38861741ec13842d582d607c637f9144823f045c5e0930b043d00fe0a5803e820f15c45c240b981722d041858b0281ef02e40838a868167090c131403f81ee02cc01f811f073a0f9c5138a251f1a16142c0829b03e21d0c3838f8118c63e3a08fc03f0eba15b498b85d104e205ac059839d1b72098425f838b092500fe01f80b307ce00a401f839d05a900fe014811f01661d742b6890d007e0e742499316807f00fc2eb477387161e923aad1e302d502ce0598597873a418a165c441018a450a08fc59711e502ce3ae876f07a2157c2b69317074e02cc429811f178217ac2c782cb073a1d5432092dd1bfa004424d83f509311dbe1ce8b5c8edb0c6c22f475f8abe43ba37ec5d90df91d3646e8451149d185600683aa87cf0f9c11786148dfb031c13146e3a2f2117a336c47f0902123c963464184b205aa301c2590c05117607a845d0c9d189600880131fb6001a30fc0b104b231ba30cc16b04e202ec131452381d20a62255cdfd093502ce2cd855f0b2a43bc970924307a209c440280b3259a43a2208c6250a46187a152c4ab21f503de20880f7005207ec1528dd70c323e04320845103f60f9c7c78f8125ce00a43368443888623ba336cf810b1e46a4209821d1ede0f448f1464192ba017c479461983f60a9407b802905ab288c16a88d88b2f23dc25288ba854b03dc01485971176257420893170ada07ec165895708960a949704597a62e165c25281fb01ee00a4479805f082215b41658dd50baf111c5684597a62e15b40fd80f7005210444b08ae911ee017c01488f7059637542258ad48963231472344939f0a08c46ea42d588a23e02165c0290c8a46a42e683bb0882046c1ed80c1074e006a07bc1fb20c603dc4af893b12c2161c4ae81fb0ada0b2c6dc83f708c2256c2698f9108e611c432042cb8ada03dc4af894d12ba24ec20882cb21de15742af838d08920f6c1dd89568597257422792e0854b0fdc230895b09a61d5c4a940f783f603dc15285d107ce2892152c0f703f610441528dd71f1a0f9c44d8a271426288c3a087050596287c9238f7707761f2c7c042cb8dde042c22787eb056a12c2152c0f703f615b42498db9054a12941fb846115ca113c269875715790a962cb8ae881ef07ec07b85d120c503de0fd906301ee2a442528a8c81ef07ec2eb80f7089e4b84877855d071903de2b681fb0c320a94877855d0abe120427b89cb01ee3a7474a841307190a9657486ef0afe1dbc54e8ab9039a0b543c0876b10260b2c15292068c332ba48838aeb0c3242cc7cd45d7944e175c5114615845a382a2ebc4a520c5175605d816a8b2f161c6ec81311d3511661fb833c88231d740fd906287ef413c8158495092e15ec6fe437f84a205aa1acc0ef12690d16074829686070c0c3ef8f6c865f10ec21e86d923bd08fe1a28347047e1b8a184c45908fd0b56969838f16a62eb208cc119165e0d645ad426981c2038c7a542678de620ea030c061035b0e140b5c32f04cd05167a882a31d7901860308321028a2f045dd807f0052166c38786c6828b0c8403081450cb6165c696861500fe036c2cb8d2d263e00c400d81ad0dfa0fda0a2c3230642018403f80290b3609a406c81450c6213c41bf92fb23ee478c8b0874c828b0c8c190806100fe00a413480d91a5a0bb40a282d5083a175419e82630a6e2bf414088af07f1051603f802904d2036c2cb8d2d263e016418480310036368c29e81ad028a19b48d5912b09ce1b2c3ee816a828b01fc014826923c647dc20881448613478c01483090bae46aa184d1e3204a0c223adcafd0d691bf629892568823428420143f79b4601fc014826901b24c7c5f18bbd22e10dfe1bd87c70baa0cf4880925885ab28e44eb42d187ee225a030c2d105aa00a4190832305720dfc03082d50052099c8f1800b08221a5e8d885d789ce1e32208c32117821a5a1bfcbb90062303c693807685ab0b44030827101b2036c03883210646196c15c82d504d2) (ReplayFast.packedGroup 6 0xc72121c075229e077486786010ecd019e75e8e0904d21c4c03341ed9d7a382480c826920e2155c77e924521de161c80b41e389c221ea0dec7d30faa204c3fd85e70cbd06de1e387aa830f0f1c32481cb120d04760ad902715ea1a22064ca670b6a29a2061c1b701e60302003c0070c8a120423f811d0df62ca405b84f70d5a0c8c18e838301920db40b580c30b9e0bf45ce86690c9a11bc12089da823b001c191847f0902191418e8383022a061c5e0816b023a0dd4839839500e6477208ed1d7023a12420c3c00706460c7408a838308fe120432280c902d6061c1ba836f030a13b41ca870b04b6097c23c8646830f001c191831d022a061c08ed07300da04720c3c0070646475c24086af112d047683981d700e607f2064c5910ac502de41c9054800f02dc18c80c9090213b408e800700e60f54183816b070a173c34185070f19001e0eb847f229e433c91b83db078a001c2db81bc823b02dc24080c909da0c641f086d102d60c1c03985cf0d060ec43c640c9816e11fc240831923ae191406482b70186164408e872508c209d427c8839035a05ac17e848f07b60c1c44f411d816e120423f80c9018616442c7831923ae191408e806d00e6061c37d816b070a173c59b8b9d178d061e33e864b23e20dcc122845e823b02dc240847f0192030c2c8858f0632475c322923707b6047437d88390bd60f2208ec6450cfa2d9c27c40c3a3ae303c1f086d102d6050c0a080730b9e2cdc06140c9816e11fc24091d70c8a04742c785910192118427c86fb0dc5032605b848108fe047418c91d70c8a061c0a1814100da01cc16184890b06497422e85c5018603220c3c0b708fe120418c923707b60b0c964857903da0bf208ed1d720aa0f84368816b178a0d4a05bc64510d21644030832107b60e0c05b848108fe047409091db07361c942a38187056e1fba0c3c06107b60f0c19082c3059e1914019801b016605aa08ec48109da11fc19083830c8a1c2c1618365030a061c0038b8b0b6e047421b81bd8bda021a08ec2a5023a1ad40de40b785020adc4348321070601841ed85910b1e191401980b70c9a24941e1839b0e4a060c00d83730ec2090c5a140b7850211fc24082b710d20c841c1806107b616442c7864505660c2494580b709e2147c1b981a5168502de0f186af0df602dc3128b8b0b6e10dc04342b3856e01841ed83210b22163c32282a511460acc27886ff0a520dca159c2a5070619140f1816b0bda1ad439a862517150a06434832100c216442c7847f25f60b0c2c192c905a60a043078383030619142c8854709020f6c2c7803308ce46fc1e184910eee006c37f81a5035202cc1598959012d119e23f846f0be20c24233486990d20f82324c3c70f5625f2294c16b0c920b5c39a42ff85fe14a245ec4131b29227e0368073113d0d4e0a1814100e6030e1a991f101851fbe1ca892500664772029c7ef00a504763a782eb036e04746158b8a8f1f2fac6f7446788fe120432281e308ce47c424886250f1d040e06f8102916f39dc15a8e1e8f57074c46046098c121eaa45aca871b5a2a32459c8f91b5a23ea451c6d90a5a0bac08e85b69143279c4f1849f13c1227e00d8683802e02342ba445d88fe13ac2c192c908dd0f261e4845c8c971a0c27c41998c96066244ec97112f12266036887c911f0af48834871983221c44dc483b9076281450484d91405221e5038a0f09c22ec2438c4e114d121be5c583da8b03160402f886e8927124c116822f1c0520fe13188710ae9019683b855122f5000e38a800300c91efe41f87be90b305a442c483b89c220ea284c50d0a1102ce05f80b2880b134420247af8c8a00a4443473f86662e7a2d4c55d0f5d126636c8498846b16a411a44dd83ba2b12144c4dd051116f617c8c268b7716ec2de873e8f1f1e3c5c5483f86262c5a1dfc3bf107d05f6445817d02f6386a333cd8f046239ca2c5c58b0ccd222e7498f6502f238da0edc1db03f9122623f92c924ba496c06084890035148626d89ca8763148437e42a985520ec449a487780e601b400d41698d9605a2182c30508a222f2156d23d257e196432e901284ff09fc1f042a985560aa41568ea8852303a4148483b89ca20ea437c90b16ae240c1a888d690db429c87d826290d72e941af89fe90d30f6419048658092250a42dcfb51f7219547de443d83621b6c21e484f936626dc24f89ae818b1ad431780c48f1f03043c787f89097115c4414845908a128c4258453088e2e4a425c92b088a2472422c84508a6111c5c048459246111448b4519908a11c428c4845892a125c365904a908700ac0138e1e8b17162c48f479395fe1e4c5824717801e216a323c64706390326322808d01921c5a1fdc1b108820fea19ac2d3066a03d241fc0c1088118261c082908af315e4304483b89b62e9a2c5c17b02fa387a14fc58b055e0a7c745482d9226114c22789108cc31bc4330482996363e8240dc2cf24a90d3e1a789a88c8f191c3f540c5887a10ec06292f6831306c40d48188901b29bc1b089b687ef0fdc4364193832611ea3fec2b10d1e093c80345098a121bac37a8bb28183030443447eb91420c72321cb271656190c5d147e39dda08946f647df8ad2067229ec53d05d51ade35b88d48fbb156c2ac85511fdd1ef66418c5a8047191c01147b3a09e0c723d6c2250462)) (q (ReplayFast.packedGroup 6 0x13cc088811524ae14cc29a8803020a0d9488e410583ba01d4014810480cf019c03a812b005a0144162834d0582495c299852f00522ee40ee8c0b029243740888299100e05ac30c87a50d9a44ac81282ad022504ae033807524ae14d42998bb900de00b402881dd17be005c0b1917320860dd436482a902922a440d781150cae0a540954163805a0774033806f00ea495c29a8bdf0a6600a45dc8051020b005c0a48117022a0a54544838d0e622594082844f16f5019e01f802d82c601bc0348141005a06cc21880668367058c03781dd005a01a403a814124ae14d4399887908e203cc38881ab835a02620b8c3f31069058e386802c82a7148457041478652117a09cd0132006432c75b40dd8baa0372095c247068e49d2016c02d17a9044e55e89cf15da28cc5744083849222d2029c38b15a500b602980750282014401683190586495c299806f00d2077406c816b035a140c19f8210805b014c129802900ea2ee4016847100de01a402881dd0f66020c8b992570a5e14c41e6831d01b2180421e90250ff9020e028802900ea2ee493e805304a601bc03481dd063a03643008145029e495c29885330db60d14123868f0271014e03a802d08e201bc034814103ba014c86888230d961b4c36e83cb108e495c29885350db61212029c053063201d401680830d4e0dec35092570a5e14cc0d689ec8107044c362808280a72ee401684710f660d3401684d100ea0bb402881dd024a00a4029831d022604ac1b8868722e6054c1278a4d12ca04145bd8587089e1e245a0412b83ba03640a28600822701d438b4053805a01d4037814103ba00a4029838305a6044c59b92570a663b2428188470bb5044e0f481dd06e21cec14587110c01014e0a08cdd03ba49f439e402d80de050402881dd08fa014c18c802d04a6044c2328711104e0b0c92e817124b5044e028847d058602b692e81d4805b00a403a80530b360c64028847d08ae0bb40ee82b7005a11842328e69264a02b41bd8717035a01bc388882703ba00a40de9036815b046403a84d5024a02b40894119801e212442b885d1106218a056c0ad197a315c0f78d74822701bc388806903ba1d8481b402d80a600a418c805108fa0504992802d06f606b408981e703ca1862089c14700de01a40ee80d902d603ac04c882708de024429c821f0ae900b6029834d005201d42cd831900a211f40958385015a06ac5268237023213540d98469104e221c1f6802d25aa04140898b748257014c15b807500a205040958083001e26b2095c075024a04ac11b81ec82573af47a8901b0056058c09541ed80de01a4073c76100cf140c0b5405381ce094c028847d02820bb418e927d058e0154033805280ab01d403781dd08ca1c44413903709ba059482384f50d6a0152029c05108fa094c0a3807503aa4c9426a805282a71cc4347901d1d7e259c7a940e786ea014423e806f02820bb418e927d058e019c231846501ce2494296850303ca209c0b2836c81cf07740f482970666054a033c1dd22e61a1c5dc805108fa01d401481d500a6019c347824f203a3afc3118f5280cf075403a80290e62259411b8105028e019a029cbb90052014c1278a4d175604145bd80e7101d078e48d814683ab07a40a3870a837b024430c414783ba11a4410882680a315840288b3b029505160b283b482733ebc7e8840f1ca1046605682271ae9044e4f78af7167a17043d84105949a2dd42c38b7680a7166c0a2868f202d0146028805280cf019c4f940e78b0e177c3ab8b4080cf127c4f584d716c9014e2b081dd24ae13fa028c47700ea433c35c8477264a090c02881dd00ea433c1d382ed08ea00a4029903d2432132403382bd04a62cd443e83ed240a2b4455c810515cd019e2b0863480a711dc992824300a200a441d8bdb057a481409c8fce80a301d486784770d72090c033805308ee11d408992190a1a01d48a781dd219e18040a38111075e487491b8125110e014414d82bd02323f3c7938fc11d4a039c1508e4e8227090c033805308ee143441d807503ba433c90e923705da184c02882bd0a1a20ec01481131142336c505411380521424286883b0392044c5ac8bb317520d7c27d828908360a32089c1c9074200a422782f30fa21e7c2638ec71f9e05dc21340518a1a01d4309802901da2a4488380511b6e213c4068a6f10be29aa033c0530a1a01d48a781dd219e18040a38111075e11dc23a8561024a090c5ed829b057a20444438029019638243d6806680a7077403a81470226433c90e83a705da11dc23a85610c2600a41218053093e07b415e881104a621f40de8b4f14be2e9443584df186243bc8dd41bd84a6127c0de86d707da2b3c55a898f143d06f624f850d107607fc378850d089e06f417981e303aa22820dec587037907fe8448a4514c2296c114869283db158423a847700ea0e9c1218053093e143486781dd243a48dc30980290c6a03b481e86b91076441c0288db714be2984518884f06c2217a029c6f1229e07748678601243a0bb4309802900a6190c33088170fae091415e881103da137c2708a0c83db43e428881c913c9014e286914f03ba433c300814702220ebc08982ed0c260494014824505360af4408825310fa07b441d81ff115e1b5c0ea83ed225e1f2c13e805283db00a406581ec848b453c0ee90cf0c02) (ReplayFast.packedGroup 6 0x340098878849719e483642458c1609b2121c063031508a61ad80a2843714cc297899c828f06440a380a2800f00a400340ef837e03ba09ec02d04e1028e09e892f005a09c410d80a31349086e09e892f23ae08a2051c2431382086c09e892f005a233c12589cb0df2249c57d80a3138a273c4e58245138612a44e3424384862702125c13d23ae24ba124c11b0412030210dc9cf027a24bc10d89cb0a3627444e086ed005a233c0e881df00b2052c17689a5071e1e0c28f87fb139a114c2da85e2843709244e3821b139e091624f8244849304f4497824b23aa1b4c08b887f178209244e691d7139608a402c814b063a2704176875709a21de4502424b938604f44978249139a475c4e58229139e016401688cf075a0eec4e2814b05da27044d285ff0eae1e1439087a7233a10342174249939e270c09e892f00b2092432689bf243a1bbc09e892f022e00b446781a903be27044e582fb08aa1d5c54d87850f061c8412585e91389092e3fd813d125e00b4467919d08461792124c9c3027a24bc08b8059005a233c82c91d5138a0eb439c87a90f0e052c1768a9b138109164e089a5095a090e18889ce827b090c4e789a5062a04f44e586f1048a073c28a87d3102609244e68587175e1b043f24249827a272c4e786f1048a073c28a87d50e3e269418a8029119e017c8e89164848b04f44e584a5139d090e09e82298436272a09ec243119e269402f89c1061e073411489c70216091409e872d0f020e3c37684f113a1091611489c70946273a121c9c10452271c01489cd0dee269418788d50f02204c45389ce8453273c12189cd0dfe08a2121c243138108a689588cf138627043798229048a2714055844714e22692121c2291386091412189c4848b0eec25388810881090e18981cd0b7e090c12289d1235a233a121c5bf088a222211bc3130d6d08a64e189cf0452090c0168249139a475c22589cb138a08dc467424984521b3412490b5139509264e782290486271401688cf089a08da122c0ab039611141254229849227344e7892f045209144e286cd0b7244ac4678447039602ac4e0824b86264ad440087850e421e9c69080d28493273c4978229048a271401485cf119e26ec27891b113a2139c4e084470dce27241898be51661090e36c91c3049108a64e789cb094a090c4e685cd04522712121c24b119e115411b82428497073c01489cd139e2694252824b14722712125c6f50892444427e4249938e10a42e682451396086c4e689cf0c7a127c12188cf005a24bc69287d3134a204c2c38315175d091636682452256233a122c5cd0bb241ba121c245039627142ec89bb0b9a273437782431a4909164979239139624bc4e285d9137617344e686ef0db2074c4e191c3138e127c2d78243902a269211bc1d30156090c2528237125d090e2d787db0f0e27042ff89a4846f1bc42dc86d9093e271c86891d508c20eb44e484d3086508a601488cf0de236a402f89a48437113c22889cd0052233a10ac86f07c1054e0a980f483ff07bc0168bb900c22d720feceed0e3a3bba0f7c02d073907b6016806083c701fc01f41dd89ce11842f0851d0da6445a0eac0f505a60a4a0dec0211901030e0d880c283670b5c10d4165874e00ca0b1ca19144e24ec2fd8a2282c31b2c30841538b5a092a0a3c14723f6198a0a3cea31c9a05e47e241459d6e0ad4809412d9592113c563412b805a00a402983bb0ad904665468a8712662a4a089d23b157504460bc8e7a820b13840a940ff803e231a077c34505d5039e9328abe81231d6c3d24075945a439451a4067812203a419d8b2480ab09845a8402d80aa07740a48bd500ea00b408a8b1480ab2f540a0805503ba03640d6809902d6019c39940b593e2113c4f740ad855e2c6a037d02d028d01a607780b480ab01bc03a806900aa00b40ee80d90c022c52037c055007d01a602a81af01fd019e128815680ab2f5403a80290b36039c03380ad00aa07745ea917306321e5c129806f00d200b406c86010db6225a02ac0ad06320e0c073806704a600a45ea8075028200b423f805503aa091c34786c6815b06b418e8bd501ce019c056862b057200b40ee90ab04a601d40378069028203640b5865101324c94821860b08e61b2c868810521ba0cf429b83fb112d041641f83b11335019e0ee8bd522e601bc034814105da00b41ba82bd090211fc273806681cf2f54073802900ea166a073c0e704a62f540a081050632044418c838317aa01d40a0802d01b205ac328811309f20e0c31688330d461a7407a86690f8e0b5c33285d282270e0c01681dd08f6015409641118706094c03a802d005211fc3ee805503aa091c347824f1d7e3f1c73d8f5301c2202a082c1ad063a2f5407380ad04a618c4319862b17aa050406c816b0ca2182c27c814101b219440ee8099005a00a423d812d01d60412056c25300de050401681dd058611fc2c192c9053202b492e8711028a40da082ce69037a209a073cbd500de05040ee80e706320e0c06c816b01322a5402840e797aa0504016831d057a120423f80e709f20dcc1c081e281cf00b415e848106f61a9c3508101035a050401681dd005203640b58619181a026413d83e880cf115c08c80e680a30db419b816102ca0ccc10a924a805b07740168067029601d45dc806f00d207f4028888d0292)))) (q (q (q (ReplayFast.packedGroup 6 0xefa09bcaf3026e1084557413796422bcc09b84771626108c55743bf8d920efa200c12500c104de5798aaf026e108c589413794ea2abc09b8421164104de09b847114f504de5398333026d02ce2ac80b283fb10040fe443d80e6200a21bc1bf06890ebe44786a5075d09a60eb802d04d10ece36a83b30ff100260048011113110ce75b90110aae10c6015904903ed10be0e891fc824728040ad812286eb234c1ba88f88853045c82e442786620752209c26104d91036359836d0cf21aaa1fdc3fb1c211006200841508423be2200ce2f082638a21fdc223045e3bda1fbc223045e3c0a0d6c1ad11c90bfe0d682fe826b06b409a427d835a09f2149c1ad052503be0d680ee83ab06b40ea4067835a019a02ac1ad00a90a460d68290866b06b419a411d835a04721a2c1ad0689041e0d68106872b06b41ca43ef835a169a1f4c1ad0d7908d60d6823487bb06b459b43cb835a24fa043c1ad010d02360d6808c832f06b40cb43c9835a0f721cbc1ad072d0f1e0d685f8863706b418d42fd835a0bf20e0c1ad038103ae0d680ea830706b40c140f5835a03d21e1c26126210f060d686fb0cee0c6a1dfd1e108c2384a1dac1ad0052191483481830c4d0bd610b816a837307340dc40e781460bd4073430fa60e295426f8a4e81fb1b4c07e41b58b9e06d42c8858f161a0c3a1d7c1ad176e1a7c447439b8aa21f7a1c7c31325750e2e0d681d70cd50e1608a905c867f00c419f4363855e00ac1b142cb8b9a478c16541b39d4e3a8420d8e1c82a706b40588259002206cc0a94383932e095c4c243818b2620aa001c559056a000a1bdc7bf113a26520a6c55702990dd61aa890081f7038407d420384061e4a1b0c09102d50d7e72b81771f3d071e0e3916280ef014403b435983da09c21a9c0610286410a1a3c201000d0cfe02583d300f50bae3e382ea86770e0c3268182843f14e451b821e866f150435843338aa602cc3ec405380a600a4080430d85762f3a001c02b0d364914001874881cb03848ba40b38e8e1f9c3a4802b056a17d40728dc8803300640594015802a0c3203cc03100f106de02686ba830f061c28681b686531a0439f4159801a0562188c57b07ed0c3e12983ee861b00241df430b84a61b8a184c93b005a236202fc05f23a247aa170c0a3013e23620bec17d111639040bb8e98855301440149024847f075c43c4211804200ac6d241ef83de1bc43798b3c83df2ddc37c8b40837715442ad8fe2835f3aec711841b1d9501962b48064820b041405141a183620c320b3c74f22ad053e138816b0b9e098a09ac1d7005a1914039806d02820e5443c412383ae00b43228a01232e21dc86741018202110c4794101888e114456840e984b605aa06dc4d309b229a206cc03f00a307b402840998b16028a038c2a9152101ae0148a2480a301440f781ff00522d7403580711db2384471e8f850aa2301c21187431f061c1c23b82ad0b1901c620d84171646390c72085df08ee12c4535406b96ba3e5c7228f871dbe1fc47c784190aa2301c7c9874308ee1c1c810858c80d30f940804051805226240f78b5d005a07bc028807100d64bcc06c8029177611045e0830880a301440f78099037644cc8d5847701b60b1403440db9c6e18847b0409981b645ca038c0e900e201ac01680d901b607bc0f2923300a2086410f87a5013215ec29c8617026a08440a7856d0f8a048a0a7cf631f1e3c2c71f87191e3d04d602881ef01d201c403580d901b607949198219043e1e9404c86170cee048e014805307e604067c383591c7903a6038806b005a036406d81ef03ca48cc0288219043e1e9404c857b0a72185c81580290e020404074801b02ce048c04b91ed07e503a607491970c360afc09a40998a72094482191ad0d92084411f82bf029e38dc7838f691e3642fa028d23303ca00b406d80d900d601c402886032056026489984f122560dcc3b086c9060e2e4428c8122813300b4028806b043240ac30187a5005248cc10f81ef0af614e412892f300a63e1c71e8f09081e108c85f8f811ef23e0c14d861b166e0ddc5eb4051a466079406d80d900d601c4014816b1312085c04c8051035e0b6c0d0836f16860e940ddc1ef16b906860168029131201c403580d901b60794919816b0132014416d81af115244cc09082e125e607bc59b856d20d63e3a04cc16b042e00a44c4806b01b64bcc0f2807103fe06ec36586c903020c2c1b586a722e602640d781a101260b9c18785b1216e183c8274099805201c403581e5131206ec18586cb01b648cc8b986a706d606040b5821703de036404c809702420c3c93683f108be0e945ae430f83de00b4051856d020a3e2a185c6c90ec21c048998c02837705ac10b806b25e648cc0f281ff037618c485b8541103a03d416e8554837705ac10b8029131201ac06d92f32466079406c807103fe1d8404c81bb0d0a0b842d390b708be18ac16043098ada014c7c04051813220f402842ff843e14e429140b388be182c05942f385fe1002161c02d061506ce36986cb03f206ca159d1e707820c4430e42a5805a0c8a150c177014501e602583d300f10a660ff827080fb0a647ae407b80f600b403e4299803a38d2149c0d90a150a3636587ea85131b2c3d14281864605d4190427d8d461a741cb876c837b00dc11281bc84eb155c2ce42698c8a) (ReplayFast.packedGroup 6 0x3343db81950b4a316a11cc10b06f207140d187850362289a0bfc17f09e2288a0e4c45708c2482c52e417f89c2028a0aac9af03ba26c2069ca6503ba2982068cd49001600c4024801a814b288c052806b88a2113c03588d8814b029451184d11432448c2758c70814b288c26880a511b200a40168a25089e28641ce8756814b032c0518a2305c2029437c8a18814b288c2288a2102aa072442a84d102fe144c3e787d10faa1f0c3cf871f01a603448ce80a7015202940108a1d14220ec435a853b07c638c4142842522a2168c76e823886970d2c60d88a8887f1b2c21f419f88ae13ba0c0c319030106563dc87210916067c0ca80d288df014425f43cf8a6e0f3a011c46d0045119e3a7853c847f20247cd41658cba289a004c02d0c8a05940eb8009047d05960398164801300b43228008868b057c1a2445d8a7e2f1c1f7441d8b9e15d21aec6f906b9106687b833b10b2189c1d2800681fb1b2407e433587a60cd21c7c08117e906c60e6838e80cf06c40334015802600520acc01702b104760af811c87ef0fdc57c427d8aba09f21cdc227073501be129806e80cf069403343c1845e3ada05ac50d078200a420c84e10169106620c84d10782057c5be43c1883214348b084d1105a107433b85cd238e41a41f586450c4e0f0419b441d88a2137c48a441988a2113c269890f00522dba1d5c3f52199097612e824d0cea03d205ec0bd00a24b342f4433781122212199d339007d0bfe2ac8557202901762c7805c818317ac1df402f805e009c72b40938182006c04987f8855320141544169853605a44b44093812606aa17ac5ad05f90b1655d802911d50ac641687f50ee504b637986ef157504063178577088101c6080847708ce01c40808477056204b402942b1a64a0182080c07103da01c40968bb90202219415882c522c10ac60d982b110b61172087c2cf05fd040603881b3025a2ee40188253058a04047de82b110b6043c22e8f2300920b3c17f8076858b0d4c37f835880e30cfc5dc8031058a0eac2b08070858b06cc0968bb900a20b1420e807108ea11dc0c883330a3246c499282f4866701440968bb90062094c3b9833320aa01b48d384cb10760acc7b243338ee6116c6078494825b04b41e98754825b495c2b08337083211c40d9846f025a3eec7da8fbd06663eca237d2570ac200c42af807100c200b485a86cd23e9106623384191f9e106c7274419882e106472944679f763edc2118e4a866f00c4014833688cb159c36f441da0c63f1c1178c66858b3ed420e846480e30b1403844659f723e9c7b08465055600ac85d42ff80da050c10c825f035a0fd417f44659f7208bc7b040718cae01c222ec48d1f7110ee7108722883b3d8432e8fb8882704cc4b6407780ee01ea1fac06d00e61c221adc09f01450d561d882590f490b064b482c115210d3e820824b16b9018e3e4806307ea2d1c3b481aa84ff11dc13f41df83be48720eec4e703b90d1608b91768637430c18d41e38636166206dc0db03c6299219bc5cd23e90cd692b852f08390ca60988e1e863f00b419042f5908a230c4c9844711910b7e70f8eab08423ae216dc65525090a76309847c852f3a7474b841b1c350a5601486450c5618cc2a342938fe625241898a4a83f713dc41b81fa85171bec84a425589ce46c2122c6fb000e0e9440e4213834a19fa021c65500560ad434d8c890e8e149c3f3804284130adc30441e98ad6084a0e8c1d124fd078e26f8a6283ab064415e847c83330adc59941939d2e3e247c383331efd063e37f84e707d105a630483350791013e14e8565009d046e3d0811b13560d5451e411b86b60d3a05cc02d05720c8a040c11b010200b432d408182360aec35480810172064a08dc11b007d02e608d862d01720aec30281e905a60c8c225802d0a8e020413f411b8d520aec05c80510102064c8a9828b066218b4352869f0c0a07a40b5819908ba189c225833505ba174c2ba820903f60c0a05cc605057602e46428ec90d52064c040802d063e046a05cc1690c0a0aec22582df05a63b2405c811b852600fa05cc2bb02d2112c169811b0c26078c28d80b911da2b0c5588acb0e464ae20b4c16b03d220ca08dd04f0d5211d421a4081857602040c6836c8103158430281e9031e0a2c0408547110a1dd4125408183aa112c30282bb1d921aa40c780f101020a2c00b800d0ac206340f484f10756091408d816907760ca2122c5790c9e14dc1fc843b0ee604148078ff9081e39c20eac6050ac207a4122418f8c0a0aec14a81d505760cc42b086051d921aa4352869f03d2063c12a826d03321bf422e845f0b6211d425b42558ac21a9430281e90a8e0cd4442824b977200fa0eac56103aa063e16782dd05b6063a0eac6050ac21a7c352816b033200620c6c18d06d60da4352869f04960754138860503d20952125c18d06d218141b586a9052e003400981e9047e352401f418f8c0a07a422582e90a8e104a0c6c62d04e21bec27b824b031a3f84926418d89ee09c437d824b031a063c30281e9231a0cdc232834503ae0c8c17a446585720bd617a82e88887110c0b54463805219142a3445d84a2055c305445584ba3ffa012cb4d096612840124137826e1e52226c1370e6d068e09b81a288971a9434f80f4889304541c5444380aa0c821dfc55d072e117a0eec1dd0d96)) (q (ReplayFast.packedGroup 6 0xae4012806f0a5a18c431581210cb602ac2ae80290b1e2c640b58897025a1ad423b80e72362116c4fe406f8c56196c129855d0ae643bc16b82f508bd0096090865b04a602e42c78321018217b403782d707de225c32d8253024202e42c7855d0bda17ac190806f05ae03d433d80c107de06dc615859f064618c415c802901560bb41e88477095646c4012808b08b620ec04d810880df02e4190832305721574090858f0cb601bc3188253018200a403080ab0a5a055464a8585026a029c09d83d1065e116a0aac0290a3e06a40a74135992a16148d7813b08b6105c1f584f9237502e613880b90aba196c129832100460184966412d84a6207c060411d8f2e03b408e41218aba16642b8856f0cb6048423a8477092a19cc0a34121824215742cc856f0b360bf444b8377086904862ae85990ae21d52055c3230aba0af4055896f0b9616a2055c2bd031206442ae80ab0b1e048419085ed027e11dc0b580610b9214fc1ed83cf025a266c436412d805230ac1d98b19025902ae2ae829904fd0096014845b011622c401280ab085e0d74958412d8886053a090c2bd023b094c060411b8b5617b417e82dd08b9029e08d8581014d046e6fb88930f1d045e1b3825682271bac26f839882170af4225837082133c547a18eb5047a3eda032ce7b00ca38aa080cfe31dda083c6f640ff98660c82072c3f5035902660c8809881b71d340148a50818317b40604075823601d206cc3c91be2005c19c814e809b0864026810081af12643a78bc681ab07343de916281a7035438f844c81930bec106407d8aa207aa02fcd8d117a422a00fc05f09e201f40b680c911ea0d6c00f8adb027a257c57684a315de139473c84e715c621cc55d40c988de2b2202fc07d02da2b9c270805e80fb2bb4051807d22662b9a03ecabb027a01f457781fb12be007c56d839101a61e0426987b715c6067c905407d827a257c07288ac80bf2aec00f8adb027a257c25090e500fa034a00fc0d700be036400f80c880bf036447a8aed003e2b9c0e78d250faa1c7c512831500bd036655d80cb003e04942e88aed15ce0e442fd87810e5a1dac4098ac901b22a7c326812120b2014a06cc313021221042d981b9240203fc415401fa266028c0e1801f15de2aec08980db153e0be40858ae705e20362085c4e301a5036e576801f15de028c55d88510f0a1f5c426831315ce0774827884b15c503660ee8ae2803f007c2788ae6803f2bb400f80a301b22a7c06d80e58fb61e1c1c88aba81b712943f091bf15c5036618087c515c6135c06c401f8146070c09286370c9a2a7c576837d02120c0455d812d038e1e043c2872d0ed6204c16684f115ce174406987bb13a619841c08173003e153411581a30152231a06ccabb01a736b40698adb0942035e09e895e81a736b428687af0ba200b408b8ac90eae1dcc1dd82490bd10326158826c80fb2aec1148a8f1556044c564807d02ea2a7c17b8a2480fb0bb43d7863f0756257a00ec64100fa0ad43ec87410ec6034c064801d199a3d1a00ec64101ae434c167801c81af094485f8ccd1e09034e15382c7063903266668e3280fb034c03e82fd05ae0c7203ec0d30bda17ac36980c900fa3c62064c7ed072e112c31a407d9cee0bfc80a8085004e06bc06490d3228618bc16780351fea01f44b4839301c9034e1d78f19075e405473b826f019333341288969217d029e2038bff1f620ff47d2409f89a2027c05380c901ae042c1b580db07fe0da41b5816b017607640698291005243cc06c8a510e55034e01681fb21e6047432680d2823b07648ec8369005a07ec4ec829705ce0c3415a823e821713440c8809e81af027c26880d70321036e04f80a721e61f0451a40d7813e134405380d701b6042c0fd90f3060611d419989d9092e034a085c16b04e206840fd85cf0192042c0b5825102ae0cdc138410b8df60c0c100806921d611041f440db813e029c1b5832301af027c05384d1106e134404f8191013e075c05382710df605ac26880c901ae036c94582430dfa1ae44ec90270cea047402a814881b7027c05384d10192035c134816b04e2173c0eb88750df60f2425e84d102d609440ab81a10d7209c437d810b029e012406d80731079042e26886b902b627640d081d710ea2ef412e86410a6e14c429f84050c9e495c09a82e281af13440eb816b04e2173c37d921d1c421ae40d0813501ae036c1cf831c81b7219420240d7a04e4a2c19d86168193143c064836b03f6449c879832301a7325483140c981920a2c13840c982be035a053c0c909be288c053827120f6027a064c09f2266029c04f84d101b6239c53484511496032460880d312924c5453440d383a61be48be40c994d220641a68b8d068a298424f8a26814f027c2688029005a27ec06d815f019229a45368949089e029c5258cb5144d03264fd80db013e134426f802914ce1ba401689450192057c52380a7144e06c43c0877f0f6e1fdc0e49219147e0a7434a40a783b2229204fc4d102fe21c48d5817f10e2134404f89b909b205544d8409f82fe21c427284db11ce034c04f88e709a2289c9928a4b18e2252414986f30216128c053838102e608e2053c1c51122029a0aad325125a12bc0aa88cd144e128c0ca8255136906562da84532011029e05380ab062606c431e84a30b8e1e043c281d11b3e) (ReplayFast.packedGroup 6 0xde78b82311b8900be6d282251d09009e125849280433d141138ed2802710c42a88432801b003478880130042190452c4021912e00dc7f28e5715ba1d0481a8021001a3c441d48afd004e0cc4795802f06b23db201bcfe51cae008400f8013037600347888f9f1d560d7c2078fd715fa0c942da8362805f3f9472b8add0e8240d40098fe3001a3c441d4853b04a23bb42b48de8804f004c00680271e2100860b580131fc600bc6f68231004206ec0068f1104a209647768569006e0672017c059002600a40068f1102d6094412c8eed14b2289c0098fe30ad23f9472b802f15ba286446c839b0e8200ec81a80c913f1009e12882590201004e0138013007a3db40428359009e020a042c0171fce0ad47554083804e005c0098fdf007a3db40068f11000e17b42f581ff011a01fc9818143216a43fc126831d0682093a027c02703fe00347888017002600f47b6808d07b2013c03f93030286050487f824d035606fc08b8bbd01f23e7a027c0270bd6003478885ed002600f47b681531dda07fc0468fe507aa013c7ea8235008215ac24183b90f3a1d2c8878e56809f079c87f824d01ca018201ec00d1e22088c3208eec8027289c00b8fe70026009c0ff8fe5002e3f9c0068f11011a00f47cf868d14520e0c138403d801a3c440ff808d1fbe005c7f3855900c203a419c8eab06b204940d6869b056a02cc92282fd1fba03843038be11e55009e00b8fe7007a15c42b98fd51dda1f8c0138251013a40d43a0869b1d5500f66f68fe5002e3f9c01e85eb0bda013c0418eed007e00dc0b582511d561a6c15a8741206a082c1638321024a0532041c00d010d013e6f6800d1e2208b43f181531ed900f60068f110b2a14c430f87e31bda003478885950a62187c7768fe5002e3f9c01e8559145206f409284f102c500f63438286804f00345f68f10801b3f947558027005600342ab8e5713aa1d443a087d903e6443c7f3829b0546005c7958ccd14b1009e755802b001a155c7b682ab03ee1d043a889d51cad00360068e5680273db432c8fde801b004c2d1808501363f9c00b8fe3001a3db41178add0e821d4411d87490e361ca401383250aae3aac155803d014202a40278f2b061a037c3ac404f8556340c19580fb0116072c09780d2807b004c04d8fe7010a005c7f1800d1eda08bc56e87491d5610d435485a30e821d4411d82510e8e1dc438a8027064a05b41b882bb1e56013c01e82c9014e0bec776857d010500f679580171fc63db4117803c809f3aac7958f6d0556005c7f1804f0cba3f7a053c2c705923bb463291471faa08cc6f6404f9fc608bc18b8083058e0b246328eec807b013c0554013810a026c7f38017001a0c942ab8f9f064e3cac755803d0542032c0c68f9f1fc63db41178c86801b026c7f38085064a155c17680a71f3e0c9c79582b9179e3aac0068013055e00f415081db0196063408c40a79fce005c7f18027014e09445e987510e82226c6de8ded14b201841e1804904be219c0d68435030a042a053cfe7057a005c7f180270aae3aac053881b0c5e3cac7ea82a30726159c0fb8741186e17f421a80ab88e63f72053c2bd002e3f8c04280270aae3bb452c8add0e921d0c38d8707086a1aa41b8816d0142032c13585dd0871026e75582b506fe42fa045c1250252049c7b680611bd9022604291bd17a5021e3208f1081073f542328fe280eb377c6d282a11b1d018e7718e291df23a147788c5f1df5005e0128063002e1dba031c025049501766c88e0c802f157402e80170ae2166202ec025007e009400b855d0f32018c016838717720172031cbbf0881017698182d0802f00940a5807307aa0f5c0368213177e00b4322805d0bda17ac2c791d7210e0efc03185a125ba02c408f838b002e006c04b80b1004a16ac08d83f10696041402982bf01ee1cac04140178bd600b432285ed077e0e5c01282130aba005c03a878b02360d2c36782bf08e6028c07b817c80eb00b432280250aba059c06b8283030618d2031c99b004a2efc016814e80bb009414c814a804b009409e802500ea021c03182bd0aba01742cc857102d6478c04540878dfe292202ec063004a475c03a831905720af401686450c5601740b5881f0122022a03ac025005a1914044806300ea021c8eb862b09f2163c2ae867b052a11cc18c85ed05fa193c188882307aa433c8a784cf0cda053a044c55d0b3211dc2b7857102d60bf48f18377112d021e0128063057a01d42ae8123103216640eb85ed23d20c6a03ac63100c7009401686450aba0c740318605059e102c1698463030605bc02e827d0b8618548a94063804a0c7408a802d0c8a15741ab858f00c61e5c0604063804a0c7408a806320e6433c03a855d06ae163c01686450c4e05ac1b682411151018e012831d00ea1aa42ae811506ae163c016864510720ed416b86270832022437d806d07ae0f540a1807308f6026c04380e90ed2119c031850702d5026e26684690ef901d6012855d063a04541ab91d70b1e00b432282ed023a17b406085eb1072469c07a813f09a213dc27582d708ee11cc03a83d5028601cc04d8063112d026e061908680eb00b486790d900ea0bcc1728203053e1144468837480eb099403a882911664b9422882e4804b00941d1865b004a11dc0a3408b80a60262037c5570e5d009605c83210646))) (q (q (ReplayFast.packedGroup 6 0x1fa01ec67320c500e68eb84f8806b00a43228336804f0f64076400382d600d4013803d074200042c780170052000c12582e105da44cc02484f70071012601483a10002000c170913305da19141228038807b00d400b800d0a9e140416f40358b9e07c4442804905da00d401381f10b9e221402482ed000600f401c800d00c201cc0368141028600a43228897086a108421582790036097c0ac83068093173c44281f1009200e45ae4049807a173c4428c0f004e00a4322839d01ee099c0368073022a06045af80bf07163084073807105e500f601f82ed0b9e22140f8802707c200e61d08001006b286451489331445009e0018027006a00e404f841f000100e650d800300020e842a1822f261100d60138029000600d41d08bb90002027c170803909ee00fc176830e8073026450c9167144500d644b9303086a1a640018029085a13b41fc808f07e60e1c8f1908b005e1522013c003004e00a41d0800120f60b82013c1f10b9e00a444b84352606139c1fc928b07e60e1c43091e321160cf40ef85488007009c72580390005009e0248e77006a000c01e80271ce622541178e3d057a333470f84871c65009e01380498006140470f4041872a0dca01ec745000500d601a8e6e807302b470f4035806a38f40998e1e806b049419480611b1d000e72b80011cde387c01a8e770ab21a6c3a187070006049409981311c7a363c5dc80411ce60b6c73140039cde387c01a8e770002395c01c86551ce62ee40018d8e807339d470f80351cee000434d88b71cde1d1c3f380b31cda395c208868b08e239c201ace1f006a387c15182af1c66392c01c8e56806b00d401e8e56806b395c4218001009204940268d8f1cde04cc71e8025008239d473988ab1cc64acc85d874109461c1401a404d800201240988e6e809349142a880171ce500d673980011cae00c473784131c7a01047318567077200d403b404183da01e201ec0e308ea39b201dd2a3143500de8f1804c805f075c1e58106804f005c73b4021805a0184780401d8a96149413a40138abe25ba002ce0500b6377a000c16b001a00745dc825102ae00140f68013000200840278969004e0a7a010c4c50a8a0ad4010400197720014009802f098a1004000402188ee0b62000c02b177209e42ab81f70e921ca41288021000222540b68bb904f242fc0bb8071056e25d401d402197720084070803c805f07b45dc825102ae0964068804f024a00bc0208eb9006e3a1a020c25102ae07b40688125009e2ee401e80e101c6088201ec02b20ce01f439390110e8e155c0fb402fa01a3ad47a180e100f9004e00281ed00622ee4128815709a2004c2628eb904b20f0c12f804901a2013c74381ad264a20f40178037a17e387a017c969005e0a7a009c00503da2ee41288157002600dc15a8969009e0b6201bc00500260bfc01581ed04a2055c01b80d1009e04940fb87490e52419c01e80e11e8d00f6394906708460384719403780260bfc19f8bb904f20b64779868b005607dc3a087470e0a1f9c41784110a56149c31c85f30caa194c0378d471fe63bdc09b80410b7e0eda009c02b000a07b45dc825102ae00dc01e807102f6004c15c804f04f2155c34881f706c61d24192872902062f3a027c0d1021e2192009c1ed04a2055c03180d1024a013c0094063805609e4010855701c24a4a027c0e101c611d479f403d83da2ee415e8027007209c41469144807315841c740378ac207b45dc82af054601c4013838f004100be0f68bb9087e1344225810b08ea486441d402780c20504018825102ae0f0c12f804910ca06b4433838b07ea042a002c031177209441fd8259009201dc09280270ac200bc00282af0e560e3c03840058056001411790111e2e155c2d181f70e821d243a887290fd208ea002c02b1e123e1c7c285a30aae07dc03e8741000a07d2017c3c1052d009e0188bb907f6012403b838d00f60ab4548821f05820cfc08f8213005a049412f825923c601641288157004e03c4385801b074a025c1f884c308be07e410b86e515aa23dc55e862915f5009e09c849d045e064a00ec00d004e05ac006801d009e469412c8251005e00f470385610072260a017c04f005e469412c803704a208c4031829b055e0a8c7dc8f45028a086c04087b480c742fc333404f9b4a08c475b4039855e0a8c6ef838f1b9900be89b9010803b00340b5801d260a00bc00b8251009e09dc03182250071018e77d82b5217e38a2027c251002e007402780290bda173c017821104b6019c6d98efb056a1f643a4872900c601d476980e110624b9203ac1c1056e0cc406c842680c70264238806280cf080417f82251c0e37cc15a87d9072615ac0208741206a07a41638321063a020c6e682b700ce280403a408381c217dc1038702809f080413892e5005a0c7c5e083e70ad900762af801d21dd00e601e8e06803b096413082ed069e17b42b9855f002e25bc00e89730616013c83980e703663ef40418fb4803b080412c82610bda00a400b821104a200746d28e871d623ae470f8393007242fc04480df02d1007600e82ff04220a6c15b81f713061d043a487510e520cb40708831201239bc5e98f128107094401e82b50abe25bc3ec87490e5220c406f80e1065a0b3c0cb8209009f09440ab8973219e06d201ec2b5130500ee78b82271d9d) (ReplayFast.packedGroup 6 0x161618005002b0dac00a4005804a0014161836f0ce20c748758115005e016a002c1d70009005600180150322075c0c5815d06de07bc18c8409002e2ac40c8834d02a20bb41c48acd0f0a1dec25a845703a9005e1b0803c802b000c05a8ac6802301d40b5400d83ae06441b7800582ba062a000c00100da0032000c0050b9a005444286fb00e20bf40b5801721d60a2428386b5018e0f54100801f219e219c01983b10dfa0fb425c8001005a03cc00d400d800a0034008801d0295007e0a58004802305ac063806e801b00140068011003a2efc84383d516ba1b1c1178164803b003400885cd000a01cc8eb8015028605040428919078e01fc0758b4480230cd43aa400d800a052c006800707c10036002814b229e421c10090550006173400a8c2b001a433c63983a7074a17bc0088b970692039c8eb801f00b1004604a8afd25162c6400d802d051e11a42358160801b0e9c8a7850f01064a2c815807c800b00142cb806b265a24342b6400580d601841ef83bd075a0bb49968077121a173400a80030bba0c8c14d8d85001a08742c482510ada017400e80110042001406a82c4801b00340218c94801b09cc5138065001a033c20d8e0c801b003401180d50051007606780cd1cfa39ec00e82310226288a035c0890496000c01f800b16ba066c228806a800f005c0034089802e05ac1a3850680bf022402f841b1bdd022602f841521150076118889b22fe007203ac09100b500060008074810f214c07f408590a6024a041c8530891020642980fc80ff214c1c5407d8002053a03bc001030d01c642980b680d70004337405180020e1a026c0010a91011e0009154807b00045b5402d90a612ea015c00104e1006e429801a8053000447040238002236a010c0011175004600088f6801f0004476400d800222e2002c8f1000300040ec800d01b900060158001002200f41768a19144628a4035910d01450006002800f0002157c015800d259a00b401483230642008c15b8050800300ac0028025090211fc008803d00021b0c3e64005801a00ac0028051056e0044086804703ca190401083df0afa0dcc85b8b42808f008400683df00560014028802d033200f4176800100520eb40238a25144e113c52e8a4701aa251200fc07704620132008c07d00fe0034966802b005a00a40b58b6d06da02ec13d82b7003e2bf432086b506420664038859b08da008c126855f00220852038c01f0c8205ac03f8afd0d6a00f40008029008e1f2a00fc02b02d601fc1b682bd01762db401e8001005a00a4131832105ae0f74240875f003e01c405180810bbe405c0888ebe81033b0473e8179203101fe006810d005600b414040218052008400f407d80a20012010c00100421114560402180fa0084015407d958e113c0004079801a01fa03bcde71bbe106c6c5402f8df617341ee8a4920c2005c981840d02d6075c35a80c701de10ac01740518056014418f407180020034016875d02560f7a035c029000200b43e58c95017a286a028c00d01ba078401692cd00a20434306800100d6115457e84e900a501ae00680dd03c205ac00086fd00a50146006810d18f600040148051205600ac167862f0b120d0c1f3801f00d6005c97d406b80d6113c967406b809a177c6f3823100b301ac5114051801a05ac1f3816b23c6014c0004047801a0004021ce150836209201ec00d097d0016152802a800300b4006803f06460a6c0028b1b00010016016839d0052007c0658a2702c62864184800503c2073411b87ff094616fc8218a1b143e129c50e4005800a00b40b18029235a0a1c804400580521c3c2bf800d005a032c1f083a1000200140b18309235a04c41438eb8805700fc006c1ed00562d74006802b80a200ea006c3a100b200ac0068004805700b48d680510f2207fc01480790a0a0fda002c00100090036016803100ee011c19f805105521b6401e400580f200fc6d2802d000a377c006865b1c0d003634d87410ec60ad40028ddf1c0a155c17680710196215450c83091426073415b8dcd01c202bc2fb85bd0b76010c3ff4005801a0d3450c802b000a28a435984f7235a0292015ce050056155c1578a130572373423a8dff0eca0d448c4407980a2286a006c745001901c6014801e809b06cc038804d1fa23ee420b8fcd08ee3f4c23890cb1f8501c60268fc700e2379409881b2809b2fe47e8400980122d74001804d00160cfc5df908700a5002602681d700124264177406980a6000a026c04d02d6000c0148d490c8a2d741f2803100f2034431d841c809b00240058029060a000a004c00b00060024026805300fa01b4034407d8052066c228866e80db1fd40b540098012002c0eb843b0076418a004c1d700da00a43228bbf087a002460584ed001600a4001816b029e0d5404a82b307c901be84383d3074501b6036838504ce01b40eb814902d6190412f83850c2e40ac2149063001600a4322888d0e4601cc84384ed02e101b6014864501a21dba034c56d20c5019e615805a805f016c16580c7005e057c1fc4063a10e016e8b08002809f000c8309160809b00a403f403d893600f2005c00b17721bfc2f783c3181e4cb4001802923ae147c8d881a705d201340c78068809b0dec22388be8017012402691d70052002c34b404d8dfe41841ea851f0352421a024c02923ae)) (q (ReplayFast.packedGroup 4 0x940b5801300aa25cc04080408027015c49480190035001e00480070023003444b800f0bda410c0d481a70012475c28b86712606157c00981e309ce13c404385d700f9003e0078001800201a2005c3210dc20c8a004c0090002002a006c00d00020044996800f801e000a008c00d0002000c00791d7001a000c0008005009a05ac8f1820100bd003e0078451158d0036001800d001e111c560400d8006014c37f800b207e475c00685910b1e1f2428f81a9064217ac07a82d700f900360019055181e014c102816a8017002c01f4009807e00160048031000a00ec5ae4005801200c444b8009006201440029303004a1afa002c04900b617340028009006201e40018435110a1b1c06d80390d5e130411381ad03fa06dc013800c801301ec02280470092018a002c079000a0022005c00b00d100368158036800b0034002836506320b0c0084005800a075c0068185063a1804161891900b5003600680050586016c18c816b09da0d52006c00d000a075c8cb91030312172c00a804b063a1f1c00b801d208e091c544401d83ae1ecc22c83cd0a7203ba00bc473179e1164175401583122804161805b000a1e6c2e58189001a0b0c0eb853f260610dc02783c5067a0a32006c2c300b617340c48440800b06440028015006a003200ac2c30029) (ReplayFast.packedGroup 2 0x15800b00060004002914f001a1bfc0334003801201840018001801e0002001c00705aa000c0088007001a016c4a080c5008500460068402801f1bfc005c753000f001c00883a7001e13c4004851f034a475c8d885ed0b220c841008471001606a40d383530b1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29241 : (runProg 6 (evenMask 217) (s29241,get4 s29241 0) p29241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h70 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s29241 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,(R (R Z7818 u104 104) u108 108),(R u1 Z5 1)⟩,⟨Z925,(R Z5181 u124 124),Z925,Z925⟩,⟨(R u38 Z1927 38),(R (R Z6030 u70 70) u74 74),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2943 113),(R (R Z6864 u104 104) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4294 u22 22) u86 86),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1262,(R (R Z5326 u22 22) u86 86),Z1262,Z1262⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z6270,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4838 u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1404,Z5528,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6540,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3316 u96 96) u124 124),Z7392,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z694,(R Z5011 u96 96),Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5825,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,(R Z6711 u118 118),Z2652,Z2652⟩,⟨Z3616,(R (R Z7668 u104 104) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3875,(R Z7852 u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨Z969,(R (R (R Z5203 u22 22) u84 84) u86 86),Z969,Z969⟩,⟨(R u38 Z1943 38),(R (R Z6082 u70 70) u108 108),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2989 u42 42),(R (R (R Z6896 u70 70) u74 74) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4574 u36 36),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1294,(R (R (R Z5350 u22 22) u86 86) u124 124),Z1294,Z1294⟩,⟨Z2249,(R Z6322 u104 104),Z2249,Z2249⟩,⟨Z3213,(R (R Z7121 u74 74) u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z557 79),Z4890,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),Z5627,(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u49 Z2509 49),Z6580,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,Z7575,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z737 15),(R Z5052 u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1712,Z5859,Z1712,Z1712⟩,⟨(R u49 Z2706 49),(R Z6739 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3680,(R Z7692 u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4078 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1064,(R Z5257 u84 84),Z1064,Z1064⟩,⟨(R Z2028 u104 104),(R Z6130 u74 74),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3035 63),(R Z6978 u70 70),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4740 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R (R Z5374 u22 22) u36 36) u86 86),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2330,(R Z6444 u118 118),Z2330,Z2330⟩,⟨(R u63 Z3241 63),(R (R (R Z7165 u74 74) u108 108) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z599,(R (R Z4927 u36 36) u84 84),Z599,Z599⟩,⟨Z1493,(R (R (R Z5715 u36 36) u96 96) u124 124),Z1493,Z1493⟩,⟨(R u113 Z2536 113),(R (R Z6636 u104 104) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,(R (R Z7613 u104 104) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1799,Z5930,Z1799,Z1799⟩,⟨(R u63 Z2815 63),Z6782,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3732,Z7719,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4248 u84 84) u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u88 Z1162 88),(R Z5302 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2110 106),(R Z6168 u74 74),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3094,(R Z7000 u70 70),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z414 1),(R Z4778 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1387,(R (R Z5408 u22 22) u86 86),Z1387,Z1387⟩,⟨(R u38 Z2363 38),(R Z6488 u118 118),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3261 127),Z7343,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4950 u22 22) u86 86) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,(R Z5764 u36 36),Z1519,Z1519⟩,⟨(R u113 Z2575 113),Z6672,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3543,(R Z7636 u104 104),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z793 79),(R Z5142 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5991,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2881 u24 24),(R Z6834 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3769,(R Z7750 u104 104),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R (R (R Z7825 u104 104) u108 108) u118 118),(R u65 Z19 65)⟩,⟨Z937,Z5189,Z937,Z937⟩,⟨(R u38 Z1931 38),(R Z6050 u70 70),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2953 113),(R Z6874 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4306 u22 22) u86 86) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1271,(R (R (R Z5330 u22 22) u36 36) u86 86),Z1271,Z1271⟩,⟨Z2204,Z6278,Z2204,Z2204⟩,⟨Z3184,(R Z7096 u74 74),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4857 u96 96) u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1408,(R (R Z5540 u96 96) u124 124),Z1408,Z1408⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6548,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R Z7427 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R Z5017 u36 36),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R Z1628 u24 24),(R Z5830 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2668 u36 36),(R Z6719 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3620,(R Z7672 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z978,(R (R (R Z5207 u22 22) u84 84) u86 86),Z978,Z978⟩,⟨Z1977,(R Z6088 u70 70),Z1977,Z1977⟩,⟨Z2998,(R (R Z6925 u70 70) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z308 15),Z4638,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1299 18),(R (R Z5359 u22 22) u86 86),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6404,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3222,(R Z7127 u74 74),Z3222,Z3222⟩⟩,⟨⟨Z568,(R Z4899 u124 124),Z568,Z568⟩,⟨Z1455,Z5643,Z1455,Z1455⟩,⟨(R u49 Z2516 49),Z6591,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3418,Z7587,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z744 79),(R Z5061 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u106 Z1758 106),(R Z5866 u124 124),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2739 113),(R Z6745 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3688,(R Z7700 u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4122 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5266 u84 84) u96 96) u124 124),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2038,(R Z6140 u74 74),Z2038,Z2038⟩,⟨(R u127 Z3061 127),(R Z6982 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,Z4748,Z349,Z349⟩,⟨Z1343,(R (R (R Z5379 u22 22) u36 36) u86 86),Z1343,Z1343⟩,⟨Z2343,Z6455,Z2343,Z2343⟩,⟨(R u127 Z3248 127),(R Z7171 u74 74),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4936 u84 84),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1497,(R (R Z5730 u96 96) u124 124),Z1497,Z1497⟩,⟨Z2541,(R Z6644 u104 104),Z2541,Z2541⟩,⟨Z3495,(R Z7617 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5083 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1813,(R Z5956 u70 70),Z1813,Z1813⟩,⟨(R u127 Z2834 127),(R Z6791 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3739,(R (R Z7725 u108 108) u118 118),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4258 u22 22) u86 86),Z172,Z172⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5309 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2116 106),Z6246,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3124,(R Z7012 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4785 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,(R (R (R Z5413 u22 22) u86 86) u124 124),Z1392,Z1392⟩,⟨Z2377,Z6500,Z2377,Z2377⟩,⟨(R u63 Z3266 63),Z7350,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4973,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,(R Z5776 u36 36),Z1536,Z1536⟩,⟨(R u49 Z2598 49),(R Z6679 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3572,(R Z7641 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5147 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1886,Z6007,Z1886,Z1886⟩,⟨(R Z2885 u24 24),Z6838,(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3793,(R (R Z7761 u108 108) u118 118),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R (R Z7830 u104 104) u118 118),(R u65 Z24 65)⟩,⟨(R Z941 u17 17),(R (R (R Z5193 u22 22) u84 84) u86 86),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u38 Z1935 38),(R Z6063 u70 70),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2961,Z6878,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z237 65),(R Z4470 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1282,(R (R (R Z5338 u22 22) u86 86) u124 124),Z1282,Z1282⟩,⟨Z2230,(R Z6286 u118 118),Z2230,Z2230⟩,⟨Z3197,(R Z7106 u74 74),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z539 79),(R Z4864 u36 36),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1412,Z5562,Z1412,Z1412⟩,⟨Z2477,Z6555,Z2477,Z2477⟩,⟨Z3351,(R Z7446 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z5032,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5834,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2685,(R (R Z6726 u70 70) u108 108),Z2685,Z2685⟩,⟨Z3639,Z7682,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z986 18),(R Z5229 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2001,(R (R Z6096 u70 70) u118 118),Z2001,Z2001⟩,⟨(R u106 Z3010 106),(R (R Z6939 u70 70) u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z317 15),Z4694,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u18 Z1306 18),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u96 96),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2300,Z6412,Z2300,Z2300⟩,⟨(R Z3227 u118 118),(R (R Z7138 u74 74) u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z580,Z4909,Z580,Z580⟩,⟨Z1478,(R Z5662 u96 96),Z1478,Z1478⟩,⟨(R u113 Z2526 113),(R Z6610 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,Z7604,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z748 79),(R Z5068 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1785,(R Z5871 u124 124),Z1785,Z1785⟩,⟨(R Z2750 u118 118),Z6768,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3704,(R Z7710 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4186,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,(R (R Z5274 u36 36) u84 84),Z1129,Z1129⟩,⟨(R u38 Z2045 38),(R Z6148 u74 74),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3079,(R Z6989 u70 70),Z3079,Z3079⟩⟩,⟨⟨(R Z376 u24 24),Z4756,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1370,(R (R Z5393 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2348,(R Z6467 u104 104),Z2348,Z2348⟩,⟨(R u127 Z3252 127),Z7321,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z618,(R (R Z4940 u22 22) u86 86),Z618,Z618⟩,⟨Z1503,(R (R Z5741 u96 96) u124 124),Z1503,Z1503⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6651 u104 104),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3517,(R Z7623 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5087 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1847,(R Z5960 u74 74),Z1847,Z1847⟩,⟨(R u127 Z2846 127),Z6818,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3759,(R Z7730 u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z180,(R (R Z4266 u22 22) u86 86),Z180,Z180⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z5313 u22 22) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2167 106),Z6254,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3140 63),(R (R Z7018 u70 70) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4793 u22 22) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1396,(R (R (R Z5417 u22 22) u86 86) u124 124),Z1396,Z1396⟩,⟨(R u106 Z2386 106),Z6519,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3270 63),(R Z7377 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z677,Z4983,Z677,Z677⟩,⟨(R Z1549 u96 96),(R (R Z5781 u36 36) u124 124),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2623 113),(R Z6686 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3585,Z7648,Z3585,Z3585⟩⟩,⟨⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R Z5154 u36 36),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z1917,(R Z6012 u108 108),Z1917,Z1917⟩,⟨Z2912,Z6848,Z2912,Z2912⟩,⟨Z3800,(R Z7768 u118 118),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3864,(R (R Z7844 u108 108) u118 118),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1939 38),(R (R Z6076 u70 70) u104 104),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2978,(R Z6883 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z249,(R (R Z4548 u96 96) u124 124),Z249,Z249⟩,⟨Z1287,(R (R (R Z5342 u22 22) u36 36) u86 86),Z1287,Z1287⟩,⟨(R Z2238 u108 108),Z6292,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3201,(R Z7114 u74 74),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),Z4878,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1423,(R (R Z5606 u96 96) u124 124),Z1423,Z1423⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6564 u118 118),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3375,(R Z7473 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z730 15),Z5044,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5855 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6733 u74 74),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3647,Z7686,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4034,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5237 u36 36) u84 84),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2019,(R Z6108 u74 74),Z2019,Z2019⟩,⟨(R u63 Z3019 63),(R Z6972 u70 70),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4734 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1318,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1318,Z1318⟩,⟨Z2326,(R Z6430 u108 108),Z2326,Z2326⟩,⟨(R u63 Z3234 63),(R (R (R Z7156 u74 74) u104 104) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z588,Z4920,Z588,Z588⟩,⟨Z1482,(R (R Z5709 u36 36) u96 96),Z1482,Z1482⟩,⟨(R u113 Z2531 113),(R Z6631 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,Z7608,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z752 79),(R Z5072 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1789 u36 36),Z5890,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2806,Z6776,Z2806,Z2806⟩,⟨Z3722,(R Z7715 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4212 u84 84) u96 96),Z141,Z141⟩,⟨(R u88 Z1156 88),(R Z5289 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2104 u42 42),(R Z6159 u74 74),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3087,(R (R Z6996 u70 70) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u88 Z385 88),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1377,(R (R Z5404 u22 22) u86 86),Z1377,Z1377⟩,⟨(R u38 Z2356 38),(R Z6476 u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3257 127),(R Z7336 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4946 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R (R Z5750 u96 96) u124 124),Z1510,Z1510⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6656 u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3525,(R Z7628 u118 118),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z786 79),Z5111,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5982,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u127 Z2852 127),Z6826,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3763,Z7744,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z189,(R (R (R Z4274 u22 22) u36 36) u86 86),Z189,Z189⟩,⟨Z1242,(R (R (R Z5317 u22 22) u36 36) u86 86),Z1242,Z1242⟩,⟨(R (R u106 Z2183 106) u108 108),Z6260,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3154 127),(R (R Z7027 u70 70) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z473,(R Z4815 u96 96),Z473,Z473⟩,⟨Z1400,Z5499,Z1400,Z1400⟩,⟨(R Z2398 u102 102),Z6535,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3274 63),(R (R Z7381 u104 104) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z689,(R Z5004 u96 96),Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5785 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6696 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3601,(R Z7660 u104 104),Z3601,Z3601⟩⟩,⟨⟨Z917,Z5168,Z917,Z917⟩,⟨(R Z1922 u102 102),(R Z6024 u118 118),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2926 49),(R Z6858 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3826,(R Z7799 u104 104),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3842,(R Z7820 u104 104),(R u1 Z9 1)⟩,⟨Z927,Z5183,Z927,Z927⟩,⟨(R u38 Z1928 38),(R (R Z6031 u70 70) u74 74),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2946 113),(R Z6866 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z194,(R (R Z4298 u22 22) u86 86),Z194,Z194⟩,⟨Z1264,(R (R Z5327 u22 22) u86 86),Z1264,Z1264⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨(R u127 Z3166 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4848,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1405,(R (R Z5532 u36 36) u96 96),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6541 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R Z7395 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z695,(R Z5013 u36 36),Z695,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5826 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2656,(R Z6712 u118 118),Z2656,Z2656⟩,⟨Z3617,(R Z7669 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u18 Z972 18),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u38 Z1944 38),(R (R Z6083 u70 70) u108 108),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2990 u42 42),(R (R Z6900 u70 70) u74 74),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z300,(R (R Z4582 u36 36) u124 124),Z300,Z300⟩,⟨(R u18 Z1296 18),(R (R Z5351 u22 22) u86 86),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2252,(R Z6330 u108 108),Z2252,Z2252⟩,⟨Z3215,(R (R Z7123 u74 74) u108 108),Z3215,Z3215⟩⟩,⟨⟨Z562,Z4891,Z562,Z562⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),Z5628,(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R u49 Z2511 49),(R Z6583 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,(R Z7581 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z741 15),(R Z5054 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5860 u124 124),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2707 49),(R Z6740 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3682,Z7694,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z113,(R Z4080 u96 96),Z113,Z113⟩,⟨Z1065,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1065,Z1065⟩,⟨(R u38 Z2032 38),(R Z6131 u74 74),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3037 63),(R Z6979 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4743,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1339 u74 74) u82 82),(R (R (R Z5376 u22 22) u36 36) u86 86),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2338,Z6448,Z2338,Z2338⟩,⟨(R u63 Z3242 63),(R (R Z7166 u74 74) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z608,(R Z4931 u84 84),Z608,Z608⟩,⟨Z1494,(R Z5727 u96 96),Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R Z6639 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,(R Z7614 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5078 u22 22) u36 36) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1800,(R Z5934 u108 108),Z1800,Z1800⟩,⟨(R u63 Z2821 63),Z6784,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3733,Z7720,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4250 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1181,(R Z5303 u84 84),Z1181,Z1181⟩,⟨(R u106 Z2112 106),Z6236,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3095,(R (R Z7002 u70 70) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u1 Z415 1),(R Z4780 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,(R (R Z5409 u22 22) u86 86),Z1388,Z1388⟩,⟨Z2364,Z6492,Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R Z7346 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4951 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1525 u22 22),(R (R Z5766 u36 36) u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6674 u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3553,(R Z7638 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R Z810 u96 96),(R Z5144 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1871,Z5992,Z1871,Z1871⟩,⟨(R Z2882 u24 24),Z6835,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3771,(R Z7751 u104 104),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3849,(R (R Z7826 u104 104) u108 108),(R u65 Z20 65)⟩,⟨(R Z938 u17 17),(R Z5190 u124 124),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u38 Z1932 38),(R Z6052 u70 70),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2955 113),(R Z6875 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4308 u22 22) u86 86) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,(R (R Z5334 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2212,Z6280,Z2212,Z2212⟩,⟨Z3194,(R (R Z7100 u74 74) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z519 15),(R Z4858 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1409,(R Z5545 u36 36),Z1409,Z1409⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6550 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,(R Z7429 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R Z5019 u36 36) u124 124),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1629,Z5831,Z1629,Z1629⟩,⟨(R Z2670 u36 36),(R Z6720 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3632,(R Z7678 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3881,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z980,(R Z5223 u84 84),Z980,Z980⟩,⟨Z1978,(R Z6091 u70 70),Z1978,Z1978⟩,⟨(R u106 Z3001 106),(R (R Z6927 u70 70) u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4678,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z1302 18),(R (R Z5360 u22 22) u86 86),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6408,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R Z3224 u118 118),(R (R Z7130 u74 74) u104 104),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z569,(R Z4901 u124 124),Z569,Z569⟩,⟨Z1464,(R Z5650 u124 124),Z1464,Z1464⟩,⟨(R u49 Z2518 49),(R Z6595 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,(R Z7590 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5062 u84 84) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1761 u102 102),(R Z5868 u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2743 113),(R (R Z6746 u74 74) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3697,(R Z7705 u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4126 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1072 u86 86),(R (R Z5267 u84 84) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2039,(R (R Z6143 u74 74) u104 104),Z2039,Z2039⟩,⟨(R u127 Z3062 127),(R (R Z6985 u70 70) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,(R Z4749 u124 124),Z353,Z353⟩,⟨Z1364,(R (R (R (R Z5380 u22 22) u36 36) u86 86) u124 124),Z1364,Z1364⟩,⟨Z2344,Z6456,Z2344,Z2344⟩,⟨(R u127 Z3249 127),(R (R Z7172 u74 74) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z4937 u22 22) u86 86),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1499,(R Z5738 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R (R Z6646 u104 104) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3496,(R Z7618 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5084 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1814,(R Z5957 u74 74),Z1814,Z1814⟩,⟨(R u127 Z2837 127),Z6792,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3741,(R Z7726 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4259 u22 22) u86 86),Z174,Z174⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5310 u84 84) u124 124),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2119 106),Z6248,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3127 63),(R (R Z7014 u70 70) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,(R (R Z5414 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u106 Z2380 106),Z6512,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3267 63),(R Z7351 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z669,Z4975,Z669,Z669⟩,⟨Z1545,(R (R Z5777 u36 36) u124 124),Z1545,Z1545⟩,⟨(R u49 Z2610 49),(R (R Z6682 u108 108) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,Z7642,Z3575,Z3575⟩⟩,⟨⟨(R u18 Z878 18),(R Z5151 u36 36),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1911,Z6008,Z1911,Z1911⟩,⟨(R u88 Z2892 88),Z6840,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3794,(R Z7764 u118 118),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R Z7831 u104 104),(R u65 Z25 65)⟩,⟨(R Z943 u17 17),(R (R (R Z5194 u22 22) u84 84) u86 86),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R u38 Z1936 38),(R Z6064 u70 70),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2965,Z6880,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z238 65),Z4510,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1283,(R (R Z5339 u22 22) u86 86),Z1283,Z1283⟩,⟨Z2235,(R Z6287 u118 118),Z2235,Z2235⟩,⟨Z3198,(R Z7107 u74 74),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z543 79),(R Z4865 u36 36),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1413,Z5573,Z1413,Z1413⟩,⟨Z2478,Z6559,Z2478,Z2478⟩,⟨Z3352,(R (R Z7469 u104 104) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5033,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5835 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2694 u124 124),(R Z6728 u70 70),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3641,(R Z7683 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u82 82),(R (R Z3911 u22 22) u86 86),(R (R (R Z87 u70 70) u74 74) u82 82),(R (R (R Z87 u70 70) u74 74) u82 82)⟩,⟨Z990,(R Z5230 u84 84),Z990,Z990⟩,⟨Z2002,(R Z6098 u70 70),Z2002,Z2002⟩,⟨(R u106 Z3011 106),(R (R Z6964 u70 70) u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z318 15),Z4696,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1307,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1307,Z1307⟩,⟨Z2317,Z6416,Z2317,Z2317⟩,⟨(R Z3228 u118 118),(R (R (R Z7153 u74 74) u104 104) u108 108),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z581,(R Z4910 u96 96),Z581,Z581⟩,⟨Z1479,Z5683,Z1479,Z1479⟩,⟨(R u113 Z2527 113),Z6619,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3456,(R Z7605 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z749 79),(R Z5069 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1786 u36 36),(R Z5872 u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2755,(R Z6772 u104 104),Z2755,Z2755⟩,⟨Z3706,(R Z7712 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4190 u22 22) u84 84) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1142,(R (R (R Z5275 u36 36) u84 84) u124 124),Z1142,Z1142⟩,⟨(R u38 Z2046 38),(R (R Z6150 u74 74) u108 108),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3083,(R (R Z6990 u70 70) u118 118),Z3083,Z3083⟩⟩,⟨⟨(R Z377 u24 24),(R Z4757 u96 96),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1371,(R (R Z5394 u22 22) u86 86),Z1371,Z1371⟩,⟨(R u38 Z2350 38),(R Z6468 u104 104),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3253 127),(R Z7325 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4941 u22 22) u86 86) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,(R Z5747 u96 96),Z1504,Z1504⟩,⟨(R u49 Z2546 49),(R Z6652 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3521,(R Z7624 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z767 15),Z5103,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1848,Z5966,Z1848,Z1848⟩,⟨(R u127 Z2847 127),Z6819,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3760,Z7731,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4267 u22 22) u86 86),Z182,Z182⟩,⟨Z1235,(R (R Z5314 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u106 Z2168 106),Z6255,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3151 127),(R (R Z7019 u70 70) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z4795 u22 22) u86 86),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1397,(R Z5463 u96 96),Z1397,Z1397⟩,⟨(R u106 Z2387 106),Z6522,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3271 63),(R (R Z7378 u104 104) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z678,(R Z4989 u124 124),Z678,Z678⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5782 u36 36),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2624 113),(R Z6688 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3589,Z7649,Z3589,Z3589⟩⟩,⟨⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z5155 u36 36) u124 124),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨(R Z1918 u102 102),Z6016,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2917 49),(R Z6849 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3813,(R Z7779 u104 104),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3866,(R Z7845 u108 108),(R u65 Z34 65)⟩,⟨(R Z965 u84 84),(R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1940 38),(R Z6078 u70 70),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2980,(R (R Z6889 u70 70) u74 74),Z2980,Z2980⟩⟩,⟨⟨(R u38 Z251 38),(R Z4550 u96 96),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1288,(R (R Z5346 u22 22) u86 86),Z1288,Z1288⟩,⟨(R Z2240 u108 108),Z6310,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3203,(R Z7115 u74 74),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z551 79),Z4879,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5607 u96 96),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R Z2503 u108 108),Z6566,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3378,Z7567,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z731 15),(R Z5045 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5856,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6735 u74 74),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3649,(R Z7687 u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4056 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5245 u84 84) u124 124),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2024 u104 104),(R Z6120 u74 74),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3023 63),(R Z6974 u70 70),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4735 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1321,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1321,Z1321⟩,⟨Z2327,(R Z6432 u108 108),Z2327,Z2327⟩,⟨(R u63 Z3235 63),(R (R Z7157 u74 74) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z589,(R (R (R Z4921 u22 22) u84 84) u86 86),Z589,Z589⟩,⟨Z1490,(R (R Z5712 u36 36) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2532 113),(R Z6632 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3464,Z7609,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5073 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1796,Z5891,Z1796,Z1796⟩,⟨(R u63 Z2808 63),(R Z6777 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3725,(R (R Z7716 u104 104) u118 118),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z149,(R (R Z4214 u36 36) u84 84),Z149,Z149⟩,⟨(R u88 Z1158 88),(R Z5298 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2105 u42 42),(R (R Z6162 u74 74) u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3088,(R Z6997 u70 70),Z3088,Z3088⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4773 u84 84) u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1381,(R (R Z5405 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u38 Z2357 38),Z6480,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3258 127),(R Z7338 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4947 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1512,(R (R Z5752 u96 96) u124 124),Z1512,Z1512⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6663,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3536,Z7631,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z788 79),Z5114,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5984,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2855,(R Z6827 u118 118),Z2855,Z2855⟩,⟨Z3764,(R Z7746 u118 118),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4276 u22 22) u36 36) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1247,(R (R Z5321 u22 22) u86 86),Z1247,Z1247⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z6264,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u127 Z3162 127),(R (R Z7028 u70 70) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z480,Z4822,Z480,Z480⟩,⟨Z1401,(R Z5510 u96 96),Z1401,Z1401⟩,⟨Z2401,Z6536,Z2401,Z2401⟩,⟨(R u127 Z3292 127),(R Z7382 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z690,(R Z5006 u96 96),Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5786 u36 36) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6703 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,(R Z7662 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z922,Z5178,Z922,Z922⟩,⟨Z1923,Z6025,Z1923,Z1923⟩,⟨(R u49 Z2929 49),(R Z6861 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3829,(R (R Z7801 u104 104) u118 118),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3843,(R (R Z7823 u104 104) u108 108),(R u1 Z12 1)⟩,⟨Z934,Z5186,Z934,Z934⟩,⟨(R u38 Z1929 38),(R (R Z6032 u70 70) u74 74),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2947 113),(R (R Z6867 u104 104) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4300 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1265,(R (R Z5328 u22 22) u86 86),Z1265,Z1265⟩,⟨Z2191,(R Z6274 u108 108),Z2191,Z2191⟩,⟨Z3175,(R (R Z7061 u74 74) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R Z485 u42 42),(R Z4851 u96 96),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1406,(R Z5536 u96 96),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6543 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R Z7416 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z707,(R Z5015 u36 36),Z707,Z707⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5828,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2658,(R (R Z6713 u70 70) u74 74),Z2658,Z2658⟩,⟨Z3618,(R Z7670 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u18 Z973 18),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u38 Z1948 38),(R (R Z6084 u70 70) u108 108),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2991 u42 42),(R Z6920 u70 70),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z302 15),Z4634,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u18 Z1297 18),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2261,(R Z6342 u118 118),Z2261,Z2261⟩,⟨Z3216,(R Z7124 u74 74),Z3216,Z3216⟩⟩,⟨⟨Z565,(R Z4892 u124 124),Z565,Z565⟩,⟨Z1447,(R Z5630 u124 124),Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R Z6584 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3413,(R Z7583 u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1752 106),Z5861,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2719 49),(R (R Z6741 u74 74) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3684,(R Z7695 u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4106,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1069,(R (R Z5262 u84 84) u96 96),Z1069,Z1069⟩,⟨(R u38 Z2033 38),(R Z6132 u74 74),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3056 127),(R (R Z6980 u70 70) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4745,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1340 u74 74) u82 82),(R (R (R Z5377 u22 22) u36 36) u86 86),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2339,Z6452,Z2339,Z2339⟩,⟨(R u63 Z3244 63),(R Z7167 u74 74),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4933 u84 84),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1495,(R Z5728 u96 96),Z1495,Z1495⟩,⟨(R u113 Z2538 113),(R Z6640 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,(R Z7615 u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5080 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R Z5947 u118 118),Z1808,Z1808⟩,⟨(R u63 Z2824 63),(R Z6786 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3735,(R Z7723 u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4254 u22 22) u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 Z1218 88),(R Z5306 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2113 106),Z6242,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3096,(R (R Z7009 u70 70) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4782 u84 84) u124 124),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1389,(R (R (R Z5410 u22 22) u86 86) u124 124),Z1389,Z1389⟩,⟨(R u38 Z2368 38),Z6494,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3264,(R Z7348 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),Z4966,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1532,(R Z5774 u36 36),Z1532,Z1532⟩,⟨Z2594,(R Z6675 u108 108),Z2594,Z2594⟩,⟨Z3559,Z7639,Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5145 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1873 38),Z5996,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2883 u24 24),Z6836,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3773,(R (R Z7752 u104 104) u118 118),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R Z7827 u104 104),(R u65 Z21 65)⟩,⟨(R Z939 u17 17),Z5191,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u38 Z1933 38),(R Z6054 u70 70),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2956 113),(R (R Z6876 u108 108) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4310 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1274,(R (R Z5336 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2214,Z6283,Z2214,Z2214⟩,⟨Z3195,(R (R Z7102 u74 74) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z530 15),(R Z4860 u36 36),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1410,(R Z5547 u36 36),Z1410,Z1410⟩,⟨Z2454,(R Z6551 u108 108),Z2454,Z2454⟩,⟨Z3327,Z7431,Z3327,Z3327⟩⟩,⟨⟨(R Z720 u74 74),Z5030,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1630 u24 24),Z5832,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2671 u36 36),(R Z6721 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3633,(R Z7679 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z984 18),(R (R Z5224 u84 84) u96 96),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1983,(R Z6092 u70 70),Z1983,Z1983⟩,⟨(R u106 Z3008 106),(R Z6929 u70 70),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z314 15),Z4680,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u18 Z1303 18),(R (R (R Z5361 u22 22) u86 86) u124 124),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6410,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R Z3225 u118 118),(R (R Z7132 u74 74) u108 108),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z578,(R Z4904 u84 84),Z578,Z578⟩,⟨Z1465,(R Z5659 u96 96),Z1465,Z1465⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6596 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3434,(R Z7598 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5063 u36 36) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R Z5869 u124 124),Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R Z6747 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3699,(R Z7707 u108 108),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1074 u86 86),(R (R Z5271 u36 36) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2040,(R (R Z6144 u74 74) u104 104),Z2040,Z2040⟩,⟨(R u127 Z3063 127),(R (R Z6987 u70 70) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z360,(R Z4751 u84 84),Z360,Z360⟩,⟨Z1366,(R (R (R Z5381 u22 22) u36 36) u86 86),Z1366,Z1366⟩,⟨Z2345,Z6460,Z2345,Z2345⟩,⟨(R u127 Z3250 127),Z7296,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4938 u22 22) u86 86),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1500,(R Z5739 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2543 49),(R (R Z6647 u104 104) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,Z7620,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5085 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1815,(R Z5958 u74 74),Z1815,Z1815⟩,⟨(R u127 Z2840 127),(R Z6811 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3756,Z7727,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4262 u22 22) u86 86),Z176,Z176⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5311 u84 84),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2121,Z6250,Z2121,Z2121⟩,⟨(R u63 Z3128 63),(R (R Z7016 u70 70) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4789 u22 22) u36 36) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,(R (R (R Z5415 u22 22) u86 86) u124 124),Z1394,Z1394⟩,⟨(R u106 Z2381 106),(R Z6514 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3268 63),(R Z7355 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z671,(R Z4977 u124 124),Z671,Z671⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5779 u36 36),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2621 113),(R (R Z6683 u108 108) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3577,(R Z7645 u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u18 Z879 18),(R Z5152 u36 36),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1912,(R Z6009 u108 108),Z1912,Z1912⟩,⟨(R u88 Z2903 88),(R Z6841 u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3797,(R Z7766 u118 118),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R (R Z7832 u104 104) u118 118),(R u65 Z26 65)⟩,⟨Z960,(R (R (R Z5195 u22 22) u84 84) u86 86),Z960,Z960⟩,⟨(R u38 Z1937 38),(R Z6068 u70 70),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2966,(R Z6881 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z239 65),(R Z4538 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1285,(R (R Z5340 u22 22) u86 86),Z1285,Z1285⟩,⟨(R Z2236 u108 108),(R Z6288 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3199,(R Z7108 u74 74),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z544 79),(R Z4867 u36 36),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1414,(R (R Z5598 u36 36) u96 96),Z1414,Z1414⟩,⟨Z2479,(R Z6562 u118 118),Z2479,Z2479⟩,⟨Z3357,(R Z7470 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z727 15),(R Z5034 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5853,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6729 u70 70) u118 118),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3642,Z7684,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,(R (R Z3986 u22 22) u86 86),Z88,Z88⟩,⟨Z1023,(R Z5231 u84 84),Z1023,Z1023⟩,⟨Z2015,(R Z6099 u70 70),Z2015,Z2015⟩,⟨(R Z3013 u124 124),(R Z6970 u70 70),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u15 Z320 15),Z4710,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u18 Z1308 18),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2318,(R Z6424 u104 104),Z2318,Z2318⟩,⟨(R Z3229 u118 118),(R (R Z7154 u74 74) u104 104),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z585,Z4915,Z585,Z585⟩,⟨Z1480,Z5704,Z1480,Z1480⟩,⟨(R u113 Z2529 113),(R Z6623 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,Z7606,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z750 79),(R Z5070 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1787 u36 36),Z5874,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u38 Z2767 38),(R Z6774 u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3716,(R (R Z7713 u104 104) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4191 u22 22) u84 84) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R (R Z5276 u36 36) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2050,(R (R Z6152 u74 74) u108 108),Z2050,Z2050⟩,⟨Z3085,(R Z6993 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R Z378 u24 24),Z4762,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1375,(R (R (R Z5395 u22 22) u86 86) u124 124),Z1375,Z1375⟩,⟨Z2351,Z6472,Z2351,Z2351⟩,⟨(R u127 Z3254 127),Z7332,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4942 u22 22) u36 36) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,(R (R Z5748 u96 96) u124 124),Z1506,Z1506⟩,⟨(R u49 Z2547 49),(R Z6654 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3522,(R Z7626 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z768 15),(R Z5104 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1854,Z5968,Z1854,Z1854⟩,⟨(R u127 Z2849 127),(R Z6822 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3761,(R Z7734 u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z185,(R (R (R Z4270 u22 22) u86 86) u96 96),Z185,Z185⟩,⟨Z1236,(R (R Z5315 u22 22) u86 86),Z1236,Z1236⟩,⟨(R u106 Z2170 106),Z6256,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3152 127),(R (R (R Z7020 u70 70) u104 104) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z465,(R (R Z4796 u22 22) u86 86),Z465,Z465⟩,⟨Z1398,(R Z5467 u36 36),Z1398,Z1398⟩,⟨Z2390,(R Z6527 u118 118),Z2390,Z2390⟩,⟨(R u63 Z3272 63),(R Z7379 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z682,(R Z4991 u96 96),Z682,Z682⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5783 u36 36),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2632 113),Z6690,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,(R Z7650 u118 118),Z3591,Z3591⟩⟩,⟨⟨(R u18 (R Z888 u17 17) 18),(R Z5156 u36 36),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1919 u102 102),Z6019,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),(R Z6854 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3817,(R Z7781 u104 104),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,(R Z7847 u108 108),Z35⟩,⟨(R Z966 u84 84),(R (R (R Z5200 u22 22) u84 84) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1941 38),(R Z6079 u70 70),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2986 u42 42),(R (R Z6890 u70 70) u74 74),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4551 u96 96),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u18 Z1290 18),(R (R Z5348 u22 22) u86 86),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2241,Z6312,Z2241,Z2241⟩,⟨Z3209,(R (R Z7116 u74 74) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z555 79),(R Z4881 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5611 u36 36),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R Z2504 u104 104),(R Z6576 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3380,(R Z7571 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z734 15),(R Z5049 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5857,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z6736 u74 74),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3651,Z7689,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4058 u22 22) u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5247 u84 84) u96 96),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2025 u104 104),(R Z6124 u74 74),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3024 63),(R (R Z6975 u70 70) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4737,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1327,(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124),Z1327,Z1327⟩,⟨Z2328,Z6434,Z2328,Z2328⟩,⟨(R u63 Z3237 63),(R (R Z7163 u74 74) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z590,(R Z4924 u84 84),Z590,Z590⟩,⟨Z1491,(R (R Z5713 u36 36) u96 96),Z1491,Z1491⟩,⟨(R u113 Z2533 113),(R (R Z6634 u104 104) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,Z7611,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5074 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1797,Z5902,Z1797,Z1797⟩,⟨(R u63 Z2811 63),Z6778,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3726,(R Z7717 u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z155,(R Z4234 u84 84),Z155,Z155⟩,⟨(R u88 Z1159 88),(R Z5299 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2107 u42 42),(R (R Z6163 u74 74) u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3091,(R Z6998 u70 70),Z3091,Z3091⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4774 u36 36) u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1382,(R (R (R Z5406 u22 22) u86 86) u124 124),Z1382,Z1382⟩,⟨Z2358,Z6482,Z2358,Z2358⟩,⟨(R u127 Z3259 127),Z7340,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4948 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1513,(R Z5762 u36 36),Z1513,Z1513⟩,⟨(R u113 Z2569 113),(R Z6667 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3540,(R Z7632 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z789 79),Z5134,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1868 u108 108),Z5986,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2859,Z6828,Z2859,Z2859⟩,⟨Z3765,(R Z7748 u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4282 u22 22) u86 86),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1259 u17 17),(R (R Z5323 u22 22) u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z6266 u104 104),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u127 Z3163 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4827 u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1402,(R Z5519 u124 124),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6538,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7388 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z691,(R Z5008 u96 96),Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5823,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6704 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3614,(R Z7665 u118 118),Z3614,Z3614⟩⟩,⟨⟨Z923,Z5179,Z923,Z923⟩,⟨(R u38 Z1925 38),Z6027,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2932 49),Z6862,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3830,(R (R Z7810 u108 108) u118 118),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3847,(R (R Z7824 u104 104) u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨Z936,(R Z5188 u124 124),Z936,Z936⟩,⟨(R u38 Z1930 38),(R Z6040 u70 70),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2952 113),(R Z6868 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4302 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1268,(R (R (R Z5329 u22 22) u86 86) u96 96),Z1268,Z1268⟩,⟨Z2198,(R Z6276 u108 108),Z2198,Z2198⟩,⟨Z3177,(R (R Z7075 u74 74) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z512,(R Z4855 u96 96),Z512,Z512⟩,⟨Z1407,(R Z5538 u96 96),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6546,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z7423,Z3320,Z3320⟩⟩,⟨⟨Z713,(R Z5016 u36 36),Z713,Z713⟩,⟨(R Z1627 u24 24),Z5829,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2665,(R Z6715 u70 70),Z2665,Z2665⟩,⟨Z3619,(R (R Z7671 u104 104) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3879,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z974 18),(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u38 Z1950 38),(R Z6087 u70 70),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u106 Z2997 106),(R Z6922 u70 70),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z305 15),Z4636,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1298,(R (R (R Z5353 u22 22) u36 36) u86 86),Z1298,Z1298⟩,⟨(R (R Z2263 u36 36) u42 42),Z6346,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3219,(R (R Z7126 u74 74) u118 118),Z3219,Z3219⟩⟩,⟨⟨Z567,Z4893,Z567,Z567⟩,⟨Z1452,Z5640,Z1452,Z1452⟩,⟨(R u49 Z2515 49),Z6588,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,Z7584,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z743 79),(R Z5059 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1753 106),Z5865,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2738 113),(R (R Z6743 u74 74) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3686,(R Z7698 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4116 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1070 u86 86),(R (R Z5264 u84 84) u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z2034 38),(R Z6136 u74 74),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3057 127),(R Z6981 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4747,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1341,(R (R (R Z5378 u22 22) u36 36) u86 86),Z1341,Z1341⟩,⟨Z2342,Z6454,Z2342,Z2342⟩,⟨(R u63 Z3247 63),(R (R Z7168 u74 74) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4935 u84 84) u124 124),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1496,(R Z5729 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2540 113),(R Z6641 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,(R (R Z7616 u104 104) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5082 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1812,(R Z5955 u70 70),Z1812,Z1812⟩,⟨(R u63 Z2826 63),(R Z6788 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3738,(R Z7724 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4255 u22 22) u86 86),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5307 u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2115 106),Z6244,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3097,(R (R Z7011 u70 70) u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z426 1),(R Z4783 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,(R (R Z5412 u22 22) u86 86),Z1390,Z1390⟩,⟨(R u106 Z2375 106),Z6496,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3265 63),Z7349,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4968 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1533,(R Z5775 u36 36),Z1533,Z1533⟩,⟨(R u49 Z2597 49),(R Z6676 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,Z7640,Z3560,Z3560⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5146 u96 96) u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1879 38),Z5999,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2884 u24 24),(R Z6837 u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3774,(R Z7753 u104 104),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R (R Z7828 u104 104) u118 118),(R u65 Z22 65)⟩,⟨(R Z940 u17 17),(R Z5192 u124 124),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u38 Z1934 38),(R Z6062 u70 70),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2958 113),(R Z6877 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4454,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1280,(R (R Z5337 u22 22) u86 86),Z1280,Z1280⟩,⟨Z2229,Z6284,Z2229,Z2229⟩,⟨Z3196,(R Z7104 u74 74),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z531 15),(R Z4863 u36 36),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1411,(R Z5548 u36 36),Z1411,Z1411⟩,⟨Z2465,(R Z6552 u108 108),Z2465,Z2465⟩,⟨Z3345,Z7441,Z3345,Z3345⟩⟩,⟨⟨(R Z721 u70 70),Z5031,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R Z1631 u24 24),(R Z5833 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2679,(R (R Z6724 u70 70) u104 104),Z2679,Z2679⟩,⟨Z3637,(R (R Z7680 u108 108) u118 118),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3884,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z985 18),(R (R Z5225 u36 36) u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1999,(R (R Z6095 u70 70) u118 118),Z1999,Z1999⟩,⟨Z3009,(R (R Z6930 u70 70) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z315 15),Z4682,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u18 Z1305 18),(R (R Z5362 u22 22) u86 86),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2295,Z6411,Z2295,Z2295⟩,⟨Z3226,(R (R Z7135 u74 74) u118 118),Z3226,Z3226⟩⟩,⟨⟨Z579,(R (R Z4905 u22 22) u86 86),Z579,Z579⟩,⟨Z1470,(R (R Z5661 u96 96) u124 124),Z1470,Z1470⟩,⟨(R u113 Z2525 113),Z6600,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,Z7599,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z747 79),(R Z5067 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1783,Z5870,Z1783,Z1783⟩,⟨(R u113 Z2745 113),Z6767,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3703,Z7709,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4146 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1075,(R (R Z5273 u36 36) u84 84),Z1075,Z1075⟩,⟨(R u38 Z2044 38),(R Z6147 u74 74),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z3068 u124 124),(R Z6988 u70 70),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z366,(R (R Z4752 u22 22) u86 86),Z366,Z366⟩,⟨Z1369,(R (R Z5391 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2347,Z6464,Z2347,Z2347⟩,⟨(R u127 Z3251 127),(R Z7300 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z4939 u22 22) u86 86),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1501,(R Z5740 u96 96),Z1501,Z1501⟩,⟨(R u49 Z2544 49),(R (R Z6648 u104 104) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,Z7622,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5086 u22 22) u86 86) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,(R Z5959 u74 74),Z1817,Z1817⟩,⟨(R u127 Z2841 127),Z6817,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3758,(R Z7728 u118 118),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z178,(R (R Z4263 u22 22) u86 86),Z178,Z178⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5312 u84 84) u124 124),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2135,Z6252,Z2135,Z2135⟩,⟨(R u63 Z3136 63),(R (R (R Z7017 u70 70) u104 104) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4791 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1395,(R (R Z5416 u22 22) u86 86),Z1395,Z1395⟩,⟨Z2384,(R Z6516 u108 108),Z2384,Z2384⟩,⟨(R u63 Z3269 63),(R Z7360 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z676,(R Z4980 u96 96),Z676,Z676⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5780 u36 36),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2622 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3578,(R Z7647 u108 108),Z3578,Z3578⟩⟩,⟨⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R Z5153 u36 36),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z1913,(R Z6011 u108 108),Z1913,Z1913⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6846 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3799,Z7767,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7843 u108 108),(R u65 Z28 65)⟩,⟨Z961,(R (R (R Z5196 u22 22) u84 84) u86 86),Z961,Z961⟩,⟨(R u38 Z1938 38),(R (R Z6075 u70 70) u104 104),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2976,Z6882,Z2976,Z2976⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4546 u96 96) u124 124),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1286,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1286,Z1286⟩,⟨(R Z2237 u108 108),Z6290,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3200,(R (R Z7111 u74 74) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z545 79),Z4877,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1416,(R Z5600 u96 96),Z1416,Z1416⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6563 u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3359,(R Z7471 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),Z5043,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5854,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2696 u84 84),(R Z6732 u74 74),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3644,(R Z7685 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4018,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1038,(R (R Z5236 u84 84) u96 96),Z1038,Z1038⟩,⟨Z2016,(R Z6106 u74 74),Z2016,Z2016⟩,⟨Z3018,(R Z6971 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z328 79),(R Z4714 u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1315,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1315,Z1315⟩,⟨Z2319,Z6428,Z2319,Z2319⟩,⟨(R u63 Z3233 63),(R (R Z7155 u74 74) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z586,Z4917,Z586,Z586⟩,⟨Z1481,(R Z5707 u124 124),Z1481,Z1481⟩,⟨(R u113 Z2530 113),Z6628,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z7607 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5071 u84 84) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),(R Z5879 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2775 u22 22),Z6775,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3719,(R Z7714 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4210 u84 84) u96 96),Z139,Z139⟩,⟨(R Z1154 u24 24),(R Z5288 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2083,(R Z6154 u74 74),Z2083,Z2083⟩,⟨Z3086,(R (R Z6994 u70 70) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R Z379 u24 24),Z4767,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1376,(R (R Z5396 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2352,(R Z6474 u108 108),Z2352,Z2352⟩,⟨(R u127 Z3256 127),Z7333,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4944 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1507,(R Z5749 u96 96),Z1507,Z1507⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6655 u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3524,Z7627,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z785 79),Z5109,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1860,Z5980,Z1860,Z1860⟩,⟨(R u127 Z2850 127),(R Z6824 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3762,(R Z7741 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z4271 u22 22) u86 86) u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1241,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1241,Z1241⟩,⟨(R u106 Z2179 106),Z6258,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3153 127),(R (R Z7021 u70 70) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z471,(R (R (R Z4797 u22 22) u86 86) u124 124),Z471,Z471⟩,⟨Z1399,(R Z5469 u36 36),Z1399,Z1399⟩,⟨(R u106 Z2393 106),Z6532,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3273 63),(R Z7380 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z688,Z5001,Z688,Z688⟩,⟨Z1553,(R (R Z5784 u36 36) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2633 113),(R Z6695 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3595,(R Z7655 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z5167,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R Z1920 u102 102),(R Z6023 u118 118),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),(R Z6856 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3823,(R (R Z7798 u104 104) u108 108),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3874,(R Z7851 u118 118),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5202 u22 22) u84 84) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1942 38),(R Z6080 u70 70),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2988 u42 42),(R (R (R Z6894 u70 70) u74 74) u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4566 u36 36),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u18 Z1293 18),(R (R Z5349 u22 22) u86 86),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2248,Z6316,Z2248,Z2248⟩,⟨Z3210,(R Z7117 u74 74),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z556 79),Z4889,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5615 u36 36) u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6579,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3395,(R Z7573 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z735 15),Z5051,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5858 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,(R Z6737 u74 74),Z2700,Z2700⟩,⟨Z3672,(R Z7690 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4060 u22 22) u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1063,(R Z5254 u84 84),Z1063,Z1063⟩,⟨(R Z2027 u104 104),(R Z6128 u74 74),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3025 63),(R (R Z6977 u70 70) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4738,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1335 u74 74) u82 82),(R (R (R Z5372 u22 22) u86 86) u96 96),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2329,Z6436,Z2329,Z2329⟩,⟨(R u63 Z3239 63),(R (R Z7164 u74 74) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z591,(R (R Z4926 u84 84) u96 96),Z591,Z591⟩,⟨Z1492,(R (R Z5714 u36 36) u96 96),Z1492,Z1492⟩,⟨(R u113 Z2534 113),(R (R Z6635 u104 104) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,(R Z7612 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5075 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1798,Z5915,Z1798,Z1798⟩,⟨(R u63 Z2814 63),Z6781,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3729,(R Z7718 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z158,(R Z4238 u84 84),Z158,Z158⟩,⟨(R u88 Z1161 88),(R Z5300 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2108 u42 42),(R (R Z6164 u74 74) u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3093,(R (R Z6999 u70 70) u118 118),Z3093,Z3093⟩⟩,⟨⟨Z406,(R Z4776 u84 84),Z406,Z406⟩,⟨Z1383,(R (R Z5407 u22 22) u86 86),Z1383,Z1383⟩,⟨(R u38 Z2362 38),(R Z6487 u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3260 127),(R Z7341 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4949 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,(R Z5763 u36 36),Z1516,Z1516⟩,⟨(R u113 Z2570 113),(R Z6668 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3542,Z7633,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z791 79),(R Z5136 u124 124),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5988,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2871,(R Z6832 u104 104),Z2871,Z2871⟩,⟨Z3767,(R (R Z7749 u104 104) u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4290 u22 22) u86 86),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1260 u17 17),(R (R (R Z5325 u22 22) u86 86) u124 124),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z6268 u104 104),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4836 u124 124),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1403,Z5526,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6539,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7389 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z693,(R (R Z5010 u96 96) u124 124),Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5824,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,(R Z6710 u118 118),Z2647,Z2647⟩,⟨Z3615,(R Z7667 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z924,Z5180,Z924,Z924⟩,⟨(R u38 Z1926 38),Z6028,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2940 113),(R Z6863 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3831,(R Z7813 u118 118),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29241 ok29241)
